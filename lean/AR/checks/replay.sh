#!/usr/bin/env bash
# Independent replay of target AR (lean/AR/IrreversibleEcdsaRetirement.lean).
# Run from the repository root: bash lean/AR/checks/replay.sh
# Exits non-zero on a missing/invalid proof, a forbidden token, a sorry, an axiom outside
# {propext, Classical.choice, Quot.sound}, a dependency at the wrong commit, or a bad fixture.
set -uo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
AR="$ROOT/lean/AR"
WORK="${AR_REPLAY_DIR:-$ROOT/test/scratch/ar-replay}"
fail() { echo "REPLAY FAIL: $*" >&2; exit 1; }
cd "$AR" || fail "no lean/AR"

echo "== 1. sources present and free of forbidden tokens"
for f in IrreversibleEcdsaRetirement.lean AS/SetCodeFromSemantics.lean lakefile.toml lake-manifest.json \
         lean-toolchain checks/SHA256SUMS checks/expected_axioms.txt STATUS.json; do
  [ -s "$f" ] || fail "missing $f"
done
grep -q '^theorem ecdsa_retirement_irreversible ' IrreversibleEcdsaRetirement.lean || fail "selected theorem missing"
if grep -nE '\bsorry\b|\badmit\b|native_decide|bv_decide|^\s*axiom\b|implemented_by|@\[extern' \
    IrreversibleEcdsaRetirement.lean AS/SetCodeFromSemantics.lean; then fail "forbidden token"; fi
grep -qx 'leanprover/lean4:v4.36.0' lean-toolchain || fail "toolchain pin"

echo "== 2. vendored AS source hash (trunk de429538)"
sha256sum -c checks/SHA256SUMS || fail "vendored AS source changed"

echo "== 3. fixtures: STATUS.json"
python3 -I - "$AR/STATUS.json" "$ROOT" <<'PY' || fail "STATUS.json fixture"
import json, sys, os
s = json.load(open(sys.argv[1], encoding="utf-8"))
assert s["status"] in ("proved", "partial", "not built", "dropped"), s["status"]
assert s["theorem"]["name"] == "EipAccountSpecs.ecdsa_retirement_irreversible"
assert s["filePath"] == "lean/AR/IrreversibleEcdsaRetirement.lean"
subs = [os.path.join(sys.argv[2], p) for p in
        ("research/submissions/AR.json", "research/artifacts/dsi-ar.json", "research/submissions/dsi-ar.json")]
if s["status"] != "proved":
    assert not any(os.path.exists(p) for p in subs), "submission files exist for a non-proved status"
else:
    for p in subs:
        b = open(p, "rb").read(); b.decode("utf-8"); json.loads(b)
print("STATUS.json ok:", s["status"])
PY

echo "== 4. toolchain"
LEANBIN=""
for d in "$ROOT/.imd/fetch/lean/lean-4.36.0-linux/bin"; do [ -x "$d/lake" ] && LEANBIN="$d"; done
[ -n "$LEANBIN" ] && export PATH="$LEANBIN:$PATH"
command -v lake >/dev/null || fail "not built: no lake on PATH and no .imd/fetch/lean toolchain"
LV="$(lean --version)"; echo "$LV"
echo "$LV" | grep -q '4.36.0.*611c117b' || fail "Lean is not 4.36.0 @611c117b"

echo "== 5. project in $WORK (pinned manifest)"
mkdir -p "$WORK/.lake/packages" "$WORK/AS"
cp IrreversibleEcdsaRetirement.lean lakefile.toml lake-manifest.json lean-toolchain "$WORK/"
cp AS/SetCodeFromSemantics.lean "$WORK/AS/"
cd "$WORK"
FETCH="$ROOT/.imd/fetch/lean-packages"
python3 -I - "$FETCH" <<'PY' || fail "manifest rewrite"
import json, os, sys, subprocess
fetch = sys.argv[1]
m = json.load(open("lake-manifest.json"))
for p in m["packages"]:
    n = p["name"]; dst = os.path.join(".lake/packages", n)
    if os.path.isdir(os.path.join(fetch, n)):
        # prebuilt pinned package without .git: use as a path package
        if not os.path.lexists(dst): os.symlink(os.path.join(fetch, n), dst)
        for k in ("url", "rev", "inputRev", "subDir"): p.pop(k, None)
        p["type"] = "path"; p["dir"] = dst
    else:
        if not os.path.isdir(dst):
            subprocess.run(["git", "clone", "-q", "--filter=blob:none", p["url"], dst], check=True)
        subprocess.run(["git", "-C", dst, "checkout", "-q", p["rev"]], check=True)
        head = subprocess.run(["git", "-C", dst, "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
        assert head == p["rev"], (n, head, p["rev"])
        print("dependency", n, "at pinned", head)
if any(p["type"] == "path" for p in m["packages"]):
    t = open("lakefile.toml").read().replace(
        'git = "https://github.com/leanprover-community/mathlib4.git"\nrev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"',
        'path = ".lake/packages/mathlib"')
    open("lakefile.toml", "w").write(t)
json.dump(m, open("lake-manifest.json", "w"), indent=1)
PY

echo "== 6. build the import closure"
lake build EthLib.Execution.Evm EthLib.Execution.Transactions.Inclusion \
  EthLib.Execution.Transactions.Authorization 2>&1 | tail -3
[ "${PIPESTATUS[0]}" = 0 ] || fail "not built: EthLib closure"
# The vendored AS module is compiled directly: `lake build` would write trace files into the
# read-only prebuilt Mathlib of .imd/fetch.
mkdir -p .lake/build/lib/lean/AS
lake env lean --trust=0 -o .lake/build/lib/lean/AS/SetCodeFromSemantics.olean \
  AS/SetCodeFromSemantics.lean > "$WORK/as-build.log" 2>&1
ASRC=$?
grep "depends on axioms\|error" "$WORK/as-build.log"
echo "AS module exit: $ASRC"
[ "$ASRC" = 0 ] || fail "not built: vendored AS module"

echo "== 7. lake env lean --trust=0 IrreversibleEcdsaRetirement.lean"
LOG="$WORK/ar-build.log"
lake env lean --trust=0 IrreversibleEcdsaRetirement.lean > "$LOG" 2>&1
RC=$?
grep -v 'deprecated\|^Hint\|i̵\|^$\|^  ' "$LOG" | grep -v '^Note' ; grep -A4 '^EipAccountSpecs.ecdsa_retirement_irreversible :\|^@EipAccountSpecs\|^EipAccountSpecs\.' "$LOG" | head -30
echo "lean exit: $RC"
[ "$RC" = 0 ] || fail "lean exited $RC"
grep -q ': error' "$LOG" && fail "error in build log"
grep -q "declaration uses 'sorry'\|declaration uses \`sorry\`" "$LOG" && fail "sorry"
grep -q '^EipAccountSpecs.ecdsa_retirement_irreversible : ∀ (fork : EthLib.Base.Fork),' "$LOG" || fail "theorem type not printed"

echo "== 8. #print axioms"
while read -r name; do
  line="$(grep -F "'$name' depends on axioms:" "$LOG")" || fail "no #print axioms for $name"
  ax="$(echo "$line" | sed 's/.*axioms: \[\(.*\)\]/\1/' | tr ',' '\n' | tr -d ' ')"
  for a in $ax; do case "$a" in propext|Classical.choice|Quot.sound) ;; *) fail "$name uses axiom $a";; esac; done
done < "$AR/checks/expected_axioms.txt"
grep 'depends on axioms' "$LOG" | grep -v 'propext\|Classical.choice\|Quot.sound\|does not depend' && fail "unexpected axiom line"
echo "REPLAY OK: $(wc -l < "$AR/checks/expected_axioms.txt") declarations checked, axioms within {propext, Classical.choice, Quot.sound}"
