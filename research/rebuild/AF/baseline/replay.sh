#!/usr/bin/env bash
# Independent round-4 replay of target AF (base-af):
#   lean/AF/PqAccountEipsSpec.lean, EipAccountSpecs.frameIntrospection_well_formed
# at trunk de429538e1683e38b16eb1fead32632aac32bc0d, Lean 4.36.0 (611c117b),
# EthLib 212d502f (vendored import closure of EthLib.Execution.Evm), offline.
#
# Exit 0: every accepted lemma and fixture rebuilt with `lake env lean --trust=0`, the axioms
#         printed are within {propext, Classical.choice, Quot.sound}, all hashes verified;
#         or no Lean 4.36.0 toolchain was found (status NOT BUILT is printed, hashes still checked).
# Exit 1: a hash, pin, forbidden-token, compile or axiom check failed (diagnostics printed).
#
# Environment: LEAN_BIN_DIR=<dir with lean and lake>  (optional)
#              AF_REPLAY_WORK=<scratch dir>              (default: $TMPDIR/af-baseline-replay)
#              AF_REPLAY_REQUIRE_BUILD=1                 (treat a missing toolchain as failure)
set -uo pipefail

TRUNK=de429538e1683e38b16eb1fead32632aac32bc0d
LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
ETHLIB_REV=212d502f4cdecf59985e427a7c31e5a623be5416
MATHLIB_REV=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
SPEC_SHA=c135c4a40454c172c93ad126ebb60551148b70cc96b7c3db0ca04a5d4a576993
ALLOWED_AXIOMS="propext Classical.choice Quot.sound"
SELECTED="frameIntrospection_well_formed runFrame_rollback xapprove_payment mode_translation evmStep_spec evm_frameDataCopy"

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel 2>/dev/null || (cd "$HERE/../../../.." && pwd))"
WORK="${AF_REPLAY_WORK:-${TMPDIR:-/tmp}/af-baseline-replay}"
FAIL=0
fail() { echo "FAIL: $*"; FAIL=1; }
section() { echo; echo "== $* =="; }

section "inputs"
echo "repo root: $ROOT"
echo "work dir:  $WORK"
mkdir -p "$WORK/spec" "$WORK/checks" "$WORK/logs"

# 1. Proof input from trunk via git archive; fall back to the byte-identical scoped copy.
SRC_ORIGIN=""
ARCH="$WORK/archive"; rm -rf "$ARCH"; mkdir -p "$ARCH"
if git -C "$ROOT" cat-file -e "$TRUNK^{commit}" 2>/dev/null &&
   git -C "$ROOT" archive "$TRUNK" lean/AF | tar -x -C "$ARCH" 2>/dev/null; then
  SRC_ORIGIN="git archive $TRUNK lean/AF"
  SRCDIR="$ARCH/lean/AF"
else
  SRC_ORIGIN="scoped copy research/rebuild/AF/baseline/source (trunk $TRUNK not in this clone)"
  SRCDIR="$HERE/source"
fi
echo "proof input: $SRC_ORIGIN"
for f in PqAccountEipsSpec.lean lake-manifest.json lakefile.toml lean-toolchain; do
  want="$(awk -v f="$f" '$2==f{print $1}' "$HERE/source/SHA256SUMS")"
  got="$(sha256sum "$SRCDIR/$f" | cut -d' ' -f1)"
  if [ "$want" = "$got" ]; then echo "sha256 ok  $f $got"; else fail "sha256 $f: got $got want $want"; fi
done
[ "$(sha256sum "$SRCDIR/PqAccountEipsSpec.lean" | cut -d' ' -f1)" = "$SPEC_SHA" ] || fail "spec sha256 differs from $SPEC_SHA"
cp "$SRCDIR/PqAccountEipsSpec.lean" "$WORK/spec/PqAccountEipsSpec.lean"
cp "$HERE/checks/AFReplayChecks.lean" "$WORK/checks/AFReplayChecks.lean"

# 2. Pins of the accepted manifest.
section "pins"
grep -q "leanprover/lean4:v4.36.0" "$SRCDIR/lean-toolchain" && echo "toolchain pin ok: $(cat "$SRCDIR/lean-toolchain")" || fail "lean-toolchain is not v4.36.0"
python3 - "$SRCDIR/lake-manifest.json" "$ETHLIB_REV" "$MATHLIB_REV" <<'PY' || FAIL=1
import json, sys
m = json.load(open(sys.argv[1]))
revs = {p["name"]: p["rev"] for p in m["packages"]}
ok = True
for name, want in (("EthLib", sys.argv[2]), ("mathlib", sys.argv[3])):
    got = revs.get(name)
    print(f"manifest {name}: {got}", "ok" if got == want else f"FAIL want {want}")
    ok &= got == want
sys.exit(0 if ok else 1)
PY
cmp -s "$HERE/vendor/EthLib/upstream-lake-manifest.json" /dev/null && fail "vendored upstream manifest empty"
python3 - "$HERE/vendor/EthLib/upstream-lake-manifest.json" "$MATHLIB_REV" <<'PY' || FAIL=1
import json, sys
revs = {p["name"]: p["rev"] for p in json.load(open(sys.argv[1]))["packages"]}
print("EthLib@212d502f own manifest mathlib:", revs.get("mathlib"), "ok" if revs.get("mathlib") == sys.argv[2] else "FAIL")
sys.exit(0 if revs.get("mathlib") == sys.argv[2] else 1)
PY

# 3. Vendored EthLib closure hashes.
section "vendored EthLib@$ETHLIB_REV"
if (cd "$HERE/vendor/EthLib" && sha256sum --quiet -c "$HERE/vendor/EthLib.SHA256SUMS"); then
  echo "sha256 ok: $(wc -l < "$HERE/vendor/EthLib.SHA256SUMS") files of vendor/EthLib"
else
  fail "vendored EthLib hash mismatch"
fi
# Git blob ids recorded from `git ls-tree -r $ETHLIB_REV` of github.com/ethereum/EthLib:
# each vendored file must hash to the blob the upstream commit tree names.
if command -v git >/dev/null 2>&1; then
  BAD=0; NB=0
  while read -r _mode _type blob path; do
    NB=$((NB + 1))
    got="$(git hash-object "$HERE/vendor/EthLib/$path")"
    [ "$got" = "$blob" ] || { echo "blob mismatch $path: $got != $blob"; BAD=1; }
  done < "$HERE/vendor/EthLib.git-ls-tree.txt"
  [ "$BAD" -eq 0 ] && echo "git blob ok: $NB files match the tree of EthLib@$ETHLIB_REV" || fail "vendored EthLib differs from upstream tree"
fi
NV="$(find "$HERE/vendor/EthLib" -name '*.lean' | wc -l)"
[ "$(wc -l < "$HERE/vendor/EthLib.git-ls-tree.txt")" -eq "$((NV + 1))" ] || fail "vendored .lean files not all listed in EthLib.git-ls-tree.txt"
NS="$(wc -l < "$HERE/vendor/EthLib.SHA256SUMS")"
[ "$NS" -eq "$((NV + 4))" ] || fail "vendor has files not listed in EthLib.SHA256SUMS ($NV lean, $NS sums)"
rm -rf "$WORK/vendor"; cp -r "$HERE/vendor/EthLib" "$WORK/vendor"
cp "$HERE/workspace/lakefile.lean" "$HERE/workspace/lean-toolchain" "$WORK/"

# 4. Forbidden tokens (comments included, so any hit is reported for review).
section "forbidden tokens"
HITS="$(grep -nE '\b(sorry|native_decide|bv_decide|admit)\b|^\s*(private\s+|public\s+)?axiom\s|implemented_by|@\[extern' \
  "$WORK/spec/PqAccountEipsSpec.lean" "$WORK/checks/AFReplayChecks.lean" || true)"
if [ -n "$HITS" ]; then echo "$HITS"; fail "forbidden token in proof input"; else echo "none in spec and checks"; fi
VHITS="$(grep -rnE '\b(sorry|native_decide|bv_decide)\b|^\s*(private\s+|public\s+)?axiom\s' "$WORK/vendor" --include=*.lean | grep -v '^\s*--' || true)"
[ -n "$VHITS" ] && { echo "$VHITS"; echo "(vendored EthLib hits above are reported; kernel axioms below decide)"; } || echo "none in vendored EthLib closure"

# 5. Toolchain.
section "toolchain"
CANDS=()
[ -n "${LEAN_BIN_DIR:-}" ] && CANDS+=("$LEAN_BIN_DIR")
CANDS+=("$ROOT/.imd/fetch/lean/lean-4.36.0-linux/bin" "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin")
command -v lean >/dev/null 2>&1 && CANDS+=("$(dirname "$(command -v lean)")")
BIN=""
for d in "${CANDS[@]}"; do
  if [ -x "$d/lean" ] && [ -x "$d/lake" ]; then
    v="$("$d/lean" --version 2>/dev/null || true)"
    if echo "$v" | grep -q "4.36.0" && echo "$v" | grep -q "$LEAN_COMMIT"; then BIN="$d"; break; fi
    echo "skip $d: $v"
  fi
done
if [ -z "$BIN" ]; then
  echo "STATUS: NOT BUILT (no lean/lake 4.36.0 @ $LEAN_COMMIT found; set LEAN_BIN_DIR)"
  [ "$FAIL" -ne 0 ] && { echo "RESULT: FAIL (input checks)"; exit 1; }
  [ "${AF_REPLAY_REQUIRE_BUILD:-0}" = 1 ] && exit 1
  echo "RESULT: NOT BUILT, input hashes and pins verified"; exit 0
fi
export PATH="$BIN:$PATH"
echo "lean: $BIN/lean"; lean --version; lake --version

if [ "$FAIL" -ne 0 ]; then echo "RESULT: FAIL (input checks above; not building)"; exit 1; fi

cd "$WORK"
run() { # name, command...
  local name="$1"; shift
  echo; echo "\$ $*"
  local t0=$SECONDS
  "$@" > "logs/$name.log" 2>&1; local rc=$?
  echo "exit $rc ($((SECONDS - t0)) s), log $WORK/logs/$name.log"
  return $rc
}

# 6. Build the vendored EthLib closure, then the accepted file and the checks with --trust=0.
section "build"
if ! run ethlib lake build EthLib.Execution.Evm; then
  tail -n 60 logs/ethlib.log; grep -n "error" logs/ethlib.log | head -40
  echo "STATUS: NOT BUILT (EthLib closure failed to compile)"; echo "RESULT: FAIL"; exit 1
fi
tail -n 2 logs/ethlib.log
run spec lake env lean --trust=0 spec/PqAccountEipsSpec.lean; RC_SPEC=$?
grep -vE "^(Hint:|  |$)|deprecated" logs/spec.log | grep -vE "warning:" | head -80
echo "warnings: $(grep -c 'warning:' logs/spec.log), errors: $(grep -c 'error:' logs/spec.log)"
[ "$RC_SPEC" -eq 0 ] || { grep -n -A8 "error:" logs/spec.log | head -120; fail "spec compile exit $RC_SPEC"; }

if [ "$RC_SPEC" -eq 0 ]; then
  if run specolean lake build PqAccountEipsSpec; then
    run checks lake env lean --trust=0 checks/AFReplayChecks.lean; RC_CHK=$?
    cat logs/checks.log
    [ "$RC_CHK" -eq 0 ] || fail "checks compile exit $RC_CHK"
  else
    tail -n 40 logs/specolean.log; fail "lake build PqAccountEipsSpec failed"
  fi
fi

# 7. Axioms and diagnostics.
section "axioms"
for log in logs/spec.log logs/checks.log; do
  [ -f "$log" ] || continue
  grep -E "declaration uses 'sorry'|error:" "$log" && fail "$log has errors or sorry"
  python3 - "$log" "$ALLOWED_AXIOMS" <<'PY' || FAIL=1
import re, sys
text = open(sys.argv[1]).read().replace("\n  ", " ")
allowed = set(sys.argv[2].split())
ok = True
n = 0
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
    n += 1
    ax = [a.strip() for a in m.group(2).split(",") if a.strip()]
    bad = [a for a in ax if a not in allowed]
    print(f"{sys.argv[1]}: {m.group(1)}: [{', '.join(ax)}]" + (f"  FORBIDDEN {bad}" if bad else ""))
    ok &= not bad
for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
    n += 1
    print(f"{sys.argv[1]}: {m.group(1)}: []")
print(f"{sys.argv[1]}: {n} #print axioms lines")
sys.exit(0 if ok and n > 0 else 1)
PY
done
for t in $SELECTED; do
  grep -q "'EipAccountSpecs.$t'" logs/spec.log 2>/dev/null || fail "no #print axioms for $t in spec run"
done

section "result"
if [ "$FAIL" -eq 0 ]; then
  echo "STATUS: BUILT; selected theorem and accepted lemmas/fixtures replayed with --trust=0, axioms within {$ALLOWED_AXIOMS}"
  echo "RESULT: PASS"; exit 0
else
  echo "RESULT: FAIL (see FAIL lines above)"; exit 1
fi
