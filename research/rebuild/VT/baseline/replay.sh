#!/usr/bin/env bash
# Independent round-4 replay of target VT (VE-4, staged duplex transcript).
#
# Run from the repository root:   bash research/rebuild/VT/baseline/replay.sh
#
# Proof inputs come from `git archive` of trunk de429538e1683e38b16eb1fead32632aac32bc0d, never from
# the working tree, so later trunk changes cannot alter what is replayed. The pinned leanVM
# `Statement.Verifier.Lib` bridge and its CompPoly / fast_fields closure are vendored under vendor/
# (39 sources, sha256 in vendor/SHA256SUMS), so the replay is offline given the toolchain and the
# prebuilt Mathlib package set.
#
# Environment (all optional):
#   LEAN_TOOLCHAIN_DIR   Lean 4.36.0 toolchain root (default: .imd/fetch/lean/lean-4.36.0-linux)
#   LEAN_PACKAGES_DIR    prebuilt Mathlib fc4f59e5 package set (default: .imd/fetch/lean-packages)
#   VT_REPLAY_WORK       work directory (default: a fresh mktemp -d)
#   VT_VERIFY_UPSTREAM=1 also re-download every vendored file from GitHub and compare sha256
#   VT_ALLOW_NOT_BUILT=1 exit 0 (instead of 3) when the toolchain is missing; still reports NOT BUILT
#
# Exit: 0 all builds and policy checks pass; 1 a hash/policy check failed; 2 a build failed;
#       3 toolchain or packages missing (NOT BUILT).
set -uo pipefail

TRUNK=de429538e1683e38b16eb1fead32632aac32bc0d
LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
# Accepted target file at $TRUNK (git blob 29f6b36ccc8cfff12e768f90432380cd31719b6e).
TARGET_SHA256=28c510f3821da5daf28c391404d710d71bb3678ad08fa1879736ac3af5faa181
# Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842: these files' sha256 equal the files at that
# commit on github.com/leanprover-community/mathlib4 (checked when this replay was written).
MATHLIB_PINS="lake-manifest.json 11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5
Mathlib.lean e71c7fdce49e039b0c2aeb651d8d52b6aa63c88f324a6030e205f71f7232e6a7
Mathlib/Data/List/Basic.lean bff917b41f8fcaa0e6af0cb8d4efb37c0ef896f86fa0ed851e4c86763acc4847"

ROOT=$(git rev-parse --show-toplevel 2>/dev/null) || { echo "FAIL: not inside a git checkout"; exit 1; }
cd "$ROOT" || exit 1
BASE=$ROOT/research/rebuild/VT/baseline
TC=${LEAN_TOOLCHAIN_DIR:-$ROOT/.imd/fetch/lean/lean-4.36.0-linux}
PK=${LEAN_PACKAGES_DIR:-$ROOT/.imd/fetch/lean-packages}
WORK=${VT_REPLAY_WORK:-$(mktemp -d "${TMPDIR:-/tmp}/vt-replay.XXXXXX")}
mkdir -p "$WORK/logs"
LOGS=$WORK/logs
FAILS=0
POLICY_FAIL=0
BUILD_FAIL=0

step() { printf '\n=== %s\n' "$*"; }
fail_policy() { echo "FAIL: $*"; POLICY_FAIL=1; }

step "0. Replay of VT at trunk $TRUNK (work dir $WORK)"
echo "repository HEAD: $(git rev-parse HEAD)"

step "1. Proof inputs from git archive $TRUNK"
IN=$WORK/input
mkdir -p "$IN"
if ! git cat-file -e "$TRUNK^{commit}" 2>/dev/null; then
  fail_policy "commit $TRUNK is not in this checkout"; echo "RESULT: FAIL (policy)"; exit 1
fi
git archive "$TRUNK" lean/VT | tar x -C "$IN" || { fail_policy "git archive failed"; exit 1; }
(cd "$IN" && find lean -type f | sort | xargs sha256sum)
TARGET=$IN/lean/VT/StagedDuplexTranscript.lean
got=$(sha256sum "$TARGET" | cut -d' ' -f1)
[ "$got" = "$TARGET_SHA256" ] && echo "target sha256 OK ($got)" || fail_policy "target sha256 $got != $TARGET_SHA256"

step "2. Forbidden-construct scan of the accepted target"
if grep -nE '\b(sorry|admit|native_decide|bv_decide)\b|^\s*axiom\s|implemented_by|@\[extern' "$TARGET"; then
  fail_policy "forbidden construct in $TARGET (lines above)"
else
  echo "no sorry / admit / native_decide / bv_decide / axiom / implemented_by / extern in target: OK"
fi

step "3. Dependency hashes (lean/VT/Deps vs Deps.json, STATUS.json and the bundles' own dependency links)"
python3 -I - "$IN/lean/VT" <<'PY' || fail_policy "dependency hash check"
import hashlib, json, os, sys
d = sys.argv[1]; ok = True
deps = json.load(open(os.path.join(d, "Deps.json")))["dependencies"]
status = {x["id"]: x["artifactSha256"] for x in json.load(open(os.path.join(d, "STATUS.json")))["Deps"]}
for e in deps:
    p = os.path.join(d, os.path.relpath(e["path"], "lean/VT"))
    got = hashlib.sha256(open(p, "rb").read()).hexdigest()
    good = got == e["sha256"] == status.get(e["id"])
    ok &= good
    print(f"{e['id']:5} {e['path']} sha256 {got} {'OK' if good else 'MISMATCH'} (source {e['source']})")
sys.exit(0 if ok else 1)
PY

step "4. Vendored pinned sources (leanVM d3228718 Statement bridge closure, fast_fields, CompPoly afb9b136)"
(cd "$BASE/vendor" && sha256sum --quiet -c SHA256SUMS) && echo "vendor/SHA256SUMS: all $(wc -l <"$BASE/vendor/SHA256SUMS") files OK" \
  || fail_policy "vendored file hash mismatch (lines above)"
if [ "${VT_VERIFY_UPSTREAM:-0}" = 1 ]; then
  echo "re-downloading vendored files from GitHub:"
  while read -r path url; do
    case $path in '#'*) continue;; esac
    want=$(grep "  ./$path\$" "$BASE/vendor/SHA256SUMS" | cut -d' ' -f1)
    got=$(curl -fsSL "$url" | sha256sum | cut -d' ' -f1)
    [ "$got" = "$want" ] && echo "  upstream OK $path" || fail_policy "upstream $url sha256 $got != $want"
  done <"$BASE/vendor/UPSTREAM.txt"
fi

step "5. Toolchain and Mathlib pins"
if [ ! -x "$TC/bin/lean" ] || [ ! -x "$TC/bin/lake" ] || [ ! -d "$PK/mathlib/.lake/build/lib/lean/Mathlib" ]; then
  echo "NOT BUILT: Lean toolchain ($TC) or prebuilt Mathlib packages ($PK) missing."
  echo "Set LEAN_TOOLCHAIN_DIR / LEAN_PACKAGES_DIR to a Lean 4.36.0 ($LEAN_COMMIT) toolchain and Mathlib fc4f59e5 package set."
  echo "RESULT: NOT BUILT (policy checks: $([ $POLICY_FAIL = 0 ] && echo pass || echo FAIL))"
  [ $POLICY_FAIL = 0 ] || exit 1
  [ "${VT_ALLOW_NOT_BUILT:-0}" = 1 ] && exit 0 || exit 3
fi
export PATH=$TC/bin:$PATH MATHLIB_NO_CACHE_ON_UPDATE=1
ver=$(lean --version); echo "$ver"
case $ver in *"4.36.0"*"$LEAN_COMMIT"*) echo "lean pin OK";; *) fail_policy "lean is not 4.36.0 @ $LEAN_COMMIT";; esac
while read -r f h; do
  got=$(sha256sum "$PK/mathlib/$f" | cut -d' ' -f1)
  [ "$got" = "$h" ] && echo "mathlib $f sha256 OK" || fail_policy "mathlib $f sha256 $got != $h"
done <<<"$MATHLIB_PINS"
python3 -I - "$PK/mathlib/lake-manifest.json" "$BASE/vendor/leanVM/formal/Statement/lake-manifest.json.orig" <<'PY' || fail_policy "package revisions differ from leanVM's pinned manifest"
import json, sys
a = {p["name"]: p.get("rev") for p in json.load(open(sys.argv[1]))["packages"]}
b = {p["name"]: p.get("rev") for p in json.load(open(sys.argv[2]))["packages"]}
print("leanVM d3228718 pins mathlib", b["mathlib"])
bad = [k for k in a if a[k] != b.get(k)]
for k in sorted(a): print(f"  {k:17} {a[k]} {'OK' if a[k] == b.get(k) else 'DIFFERS from leanVM ' + str(b.get(k))}")
sys.exit(1 if bad or b["mathlib"] != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842" else 0)
PY

step "6. Offline Lake workspace (prebuilt Mathlib by path; vendored CompPoly, FastFields, Statement)"
WS=$WORK/ws
mkdir -p "$WS"
echo "leanprover/lean4:v4.36.0" >"$WS/lean-toolchain"
{
  echo 'name = "vtreplay"'; echo 'defaultTargets = []'; echo
  for p in mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible Cli; do
    printf '[[require]]\nname = "%s"\npath = "%s"\n\n' "$p" "$PK/$p"
  done
  # Options as in leanVM's Statement/fast_fields lakefiles, minus the pretty-printer-only
  # `pp.unicode.fun`, which Lake rejects as a library-level -D option here.
  cat <<EOF
[[lean_lib]]
name = "CompPoly"
srcDir = "$BASE/vendor/CompPoly"
globs = ["CompPoly.+"]

[[lean_lib]]
name = "FastFields"
srcDir = "$BASE/vendor/leanVM/formal/fast_fields"
globs = ["FastFields.+"]
leanOptions = { warningAsError = true, autoImplicit = false, relaxedAutoImplicit = false }

[[lean_lib]]
name = "Statement"
srcDir = "$BASE/vendor/leanVM/formal"
globs = ["Statement.+"]
leanOptions = { warningAsError = true, autoImplicit = false, relaxedAutoImplicit = false }
EOF
} >"$WS/lakefile.toml"
cat "$WS/lakefile.toml"

step "7. Build the pinned bridge: lake build Statement.Verifier.Lib"
echo "\$ (cd $WS && lake build Statement.Verifier.Lib)"
(cd "$WS" && lake build Statement.Verifier.Lib >"$LOGS/bridge.log" 2>&1; echo $? >"$LOGS/bridge.rc")
grep -v '^✔' "$LOGS/bridge.log"
echo "($(grep -c '^✔' "$LOGS/bridge.log") '✔ Built/Replayed' lines omitted; full log $LOGS/bridge.log)"
echo "exit: $(cat "$LOGS/bridge.rc")"
if [ "$(cat "$LOGS/bridge.rc")" != 0 ]; then
  BUILD_FAIL=1
  echo "NOT BUILT: Statement.Verifier.Lib failed; diagnostics (file:line:col):"
  grep -nE 'error|✖' "$LOGS/bridge.log" | head -50
fi

if [ $BUILD_FAIL = 0 ]; then
  step "8. Accepted file, verbatim: lake env lean --trust=0 lean/VT/StagedDuplexTranscript.lean"
  (cd "$WS" && lake env lean --trust=0 "$TARGET" >"$LOGS/target.log" 2>&1; echo $? >"$LOGS/target.rc")
  echo "\$ (cd $WS && lake env lean --trust=0 $TARGET)"; cat "$LOGS/target.log"; echo "exit: $(cat "$LOGS/target.rc")"
  [ "$(cat "$LOGS/target.rc")" = 0 ] || { BUILD_FAIL=1; echo "NOT BUILT: target failed (diagnostics above, file:line:col)"; }

  step "9. Case checks: verbatim target + checks/VTChecks.append.lean (four-pending, final sample, cached, failed PoW, truncated; staged vs run)"
  cat "$TARGET" "$BASE/checks/VTChecks.append.lean" >"$WORK/VTReplayChecks.lean"
  (cd "$WS" && lake env lean --trust=0 "$WORK/VTReplayChecks.lean" >"$LOGS/checks.log" 2>&1; echo $? >"$LOGS/checks.rc")
  echo "\$ (cd $WS && lake env lean --trust=0 $WORK/VTReplayChecks.lean)"; cat "$LOGS/checks.log"; echo "exit: $(cat "$LOGS/checks.rc")"
  [ "$(cat "$LOGS/checks.rc")" = 0 ] || { BUILD_FAIL=1; echo "FAIL: case checks (diagnostics above; line numbers past $(wc -l <"$TARGET") are in the appendix)"; }

  step "10. Credited dependency bundles V#7, V#9, V#44 assembled and checked (propositions used)"
  python3 -I "$BASE/checks/assemble_deps.py" "$IN/lean/VT/Deps" "$WORK/VTDeps.lean" || fail_policy "dependency bundle assembly"
  (cd "$WS" && lake env lean --trust=0 "$WORK/VTDeps.lean" >"$LOGS/deps.log" 2>&1; echo $? >"$LOGS/deps.rc")
  echo "\$ (cd $WS && lake env lean --trust=0 $WORK/VTDeps.lean)"
  cat "$LOGS/deps.log"
  echo "exit: $(cat "$LOGS/deps.rc")"
  [ "$(cat "$LOGS/deps.rc")" = 0 ] || { BUILD_FAIL=1; grep -n 'error' "$LOGS/deps.log"; echo "FAIL: dependency bundles"; }
  if grep -nE '\b(VE|Contribution|B_[0-9a-f]{64})\.' "$TARGET"; then
    echo "target references dependency namespaces (above)"
  else
    echo "target StagedDuplexTranscript.lean references no V#7/V#9/V#44 declaration: propositions used by VT.regressionVectors from them: none"
  fi

  step "11. Axiom policy (only propext, Classical.choice, Quot.sound; no sorry)"
  python3 -I "$BASE/checks/check_axioms.py" "$LOGS/target.log:1" "$LOGS/checks.log:14" "$LOGS/deps.log:3" \
    || fail_policy "axiom policy"
fi

step "Summary"
echo "work dir: $WORK (logs in $LOGS)"
if [ $POLICY_FAIL != 0 ]; then echo "RESULT: FAIL (hash or policy check)"; exit 1; fi
if [ $BUILD_FAIL != 0 ]; then echo "RESULT: NOT BUILT (build failure, diagnostics above)"; exit 2; fi
echo "RESULT: PASS. VT.regressionVectors and 13 replay checks built with lake env lean --trust=0; V#7/V#9/V#44 bundles built; axioms within policy."
echo "VT status stays PARTIAL: no VT.refines / VT.qualifiedSplice theorem exists in the accepted file."
exit 0
