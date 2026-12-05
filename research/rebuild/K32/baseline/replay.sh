#!/usr/bin/env bash
# K32 baseline replay (goal a57a830b, wave 4, target base-k32): independent rebuild of the accepted
# K32 source at git commit de429538e1683e38b16eb1fead32632aac32bc0d with Lean 4.36.0 (611c117b) and
# Mathlib fc4f59e5, `lake env lean --trust=0` and `#print axioms`, fully offline.
#
#   bash research/rebuild/K32/baseline/replay.sh        (from the repository root)
#
# Environment (all optional):
#   K32_LEAN_HOME      Lean 4.36.0 toolchain dir   (default: <root>/.imd/fetch/lean/lean-4.36.0-linux,
#                      then `lean`/`lake` on PATH)
#   K32_LEAN_PACKAGES  dir with prebuilt mathlib, batteries, aesop, ... (default: <root>/.imd/fetch/lean-packages)
#   K32_REPLAY_WORK    scratch dir (default: mktemp -d); nothing is written inside the checkout
#   K32_TIMEOUT        seconds per Lean invocation (default 3600)
#
# Exit: 0 = every step passed, or the toolchain / Mathlib build is missing (reported as NOT BUILT);
#       1 = a pin / hash / policy / axiom / compile check failed (diagnostics are printed in full).
set -u
set -o pipefail

PIN_COMMIT=de429538e1683e38b16eb1fead32632aac32bc0d
LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
MATHLIB_COMMIT=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
SPEC_SHA256=8a00c8dfd27b18a1eb8d080ebb362bae321c16104fb26f43678faa2e6e214f53

BASE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$BASE/../../../.." && pwd)"
WORK="${K32_REPLAY_WORK:-$(mktemp -d "${TMPDIR:-/tmp}/k32-replay.XXXXXX")}"
mkdir -p "$WORK"
TMO="${K32_TIMEOUT:-3600}"
PY="python3 -I"
FAILS=()
declare -A STEP

say() { printf '%s\n' "$*"; }
hdr() { printf '\n==== %s ====\n' "$*"; }
fail() { FAILS+=("$1"); say "FAIL: $1"; }

hdr "K32 baseline replay  $(date -u +%Y-%m-%dT%H:%M:%SZ)"
say "root=$ROOT"
say "work=$WORK"
say "pinned proof inputs: git archive $PIN_COMMIT lean/K32"

# ---------------------------------------------------------------- 1. proof inputs
hdr "1. proof inputs (git archive $PIN_COMMIT, sha256 vs inputs.SHA256SUMS)"
SRC="$WORK/src"
rm -rf "$SRC"; mkdir -p "$SRC"
if git -C "$ROOT" cat-file -e "$PIN_COMMIT^{commit}" 2>/dev/null &&
   git -C "$ROOT" archive "$PIN_COMMIT" lean/K32 | tar -x -C "$SRC" --strip-components=2; then
  say "source: git archive $PIN_COMMIT lean/K32 (tree $(git -C "$ROOT" rev-parse "$PIN_COMMIT:lean/K32"))"
  INPUT_ORIGIN="git archive $PIN_COMMIT"
else
  say "commit $PIN_COMMIT not in this clone: using the scoped copies in $BASE/inputs"
  cp -r "$BASE/inputs/." "$SRC/"
  INPUT_ORIGIN="scoped copy research/rebuild/K32/baseline/inputs"
fi
if (cd "$SRC" && sha256sum -c "$BASE/inputs.SHA256SUMS"); then
  say "PASS input hashes ($INPUT_ORIGIN)"
else
  fail "input hashes differ from inputs.SHA256SUMS"
fi
if (cd "$BASE/inputs" && sha256sum -c --quiet "$BASE/inputs.SHA256SUMS"); then
  say "PASS scoped copies in inputs/ equal the pinned archive"
else
  fail "inputs/ copies differ from inputs.SHA256SUMS"
fi
if [ -f "$SRC/search/SHA256SUMS" ] && (cd "$SRC/search" && sha256sum -c --quiet SHA256SUMS); then
  say "PASS search/SHA256SUMS (search evidence and scripts of the accepted packet)"
elif [ -f "$SRC/search/SHA256SUMS" ]; then
  fail "search/SHA256SUMS mismatch"
fi
for f in K32Exact.lean checks/Fixtures.lean search/CoreCheck.lean; do
  if [ -f "$ROOT/lean/K32/$f" ] && ! cmp -s "$ROOT/lean/K32/$f" "$SRC/$f"; then
    say "INFO trunk lean/K32/$f differs from $PIN_COMMIT (replay uses the pinned bytes)"
  fi
done

# ---------------------------------------------------------------- 2. policy, spec, def identity
hdr "2. policy scan, spec identity, CoreCheck identity"
LEANFILES=("$SRC/K32Exact.lean" "$SRC/checks/Fixtures.lean" "$SRC/search/CoreCheck.lean" "$BASE/checks/Replay.lean")
$PY "$BASE/tools/policy.py" scan "${LEANFILES[@]}" || fail "policy scan (sorry/native_decide/bv_decide/axiom)"
if [ "$(sha256sum < "$BASE/pins/keccak-arithmetization-goals.json" | cut -c1-64)" = "$SPEC_SHA256" ]; then
  say "PASS spec bundle sha256 $SPEC_SHA256 (keccak-proving@94ab9246 research/artifacts/keccak-arithmetization-goals.json)"
else
  fail "spec bundle sha256"
fi
$PY "$BASE/tools/policy.py" spec "$BASE/pins/keccak-arithmetization-goals.json" "$SRC/K32Exact.lean" || fail "spec identity"
$PY "$BASE/tools/policy.py" coredefs "$SRC/K32Exact.lean" "$SRC/search/CoreCheck.lean" || fail "CoreCheck defs identity"

# ---------------------------------------------------------------- 3. toolchain and packages
hdr "3. toolchain (Lean $LEAN_COMMIT) and Mathlib ($MATHLIB_COMMIT)"
LH="${K32_LEAN_HOME:-$ROOT/.imd/fetch/lean/lean-4.36.0-linux}"
if [ -x "$LH/bin/lean" ]; then export PATH="$LH/bin:$PATH"; fi
PK="${K32_LEAN_PACKAGES:-$ROOT/.imd/fetch/lean-packages}"
NOT_BUILT=""
if ! command -v lean >/dev/null 2>&1 || ! command -v lake >/dev/null 2>&1; then
  NOT_BUILT="no lean/lake toolchain found (looked in $LH and PATH)"
else
  LV="$(lean --version 2>&1)"; say "\$ lean --version"; say "$LV"
  case "$LV" in
    *"$LEAN_COMMIT"*) say "PASS Lean commit $LEAN_COMMIT";;
    *) fail "lean is not 4.36.0 @ $LEAN_COMMIT";;
  esac
  say "\$ lake --version"; lake --version 2>&1
fi
if [ -z "$NOT_BUILT" ] && [ ! -d "$PK/mathlib/.lake/build/lib/lean/Mathlib" ]; then
  NOT_BUILT="no prebuilt Mathlib oleans at $PK/mathlib/.lake/build/lib/lean"
fi
if [ -z "$NOT_BUILT" ]; then
  if (cd "$PK/mathlib" && sha256sum -c "$BASE/pins/mathlib-fc4f59e5.SHA256SUMS"); then
    say "PASS Mathlib sources = GitHub mathlib4@$MATHLIB_COMMIT (manifest, lakefile, toolchain, 7 imported modules)"
  else
    fail "Mathlib sources differ from mathlib4@$MATHLIB_COMMIT"
  fi
  $PY - "$SRC/lake-manifest.json" "$PK/mathlib/lake-manifest.json" "$PK" <<'PY' || fail "dependency revisions"
import json, sys, os
root = {p["name"]: p for p in json.load(open(sys.argv[1]))["packages"]}
ml = {p["name"]: p for p in json.load(open(sys.argv[2]))["packages"]}
bad = 0
if root["mathlib"]["rev"] != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
    bad = 1; print("FAIL deps: K32 manifest mathlib rev", root["mathlib"]["rev"])
for n, p in ml.items():
    r = root.get(n, {}).get("rev")
    ok = r == p["rev"] and os.path.isdir(os.path.join(sys.argv[3], n))
    bad |= not ok
    print(("PASS" if ok else "FAIL") + f" deps: {n} K32 manifest {r} / mathlib manifest {p['rev']} / present={os.path.isdir(os.path.join(sys.argv[3], n))}")
sys.exit(bad)
PY
  say "INFO olean sha256 of the imported modules (fetch-specific, informational):"
  for m in Algebra/Module/Pi Algebra/Polynomial/Basic Algebra/Polynomial/Coeff Algebra/Polynomial/Degree/Defs Algebra/Ring/Pi Data/ZMod/Basic LinearAlgebra/Span/Defs; do
    o="$PK/mathlib/.lake/build/lib/lean/Mathlib/$m.olean"
    if [ -f "$o" ]; then say "  $(sha256sum < "$o" | cut -c1-64)  Mathlib/$m.olean"; else fail "missing olean Mathlib/$m.olean"; fi
  done
fi

# ---------------------------------------------------------------- 4. offline lake workspace
WS="$WORK/ws"
if [ -z "$NOT_BUILT" ]; then
  hdr "4. offline lake workspace (path dependencies onto a symlink tree of the prebuilt packages)"
  rm -rf "$WORK/pkgs" "$WS"; mkdir -p "$WORK/pkgs" "$WS/checks" "$WS/search" "$WORK/olean"
  for p in mathlib plausible LeanSearchClient importGraph proofwidgets aesop Qq batteries Cli; do
    cp -as "$(cd "$PK/$p" && pwd)" "$WORK/pkgs/$p" || fail "symlink tree for $p"
  done
  printf 'name = "K32Replay"\n\n[[require]]\nname = "mathlib"\npath = "%s"\n' "$WORK/pkgs/mathlib" > "$WS/lakefile.toml"
  $PY - "$WORK/pkgs" > "$WS/lake-manifest.json" <<'PY'
import json, sys
cfg = {"mathlib": "lakefile.lean", "plausible": "lakefile.toml", "LeanSearchClient": "lakefile.toml",
       "importGraph": "lakefile.toml", "proofwidgets": "lakefile.lean", "aesop": "lakefile.toml",
       "Qq": "lakefile.toml", "batteries": "lakefile.toml", "Cli": "lakefile.toml"}
pk = [{"type": "path", "scope": "", "name": n, "manifestFile": "lake-manifest.json",
       "inherited": n != "mathlib", "dir": f"{sys.argv[1]}/{n}", "configFile": c} for n, c in cfg.items()]
print(json.dumps({"version": "1.3.0", "packagesDir": ".lake/packages", "packages": pk,
                  "name": "K32Replay", "lakeDir": ".lake"}, indent=1))
PY
  cp "$SRC/lean-toolchain" "$WS/lean-toolchain"
  cp "$SRC/K32Exact.lean" "$WS/K32Exact.lean"
  cp "$SRC/checks/Fixtures.lean" "$WS/checks/Fixtures.lean"
  cp "$SRC/search/CoreCheck.lean" "$WS/search/CoreCheck.lean"
  cp "$BASE/checks/Replay.lean" "$WS/checks/Replay.lean"
  if ! (cd "$WS" && lake env true) > "$WORK/lake-env.log" 2>&1; then
    cat "$WORK/lake-env.log"
    NOT_BUILT="lake could not configure the offline workspace (see output above)"
  else
    say "PASS lake env resolves the workspace offline"
  fi
fi

# ---------------------------------------------------------------- 5. builds
run_lean() { # name, file, extra LEAN_PATH, [-o olean]
  local name="$1" file="$2" lp="$3"; shift 3
  local log="$WORK/$name.log" t0 t1 rc
  say ""
  say "\$ cd <ws> && ${lp:+LEAN_PATH=<olean dir> }lake env lean --trust=0 $* $file"
  t0=$(date +%s)
  (cd "$WS" && if [ -n "$lp" ]; then export LEAN_PATH="$lp"; else unset LEAN_PATH; fi && timeout "$TMO" lake env lean --trust=0 "$@" "$file") > "$log" 2>&1
  rc=$?
  t1=$(date +%s)
  cat "$log"
  say "exit $rc  ($((t1 - t0)) s)"
  STEP[$name]=$rc
  if [ "$rc" -ne 0 ]; then
    fail "$name: lake env lean --trust=0 $file exited $rc"
    grep -nE '(error|sorry)' "$log" | sed 's/^/  diagnostic: /' || true
  elif grep -qE '^[^ ]*:[0-9]+:[0-9]+: error' "$log"; then
    fail "$name: errors reported"
  fi
  if grep -qE "declaration uses .sorry." "$log"; then fail "$name: declaration uses sorry"; fi
}

if [ -z "$NOT_BUILT" ]; then
  hdr "5. builds (lake env lean --trust=0, #print axioms)"
  say "-- model theorem + conditional bilinear lift (selected theorem K32Exact.result)"
  run_lean K32Exact K32Exact.lean "" -o "$WORK/olean/K32Exact.olean"
  if [ "${STEP[K32Exact]}" -eq 0 ]; then
    say "-- fixtures of the accepted packet (valid small witnesses, corrupted and shape-invalid controls)"
    run_lean Fixtures checks/Fixtures.lean "$WORK/olean"
    say "-- second-holder replay: verified 6/8, 7/9 masks through the real check, corrupted controls, antecedent"
    run_lean Replay checks/Replay.lean "$WORK/olean"
  else
    fail "Fixtures, Replay: not built (K32Exact.lean did not compile)"
  fi
  say "-- core-only search check (no Mathlib import; identical clmul/decode/check, see step 2)"
  run_lean CoreCheck search/CoreCheck.lean ""

  hdr "6. axioms (allowed: propext, Classical.choice, Quot.sound)"
  logs=()
  for n in K32Exact Fixtures Replay CoreCheck; do [ -f "$WORK/$n.log" ] && logs+=("$WORK/$n.log"); done
  $PY "$BASE/tools/policy.py" axioms "${logs[@]}" || fail "axiom gate"
  grep -q "^'K32Exact.result' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$WORK/K32Exact.log" \
    && say "PASS #print axioms K32Exact.result = [propext, Classical.choice, Quot.sound]" \
    || fail "#print axioms K32Exact.result missing or different"
  grep -q '^result : ∀ (masks cols : List ℕ), check 32 51 masks cols = true → PolyRMFE 32 51' "$WORK/Replay.log" \
    && say "PASS antecedent: K32Exact.result is conditional on check 32 51 masks cols = true (it is not PolyRMFE 32 51)" \
    || fail "type of K32Exact.result not as recorded"
fi

# ---------------------------------------------------------------- 7. search coverage vs UNKNOWN
hdr "7. search coverage (checked) vs UNKNOWN"
$PY - "$SRC/search/RESULTS.json" <<'PY' || fail "search RESULTS.json"
import json, sys
r = json.load(open(sys.argv[1]))
print("found (32,51) witness:", r["found"])
print("k32_d51:", r["k32_d51"])
print("check1024:", r["check1024"])
print("negativeScope:", r["negativeScope"])
assert r["found"] is False and r["k32_d51"].startswith("UNKNOWN")
print("CLASSIFICATION: kernel-checked = the lift, small witnesses (1,1),(2,3),(3,4),(3,5),(6,8),(7,9) and")
print("  corrupted controls; Python-only exhaustive = (4,4) has 0 decodable tuples; heuristic, no coverage")
print("  claim = random/annealing and structured searches at (32,51) -> UNKNOWN, not UNSAT.")
PY

# ---------------------------------------------------------------- summary
hdr "summary"
say "inputs: $INPUT_ORIGIN"
if [ -n "$NOT_BUILT" ]; then
  say "STATUS: NOT BUILT -- $NOT_BUILT"
  say "K32 status unchanged from the accepted packet: partial (conditional lift only; no PolyRMFE 32 51 witness)"
fi
for n in K32Exact Fixtures Replay CoreCheck; do
  [ -n "${STEP[$n]+x}" ] && say "  $n: exit ${STEP[$n]}"
done
if [ "${#FAILS[@]}" -gt 0 ]; then
  say "RESULT: FAIL (${#FAILS[@]})"
  for f in "${FAILS[@]}"; do say "  - $f"; done
  exit 1
fi
if [ -z "$NOT_BUILT" ]; then
  say "RESULT: PASS -- K32 replay rebuilt; status partial: K32Exact.result is the conditional lift"
  say "  (check 32 51 masks cols = true -> PolyRMFE 32 51); no witness, no exclusion; d*(32) in [51,52]."
fi
exit 0
