#!/usr/bin/env bash
# Independent check for target AS: EIP-8298 SETCODEFROM semantics,
#   lean/AS/SetCodeFromSemantics.lean :: EipAccountSpecs.setCodeFrom_frame_invariants
# Pins: Lean 4.36.0 @611c117b, Mathlib @fc4f59e5 (prebuilt closure), EthLib @212d502f
# (vendored Std-only closure in lean/AS/vendor, verified against SHA256SUMS). Offline.
#
#  1. policy scan of the sources (no sorry / admit / native_decide / bv_decide / axiom decls)
#  2. toolchain + Mathlib closure + pinned manifest revs
#  3. vendored EthLib hashes, then `lake build EthLib.Execution.Evm`
#  4. `lake env lean --trust=0` on SetCodeFromSemantics.lean (its own #print axioms)
#  5. `lake env lean --trust=0` on checks/Fixtures.lean: #check of the theorem types, fixtures
#     (nesting, equal hash, invalid source, mismatched hash, DELEGATECALL same hash, CREATE return),
#     #print axioms of each
#  6. every required declaration has an axioms line, all within {propext, Classical.choice, Quot.sound}
# Exit 0 only if all pass. No toolchain: prints NOT BUILT, exit 3. Compile failure: diagnostics, exit 1.
# Overrides: LEAN_HOME, LEAN_PACKAGES, AS_REPLAY_DIR.
set -uo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SRC="$(cd "$HERE/.." && pwd)"
ROOT="$(cd "$SRC/../.." && pwd)"
LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
MATHLIB_LEAN_SHA256=e71c7fdce49e039b0c2aeb651d8d52b6aa63c88f324a6030e205f71f7232e6a7
WORK="${AS_REPLAY_DIR:-${TMPDIR:-/tmp}/as-work-replay}"
say()  { printf '[as-replay] %s\n' "$*"; }
fail() { printf '[as-replay] FAIL: %s\n' "$1"; exit "${2:-1}"; }

# 1. policy scan
python3 -I - "$SRC/SetCodeFromSemantics.lean" "$HERE/Fixtures.lean" <<'PY' || fail "forbidden construct in source"
import re,sys
for f in sys.argv[1:]:
    code=open(f,encoding='utf-8').read()
    code=re.sub(r'/-.*?-/','',code,flags=re.S); code=re.sub(r'--[^\n]*','',code)
    for w in ('sorry','admit','native_decide','bv_decide','implemented_by','extern'):
        if re.search(r'\b'+w+r'\b',code): print('[as-replay] banned:',w,'in',f); sys.exit(1)
    if re.search(r'^\s*(private\s+)?(axiom|unsafe)\s',code,re.M): print('[as-replay] axiom/unsafe decl in',f); sys.exit(1)
print('[as-replay] policy scan ok')
PY
grep -q '^theorem setCodeFrom_frame_invariants : setCodeFrom_frame_invariants_statement' "$SRC/SetCodeFromSemantics.lean" \
  || fail "target theorem missing from source"

# 2. toolchain
LEAN_HOME="${LEAN_HOME:-$ROOT/.imd/fetch/lean/lean-4.36.0-linux}"
LEAN_PACKAGES="${LEAN_PACKAGES:-$ROOT/.imd/fetch/lean-packages}"
if [ ! -x "$LEAN_HOME/bin/lean" ]; then
  if command -v lean >/dev/null && command -v lake >/dev/null; then LEAN_HOME="$(cd "$(dirname "$(command -v lean)")/.." && pwd)"
  else echo "[as-replay] NOT BUILT: no Lean 4.36.0 toolchain (set LEAN_HOME)"; exit 3; fi
fi
export PATH="$LEAN_HOME/bin:$PATH"
LV="$(lean --version)"; say "toolchain: $LV"
case "$LV" in *4.36.0*"$LEAN_COMMIT"*) ;; *) echo "[as-replay] NOT BUILT: need Lean 4.36.0 @$LEAN_COMMIT"; exit 3;; esac
[ -f "$LEAN_PACKAGES/mathlib/.lake/build/lib/lean/Mathlib.olean" ] || { echo "[as-replay] NOT BUILT: no prebuilt Mathlib at $LEAN_PACKAGES"; exit 3; }
[ "$(sha256sum "$LEAN_PACKAGES/mathlib/Mathlib.lean" | cut -d' ' -f1)" = "$MATHLIB_LEAN_SHA256" ] || fail "Mathlib.lean is not the fc4f59e5 file"
python3 -I - "$LEAN_PACKAGES/mathlib/lake-manifest.json" "$SRC/lake-manifest.json" <<'PY' || fail "dependency revs differ from lean/AS/lake-manifest.json"
import json,sys
m={p['name']:p['rev'] for p in json.load(open(sys.argv[1]))['packages']}
pins={p['name']:p['rev'] for p in json.load(open(sys.argv[2]))['packages']}
assert pins['mathlib']=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842', pins['mathlib']
assert pins['EthLib']=='212d502f4cdecf59985e427a7c31e5a623be5416', pins['EthLib']
for k,v in m.items():
    assert pins.get(k)==v,(k,v,pins.get(k)); print('[as-replay] pin ok %-17s %s'%(k,v))
PY
LP=""; for d in "$LEAN_PACKAGES"/*/.lake/build/lib/lean; do LP="${LP:+$LP:}$d"; done

# 3. vendored EthLib
VEND="$SRC/vendor/EthLib-212d502f"
( cd "$VEND" && sha256sum -c --quiet SHA256SUMS ) || fail "vendored EthLib differs from SHA256SUMS"
say "EthLib 212d502f closure verified ($(wc -l < "$VEND/MODULES.txt") modules)"
B="$WORK/build"; mkdir -p "$B/out"
rm -rf "$B/EthLibSrc"; cp -r "$VEND" "$B/EthLibSrc"
printf 'name = "ASReplay"\n\n[[lean_lib]]\nname = "EthLib"\nsrcDir = "EthLibSrc"\nglobs = ["EthLib.+"]\n' > "$B/lakefile.toml"
echo 'leanprover/lean4:v4.36.0' > "$B/lean-toolchain"
cp "$SRC/SetCodeFromSemantics.lean" "$B/"; cp "$HERE/Fixtures.lean" "$B/"
cd "$B" || fail cd
say "\$ lake build EthLib.Execution.Evm"
lake build EthLib.Execution.Evm > "$WORK/ethlib.log" 2>&1 || { tail -40 "$WORK/ethlib.log"; fail "EthLib build failed"; }
tail -n 1 "$WORK/ethlib.log"
export LEAN_PATH="$B/out:$B/.lake/build/lib/lean:$LP"

# 4. main file
say "sha256 $(sha256sum SetCodeFromSemantics.lean | cut -d' ' -f1)  $(wc -c < SetCodeFromSemantics.lean) bytes"
say "\$ lake env lean --trust=0 SetCodeFromSemantics.lean"
lake env lean --trust=0 -o out/SetCodeFromSemantics.olean SetCodeFromSemantics.lean > "$WORK/main.out" 2>&1; RC=$?
grep -vE 'warning|^\s|^$|Hint|Note:' "$WORK/main.out"
say "exit $RC"
[ $RC -eq 0 ] || { grep -E 'error' "$WORK/main.out"; echo "[as-replay] NOT BUILT"; fail "SetCodeFromSemantics.lean did not compile"; }

# 5. fixtures + theorem types
say "\$ lake env lean --trust=0 checks/Fixtures.lean"
lake env lean --trust=0 Fixtures.lean > "$WORK/fix.out" 2>&1; RC2=$?
cat "$WORK/fix.out"
say "exit $RC2"
[ $RC2 -eq 0 ] || fail "Fixtures.lean failed"

# 6. axioms
python3 -I - "$WORK/main.out" "$WORK/fix.out" <<'PY' || fail "axiom / declaration check failed"
import re,sys
out=open(sys.argv[1]).read()+open(sys.argv[2]).read()
if re.search(r"declaration uses 'sorry'|error:",out): print('[as-replay] sorry or error in output'); sys.exit(1)
allowed={'propext','Classical.choice','Quot.sound'}
seen={}
for n,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out,re.S):
    s={a.strip() for a in ax.split(',') if a.strip()}
    if not s<=allowed: print('[as-replay]',n,'uses',sorted(s-allowed)); sys.exit(1)
    seen[n]=s
for n in re.findall(r"'([^']+)' does not depend on any axioms",out): seen[n]=set()
need=['EipAccountSpecs.setCodeFrom_frame_invariants','EipAccountSpecs.setCodeFromStep_withCallKind',
 'EipAccountSpecs.setCodeFromStep_record','EipAccountSpecs.delegatecall_sameHash_witness',
 'EipAccountSpecs.commitPending_spec','EipAccountSpecs.finishCreation_empty',
 'ASFixtures.nesting','ASFixtures.equalHash','ASFixtures.invalidSource','ASFixtures.mismatchedHash',
 'ASFixtures.delegatecallSameHash','ASFixtures.createReturn']
miss=[n for n in need if n not in seen]
if miss: print('[as-replay] no #print axioms line for',miss); sys.exit(1)
print('[as-replay] axioms ok: %d declarations, all within {propext, Classical.choice, Quot.sound}'%len(seen))
PY
say "RESULT: OK — EipAccountSpecs.setCodeFrom_frame_invariants proved (statement of lean/AS; see STATUS.json for board status)"
