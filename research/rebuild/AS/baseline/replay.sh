#!/usr/bin/env bash
# Independent round-4 replay of the accepted AS source (lean/AS/SetCodeFromSemantics.lean)
# at goal trunk de429538e1683e38b16eb1fead32632aac32bc0d, built UNCHANGED with its original
# imports (`import Mathlib`, `import EthLib.Execution.Evm`), pins:
#   Lean 4.36.0 @611c117b, Mathlib @fc4f59e5, EthLib @212d502f (+ its Std-only import closure).
#
# Steps
#   1. git archive the proof inputs at the pinned trunk commit; verify their sha256.
#   2. locate the Lean 4.36.0 toolchain and the prebuilt Mathlib closure (offline);
#      verify toolchain commit and Mathlib.lean / manifest hashes.
#   3. verify the vendored EthLib sources (vendor/EthLib-212d502f/SHA256SUMS).
#   4. lake build EthLib.Execution.Evm from the vendored sources (offline, local lean_lib).
#   5. lake env lean --trust=0 SetCodeFromSemantics.lean (unchanged file) -> its own #print axioms.
#   6. lake env lean --trust=0 checks/AxiomsCheck.lean: #print axioms for every accepted lemma,
#      #check of the type definitions / statement, and an absence check of the target theorem.
#   7. policy: reject sorry / native_decide / bv_decide / `axiom` decls in the source, and any
#      printed axiom outside {propext, Classical.choice, Quot.sound}.
# Exit 0 only if every step passes.  A missing toolchain prints "NOT BUILT" and exits 3; a failed
# compile prints the compiler diagnostics (file:line:col) and exits 1.
#
# Overrides: LEAN_HOME (dir with bin/lean, bin/lake), LEAN_PACKAGES (dir with mathlib/, batteries/, ...),
#            REPLAY_WORK (work dir; default $TMPDIR/as-baseline-replay).
set -uo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../../../.." && pwd)"
TRUNK=de429538e1683e38b16eb1fead32632aac32bc0d
AS_SHA256=d4977c915d41c1895299c7f9503cf435b1ba4629d033bd1ca8f9aa844cc548f2
AS_MANIFEST_SHA256=$(awk '$2=="lean/AS/lake-manifest.json"{print $1}' "$HERE/inputs.sha256")
LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
MATHLIB_LEAN_SHA256=e71c7fdce49e039b0c2aeb651d8d52b6aa63c88f324a6030e205f71f7232e6a7  # Mathlib.lean @fc4f59e5
ALLOWED_AXIOMS="propext Classical.choice Quot.sound"
WORK="${REPLAY_WORK:-${TMPDIR:-/tmp}/as-baseline-replay}"

say()  { printf '[replay] %s\n' "$*"; }
fail() { printf '[replay] FAIL: %s\n' "$*"; printf '[replay] RESULT: FAILED (exit %s)\n' "${2:-1}"; exit "${2:-1}"; }

# ---- 1. proof inputs from git archive at the pinned trunk ---------------------------------
say "trunk $TRUNK (git archive lean/AS)"
rm -rf "$WORK/src"; mkdir -p "$WORK/src"
if git -C "$ROOT" cat-file -e "$TRUNK^{commit}" 2>/dev/null; then
  git -C "$ROOT" archive "$TRUNK" lean/AS | tar -x -C "$WORK/src" || fail "git archive failed"
else
  fail "commit $TRUNK not in this clone (fetch it: git fetch origin $TRUNK)" 4
fi
( cd "$WORK/src" && sha256sum -c --quiet "$HERE/inputs.sha256" ) || fail "proof inputs differ from inputs.sha256"
say "inputs verified: SetCodeFromSemantics.lean sha256 $AS_SHA256"
[ "$(sha256sum "$WORK/src/lean/AS/SetCodeFromSemantics.lean" | cut -d' ' -f1)" = "$AS_SHA256" ] || fail "AS source hash"

# ---- 2. toolchain + Mathlib closure ---------------------------------------------------------
LEAN_HOME="${LEAN_HOME:-$ROOT/.imd/fetch/lean/lean-4.36.0-linux}"
LEAN_PACKAGES="${LEAN_PACKAGES:-$ROOT/.imd/fetch/lean-packages}"
if [ ! -x "$LEAN_HOME/bin/lean" ] || [ ! -x "$LEAN_HOME/bin/lake" ]; then
  if command -v lean >/dev/null && command -v lake >/dev/null; then
    LEAN_HOME="$(cd "$(dirname "$(command -v lean)")/.." && pwd)"
  else
    printf '[replay] NOT BUILT: no Lean 4.36.0 toolchain (set LEAN_HOME)\n'; exit 3
  fi
fi
export PATH="$LEAN_HOME/bin:$PATH"
LV="$(lean --version)"; say "toolchain: $LV"
case "$LV" in *"4.36.0"*"$LEAN_COMMIT"*) ;; *) printf '[replay] NOT BUILT: toolchain is not 4.36.0 @%s\n' "$LEAN_COMMIT"; exit 3;; esac
[ -f "$LEAN_PACKAGES/mathlib/.lake/build/lib/lean/Mathlib.olean" ] || { printf '[replay] NOT BUILT: no prebuilt Mathlib at %s (set LEAN_PACKAGES)\n' "$LEAN_PACKAGES"; exit 3; }
[ "$(sha256sum "$LEAN_PACKAGES/mathlib/Mathlib.lean" | cut -d' ' -f1)" = "$MATHLIB_LEAN_SHA256" ] || fail "Mathlib.lean is not the fc4f59e5 file"
# every Mathlib dependency rev in the fetched Mathlib manifest equals the rev pinned in lean/AS/lake-manifest.json
python3 -I - "$LEAN_PACKAGES/mathlib/lake-manifest.json" "$WORK/src/lean/AS/lake-manifest.json" <<'PY' || fail "dependency revs differ from lean/AS/lake-manifest.json"
import json,sys
m={p['name']:p['rev'] for p in json.load(open(sys.argv[1]))['packages']}
a=json.load(open(sys.argv[2]))['packages']; pins={p['name']:p['rev'] for p in a}
assert pins['mathlib']=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842', pins['mathlib']
assert pins['EthLib']=='212d502f4cdecf59985e427a7c31e5a623be5416', pins['EthLib']
for k,v in m.items():
    assert pins.get(k)==v, (k,v,pins.get(k))
    print('[replay] pin ok %-17s %s' % (k,v))
PY
LP=""
for d in "$LEAN_PACKAGES"/*/.lake/build/lib/lean; do LP="${LP:+$LP:}$d"; done

# ---- 3. vendored EthLib --------------------------------------------------------------------
VEND="$HERE/vendor/EthLib-212d502f"
( cd "$VEND" && sha256sum -c --quiet SHA256SUMS ) || fail "vendored EthLib sources differ from SHA256SUMS"
say "EthLib 212d502f closure verified: $(wc -l < "$VEND/MODULES.txt") modules (Std-only imports)"

# ---- 4. build EthLib.Execution.Evm (offline) -------------------------------------------------
B="$WORK/build"; mkdir -p "$B"
rm -rf "$B/EthLibSrc"; cp -r "$VEND" "$B/EthLibSrc"
cat > "$B/lakefile.toml" <<'TOML'
name = "ASReplay"

[[lean_lib]]
name = "EthLib"
srcDir = "EthLibSrc"
globs = ["EthLib.+"]
TOML
cat > "$B/lean-toolchain" <<'TC'
leanprover/lean4:v4.36.0
TC
cp "$WORK/src/lean/AS/SetCodeFromSemantics.lean" "$B/SetCodeFromSemantics.lean"
mkdir -p "$B/checks"; cp "$HERE/checks/AxiomsCheck.lean" "$B/checks/AxiomsCheck.lean"
cd "$B" || fail "cd"
say "\$ lake build EthLib.Execution.Evm   (vendored EthLib 212d502f)"
if ! lake build EthLib.Execution.Evm > "$WORK/ethlib-build.log" 2>&1; then
  tail -n 60 "$WORK/ethlib-build.log"; fail "EthLib build failed (log above)"
fi
tail -n 2 "$WORK/ethlib-build.log"
export LEAN_PATH="$B/.lake/build/lib/lean:$LP${LEAN_PATH:+:$LEAN_PATH}"

# ---- 5. the unchanged accepted file ---------------------------------------------------------
mkdir -p "$B/out"
say "\$ lake env lean --trust=0 SetCodeFromSemantics.lean   (unchanged, import Mathlib + import EthLib.Execution.Evm)"
T0=$(date +%s)
lake env lean --trust=0 -o "$B/out/SetCodeFromSemantics.olean" SetCodeFromSemantics.lean > "$WORK/main.out" 2>&1
RC=$?; T1=$(date +%s)
cat "$WORK/main.out"
say "exit $RC  ($((T1-T0)) s)"
[ $RC -eq 0 ] || fail "SetCodeFromSemantics.lean did not compile: NOT BUILT (diagnostics above)" 1

# ---- 6. axioms of every accepted lemma + definitions + target-theorem absence -----------------
export LEAN_PATH="$B/out:$LEAN_PATH"
say "\$ lake env lean --trust=0 checks/AxiomsCheck.lean"
lake env lean --trust=0 checks/AxiomsCheck.lean > "$WORK/axioms.out" 2>&1
RC2=$?
cat "$WORK/axioms.out"
say "exit $RC2"
[ $RC2 -eq 0 ] || fail "AxiomsCheck.lean failed (diagnostics above)" 1

# ---- 7. policy ----------------------------------------------------------------------------
python3 -I - "$B/SetCodeFromSemantics.lean" "$WORK/main.out" "$WORK/axioms.out" "$ALLOWED_AXIOMS" <<'PY' || fail "policy check failed"
import re,sys
src=open(sys.argv[1]).read()
# strip comments before scanning for banned tactics
code=re.sub(r'/-.*?-/','',src,flags=re.S); code=re.sub(r'--[^\n]*','',code)
bad=[w for w in ('sorry','native_decide','bv_decide','admit') if re.search(r'\b'+w+r'\b',code)]
if re.search(r'^\s*(private\s+)?axiom\s',code,re.M): bad.append('axiom declaration')
allowed=set(sys.argv[4].split())
outs=open(sys.argv[2]).read()+open(sys.argv[3]).read()
if re.search(r"declaration uses 'sorry'|: error|error:",outs): bad.append('sorry/error in output')
n=0
for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",outs):
    s={a.strip() for a in ax.split(',') if a.strip()}
    if not s<=allowed: bad.append('%s uses %s'%(name,sorted(s-allowed)))
    n+=1
for name in re.findall(r"'([^']+)' does not depend on any axioms",outs): n+=1
if n<9: bad.append('only %d #print axioms lines'%n)
if bad: print('[replay] policy violations:',bad); sys.exit(1)
print('[replay] policy ok: %d #print axioms lines, all within {%s}; no sorry/native_decide/bv_decide/axiom in source'%(n,', '.join(sorted(allowed))))
PY
# ---- 8. (informational) the earlier round-2 import-light replay, recorded separately ------------
# Same file minus line 1 (`import Mathlib`), compiled as a separate scratch copy; the accepted file
# above is never edited.  Its outcome does not change the exit code: the full build is the result.
say "--- informational: round-2 import-light variant (file minus line 1 'import Mathlib') ---"
mkdir -p "$B/light"; tail -n +2 SetCodeFromSemantics.lean > "$B/light/NoMathlib.lean"
lake env lean --trust=0 light/NoMathlib.lean > "$WORK/light.out" 2>&1
RC3=$?
grep "depends on axioms" "$WORK/light.out"
say "import-light exit $RC3 (informational; full-build exit above is the replay's result)"

grep -q "AS_TARGET_THEOREM_ABSENT" "$WORK/axioms.out" && say "target theorem EipAccountSpecs.setCodeFrom_frame_invariants: ABSENT at $TRUNK -> status partial"
say "RESULT: OK (built unchanged file at $TRUNK; status of the target node: partial)"
exit 0
