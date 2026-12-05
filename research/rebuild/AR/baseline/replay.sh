#!/usr/bin/env bash
# Independent replay of lean/AR at de429538e1683e38b16eb1fead32632aac32bc0d.
# Usage (repo root): bash research/rebuild/AR/baseline/replay.sh
# Env: BUILD_DIR (default test/scratch/replay-build), LEAN_HOME, PKG_DIR.
# Exit 0 only if every module and the AR source compile with `lake env lean --trust=0`
# (or the recorded LEAN_PATH fallback), the axioms are inside the allowed set and
# the source holds no sorry/native_decide/bv_decide. Otherwise exit 1 ("not built").
set -u
ROOT=$(git rev-parse --show-toplevel); cd "$ROOT"
BASE=research/rebuild/AR/baseline
PIN=de429538e1683e38b16eb1fead32632aac32bc0d
SRC_SHA=b7cc9719ba4c2fb2f790e49c66a774d3c6f01f3e4005348817d6da71220fc306
LEAN_HOME=${LEAN_HOME:-$ROOT/.imd/fetch/lean/lean-4.36.0-linux}
PKG=${PKG_DIR:-$ROOT/.imd/fetch/lean-packages}
BUILD=${BUILD_DIR:-$ROOT/test/scratch/replay-build}
LOG=$BUILD/replay.log
mkdir -p "$BUILD"; : > "$LOG"
say() { echo "$@" | tee -a "$LOG"; }
fail() { say "NOT BUILT: $*"; exit 1; }
export PATH=$LEAN_HOME/bin:$PATH
command -v lean >/dev/null && command -v lake >/dev/null || fail "Lean toolchain missing at $LEAN_HOME"
say "== toolchain"; lean --version | tee -a "$LOG"
lean --version | grep -q '4\.36\.0' || fail "wrong Lean version"
lean --version | grep -q '611c117b' || say "note: commit 611c117b not shown in lean --version"
for p in mathlib batteries aesop Qq proofwidgets plausible LeanSearchClient importGraph; do
  [ -d "$PKG/$p/.lake/build/lib/lean" ] || fail "prebuilt package $p missing in $PKG"; done
grep -A3 '"name": "mathlib"' "$PKG/mathlib/lake-manifest.json" >/dev/null 2>&1
say "== verify vendored EthLib closure hashes (EthLib @ 212d502f4cdecf59985e427a7c31e5a623be5416)"
(cd $BASE/deps/EthLib && sha256sum -c ../SHA256SUMS --quiet) >>"$LOG" 2>&1 || fail "dependency hash mismatch"
say "ok: $(wc -l < $BASE/deps/SHA256SUMS) files match"
say "== extract proof inputs with git archive at $PIN"
rm -rf "$BUILD/src" "$BUILD/proj"; mkdir -p "$BUILD/src"
git archive "$PIN" lean/AR | tar -x -C "$BUILD/src" || fail "git archive failed"
SRC=$BUILD/src/lean/AR
[ "$(sha256sum $SRC/IrreversibleEcdsaRetirement.lean | cut -d' ' -f1)" = "$SRC_SHA" ] || fail "source hash differs"
say "ok: IrreversibleEcdsaRetirement.lean sha256 $SRC_SHA"
say "== forbidden-construct scan"
if grep -nE '\b(sorry|native_decide|bv_decide)\b|^\s*axiom\b' $SRC/IrreversibleEcdsaRetirement.lean | grep -v '^\s*[0-9]*:\s*--'; then fail "forbidden construct in source"; fi
say "ok: none"

LP=""
for p in mathlib batteries aesop Qq proofwidgets plausible LeanSearchClient importGraph; do LP="$LP:$PKG/$p/.lake/build/lib/lean"; done
OL=$BUILD/ethlib-olean; mkdir -p "$OL"
export LEAN_PATH="${LP#:}:$OL"
say "== compile EthLib closure ($(wc -l < $BASE/deps/closure.txt) modules, one at a time)"
n=0
while read -r m; do
  rel=$(echo "$m" | tr . /)
  [ -f "$OL/$rel.olean" ] && [ "$OL/$rel.olean" -nt "$BASE/deps/EthLib/$rel.lean" ] && continue
  mkdir -p "$OL/$(dirname $rel)"
  ( cd $BASE/deps/EthLib && lean -o "$OL/$rel.olean" -i "$OL/$rel.ilean" "$rel.lean" ) >"$BUILD/mod.out" 2>&1
  rc=$?
  if [ $rc -ne 0 ]; then rm -f "$OL/$rel".olean*; cat "$BUILD/mod.out" | tee -a "$LOG"; fail "module $m failed to compile (exit $rc), file $BASE/deps/EthLib/$rel.lean"; fi
  n=$((n+1))
done < $BASE/deps/closure.txt
say "compiled $n modules this run"

say "== lake workspace for 'lake env lean --trust=0'"
PROJ=$BUILD/proj; mkdir -p $PROJ/.lake/packages
cp $SRC/lakefile.toml $SRC/lake-manifest.json $SRC/lean-toolchain $SRC/IrreversibleEcdsaRetirement.lean $PROJ/
for p in mathlib batteries aesop Qq proofwidgets plausible LeanSearchClient importGraph; do ln -sfn "$PKG/$p" $PROJ/.lake/packages/$p; done
mkdir -p $PROJ/.lake/packages/EthLib/.lake/build/lib/lean
cp -r $OL/. $PROJ/.lake/packages/EthLib/.lake/build/lib/lean/
cd $PROJ
RUNNER="lake env lean"; run_lean() { lake env lean "$@"; }
unset LEAN_PATH
if ! lake env true >"$BUILD/lakeenv.out" 2>&1; then
  say "lake env unusable offline ($(head -c 300 $BUILD/lakeenv.out | tr '\n' ' ')); using direct lean with LEAN_PATH"
  export LEAN_PATH="${LP#:}:$OL"; RUNNER="lean (direct, LEAN_PATH fallback)"; run_lean() { lean "$@"; }
fi
say "\$ $RUNNER --trust=0 IrreversibleEcdsaRetirement.lean"
run_lean --trust=0 -o $BUILD/IrreversibleEcdsaRetirement.olean IrreversibleEcdsaRetirement.lean >$BUILD/ar.out 2>&1; rc=$?
tee -a "$LOG" < $BUILD/ar.out; say "exit: $rc"
[ $rc -eq 0 ] || fail "AR source did not compile"
export LEAN_PATH="${LEAN_PATH:-}"
if [ -z "$LEAN_PATH" ]; then LEAN_PATH=$(lake env printenv LEAN_PATH); fi
export LEAN_PATH="$LEAN_PATH:$BUILD"
cp "$ROOT/$BASE/fixtures/Inspect.lean" $BUILD/Inspect.lean
say "\$ $RUNNER --trust=0 fixtures/Inspect.lean   (prints/classifies declarations)"
( cd $BUILD && lean --trust=0 Inspect.lean ) >$BUILD/inspect.out 2>&1; rc=$?
tee -a "$LOG" < $BUILD/inspect.out; say "exit: $rc"
[ $rc -eq 0 ] || fail "inspection fixture failed"
grep -q "depends on axioms" $BUILD/inspect.out || fail "no #print axioms output"
bad=$(grep "depends on axioms" $BUILD/inspect.out | grep -oE '\[.*\]' | tr -d '[]' | tr ',' '\n' | sed 's/ //g' | grep -vxE 'propext|Classical.choice|Quot.sound|')
[ -z "$bad" ] || fail "disallowed axioms: $bad"
grep -q "sorryAx" $BUILD/ar.out $BUILD/inspect.out && fail "sorryAx present"
grep -q "ecdsa_retirement_irreversible: ABSENT" $BUILD/inspect.out && say "RESULT: built; target theorem ecdsa_retirement_irreversible ABSENT (only the _statement def exists): status partial"
say "BUILT (replay exit 0)"
cp "$LOG" "$ROOT/$BASE/last-replay.log" 2>/dev/null || true
exit 0
