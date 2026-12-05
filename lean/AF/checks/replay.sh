#!/usr/bin/env bash
# Independent check for target AF (PqAccountEipsSpec.lean). Status of the artifact: PARTIAL
# (see lean/AF/STATUS.json); this script verifies that everything the file states compiles.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
SRC="$ROOT/lean/AF"
W="${AF_REPLAY_DIR:-$ROOT/test/scratch/af-replay}"
for t in "$ROOT/.imd/fetch/lean/lean-4.36.0-linux/bin" "$HOME/.elan/bin"; do
  [ -x "$t/lake" ] && PATH="$t:$PATH"
done
command -v lake >/dev/null || { echo "FAIL: no lake on PATH"; exit 2; }
lean --version | grep -q "4.36.0.*611c117b" || { echo "FAIL: need Lean 4.36.0 (611c117b)"; exit 2; }

# 1. forbidden constructs in the source
if grep -nE '\bsorry\b|native_decide|bv_decide|^\s*(axiom|unsafe|partial)\b' "$SRC/PqAccountEipsSpec.lean"; then
  echo "FAIL: forbidden construct in source"; exit 1
fi
# 2. pinned manifest hashes
grep -q '212d502f4cdecf59985e427a7c31e5a623be5416' "$SRC/lake-manifest.json"
grep -q 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842' "$SRC/lake-manifest.json"

mkdir -p "$W"
cp "$SRC/lakefile.toml" "$SRC/lake-manifest.json" "$SRC/lean-toolchain" "$W/"
cp "$SRC/PqAccountEipsSpec.lean" "$W/"
cd "$W"
echo "\$ lake exe cache get"; lake exe cache get || echo "(cache get failed; building from source)"
echo "\$ lake build EthLib.Execution.Evm"; lake build EthLib.Execution.Evm

# 3. theorem types + axioms: the file plus #check lines
cp PqAccountEipsSpec.lean Replay.lean
cat >> Replay.lean <<'EOT'

#check @EipAccountSpecs.frameIntrospection_well_formed
#check @EipAccountSpecs.runFrame_rollback
#check @EipAccountSpecs.xapprove_payment
#check @EipAccountSpecs.mode_translation
#check @EipAccountSpecs.evmStep_spec
#check @EipAccountSpecs.evm_frameDataCopy
EOT
echo "\$ lake env lean --trust=0 Replay.lean"
set +e
lake env lean --trust=0 Replay.lean > out.txt 2>&1
rc=$?
set -e
grep -vE 'warning|^\s|^$|Hint|Note:' out.txt | head -80 || true
echo "exit=$rc"
[ $rc -eq 0 ] || { echo "FAIL: lean exited $rc"; tail -40 out.txt; exit 1; }
if grep -E ': error|error:|declaration uses .sorry.' out.txt; then echo "FAIL"; exit 1; fi
for t in frameIntrospection_well_formed runFrame_rollback xapprove_payment mode_translation evmStep_spec evm_frameDataCopy; do
  grep -q "'EipAccountSpecs.$t' depends on axioms" out.txt || { echo "FAIL: no axioms line for $t"; exit 1; }
done
grep "depends on axioms" out.txt | while read -r l; do
  inner=${l#*\[}; inner=${inner%\]*}
  IFS=',' read -ra A <<< "$inner"
  for a in "${A[@]}"; do a=${a// /}; case "$a" in propext|Classical.choice|Quot.sound|"") ;; *) echo "FAIL: axiom $a"; exit 1;; esac; done
done
grep -q 'frameIntrospection_well_formed' out.txt && echo "OK (artifact status: partial; all stated lemmas checked)"
