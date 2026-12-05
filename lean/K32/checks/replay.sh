#!/usr/bin/env bash
# K32 replay: builds K32Exact.lean (conditional lift, PARTIAL: no PolyRMFE 32 51 witness exists)
# and checks/Fixtures.lean with `lean --trust=0`, prints types and axioms, fails on any problem.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
SRC="$ROOT/lean/K32"
LEAN_HOME="$ROOT/.imd/fetch/lean/lean-4.36.0-linux"
PK="$ROOT/.imd/fetch/lean-packages"
LEAN="$LEAN_HOME/bin/lean"
[ -x "$LEAN" ] || LEAN="$(command -v lean)"
W="$ROOT/test/scratch/k32-replay"; rm -rf "$W"; mkdir -p "$W"
LP="$W"
for d in "$PK"/*; do LP="$LP:$d/.lake/build/lib/lean"; done
export LEAN_PATH="$LP:$LEAN_HOME/lib/lean"
grep -q 'leanprover/lean4:v4.36.0' "$SRC/lean-toolchain"
grep -q fc4f59e577feb1a4956671bc04ac18aaaf8cd842 "$SRC/lake-manifest.json"
for f in "$SRC/K32Exact.lean" "$SRC/checks/Fixtures.lean"; do
  if grep -nE '\bsorry\b|native_decide|bv_decide|^\s*axiom\b' "$f" | grep -v -- '--' ; then echo "FORBIDDEN in $f"; exit 1; fi
done
cp "$SRC/K32Exact.lean" "$W/"
echo "== lean --trust=0 K32Exact.lean"
( cd "$W" && "$LEAN" --trust=0 -o K32Exact.olean K32Exact.lean ) | tee "$W/main.out"
echo "== lean --trust=0 checks/Fixtures.lean"
( cd "$W" && "$LEAN" --trust=0 "$SRC/checks/Fixtures.lean" ) | tee "$W/fix.out"
cat > "$W/Types.lean" <<'EOT'
import K32Exact
#check @K32Exact.lift
#check @K32Exact.result
#print axioms K32Exact.lift
EOT
( cd "$W" && "$LEAN" --trust=0 Types.lean ) | tee "$W/types.out"
for o in main fix types; do
  if grep -qE 'error|sorryAx' "$W/$o.out"; then echo "FAIL: $o"; exit 1; fi
done
grep -q "'K32Exact.result' depends on axioms" "$W/main.out" || { echo "missing axioms line"; exit 1; }
if grep -h 'depends on axioms' "$W"/*.out | grep -oE '\[.*\]' | tr -d '[]' | tr ',' '\n' | sed 's/ //g' | grep -vxE 'propext|Classical.choice|Quot.sound|'; then echo "BAD AXIOM"; exit 1; fi
echo "K32 replay OK (PARTIAL: conditional lift only; no 32/51 witness)"
