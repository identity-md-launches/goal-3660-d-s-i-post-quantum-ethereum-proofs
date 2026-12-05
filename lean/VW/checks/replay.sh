#!/usr/bin/env bash
# Independent check of VW (wire format): builds lean/VW/WireRefinement.lean + checks/Appendix.lean with
# `lake env lean --trust=0` (Lean 4.36.0 / Mathlib fc4f59e5), prints theorem types, `#print axioms` and
# the fixture, and fails on any error, sorry, forbidden tactic/axiom, or a missing declaration.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
SRC="$ROOT/lean/VW/WireRefinement.lean"
APP="$ROOT/lean/VW/checks/Appendix.lean"
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
OUT="$TMP/out.txt"

# 1. source hygiene
if grep -nE '\bsorry\b|native_decide|bv_decide|^\s*axiom\b|\bunsafe\b|implemented_by|extern|@\[csimp' "$SRC" "$APP"; then
  echo "FAIL: forbidden construct in source"; exit 1
fi
grep -q 'theorem result' "$SRC" || { echo "FAIL: VW.result missing"; exit 1; }
cat "$SRC" "$APP" > "$TMP/Replay.lean"

# 2. pick the toolchain: a lake project with mathlib if present, else the prebuilt fetches
FETCH="$ROOT/.imd/fetch"
LEANBIN="$(ls -d "$FETCH"/lean/lean-4.36.0-*/bin 2>/dev/null | head -1 || true)"
[ -n "$LEANBIN" ] && export PATH="$LEANBIN:$PATH"
command -v lean >/dev/null || { echo "FAIL: no lean 4.36.0 on this machine (not built)"; exit 1; }
lean --version | grep -q '4\.36\.0' || { echo "FAIL: lean is not 4.36.0"; exit 1; }
if command -v lake >/dev/null && [ -d "$ROOT/lean/VW/.lake/packages/mathlib" ]; then
  CMD=(bash -c "cd '$ROOT/lean/VW' && lake env lean --trust=0 '$TMP/Replay.lean'")
else
  LP="$(ls -d "$FETCH"/lean/lean-4.36.0-*/lib/lean | head -1)"
  for d in "$FETCH"/lean-packages/*; do LP="$LP:$d/.lake/build/lib/lean"; done
  export LEAN_PATH="$LP"
  CMD=(lean --trust=0 "$TMP/Replay.lean")   # what `lake env lean --trust=0` runs, on the prebuilt packages
fi
echo "command: ${CMD[*]}"
set +e; "${CMD[@]}" > "$OUT" 2>&1; RC=$?; set -e
cat "$OUT"
echo "exit: $RC"
[ "$RC" -eq 0 ] || { echo "FAIL: build failed"; exit 1; }
if grep -qE 'error|sorryAx|declaration uses' "$OUT"; then echo "FAIL: errors or sorry in output"; exit 1; fi

# 3. axioms: every printed set within the allowed three, all seven declarations present
N=$(grep -c "depends on axioms" "$OUT" || true)
[ "$N" -eq 7 ] || { echo "FAIL: expected 7 #print axioms lines, got $N"; exit 1; }
if grep "depends on axioms" "$OUT" | sed 's/.*\[//; s/\].*//' | tr ',' '\n' | sed 's/ //g' \
   | grep -vxE 'propext|Classical.choice|Quot.sound|'; then
  echo "FAIL: axiom outside propext/Classical.choice/Quot.sound"; exit 1
fi
for d in strict_refines canonical prefix_free writer_refines readProof_spec read_append result; do
  grep -q "'VW.$d' depends on axioms" "$OUT" || { echo "FAIL: missing axioms line for $d"; exit 1; }
done

# 4. fixture (Rust unit test): length 148, round trip, trailing byte and truncation rejected
FX="$(grep -xE '148|true' "$OUT" | tr '\n' ' ')"
[ "$FX" = "148 true true true true " ] || { echo "FAIL: fixture output '$FX'"; exit 1; }
echo "OK: VW replay passed (partial scope: transcription of wire.rs; see lean/VW/STATUS.json)"
