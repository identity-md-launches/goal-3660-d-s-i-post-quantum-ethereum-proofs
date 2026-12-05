#!/usr/bin/env bash
# Replays the VA proof: build with --trust=0, show theorem types, #print axioms,
# reject forbidden tactics/axioms, and check the assembled bundle matches the source.
# NOTE: proof status is PARTIAL (Mathlib-only transcription; no EthLib import, canonical
# statement exceeds the 32768-byte cap). No submission envelope is produced.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
VA="$ROOT/lean/VA"
SRC="$VA/SphincsVerifierConformance.lean"
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT

if [ -d "$ROOT/.imd/fetch/lean/lean-4.36.0-linux/bin" ]; then
  export PATH="$ROOT/.imd/fetch/lean/lean-4.36.0-linux/bin:$PATH"
fi
LP=""
if [ -d "$ROOT/.imd/fetch/lean-packages/mathlib" ]; then
  for d in "$ROOT/.imd/fetch/lean-packages"/*; do LP="$LP:$d/.lake/build/lib/lean"; done
  export LEAN_PATH="${LP#:}"
  LEAN=(lean --trust=0)
else
  LEAN=(bash -c 'cd "$0" && lake env lean --trust=0 "$@"' "$VA")
fi
lean --version 2>/dev/null || true

if grep -nE '\b(sorry|native_decide|bv_decide)\b|^\s*axiom\b' "$SRC"; then
  echo "FAIL: forbidden construct in source" >&2; exit 1
fi

cp "$SRC" "$TMP/Check.lean"
cat >> "$TMP/Check.lean" <<'LEAN'
#check @VA.result
#print VA.RoleSeparation
#print VA.CodecAgreement
#print VA.VerifyAgreement
#print axioms VA.result
LEAN
if [ "${#LEAN[@]}" -eq 2 ] && [ "${LEAN[0]}" = lean ]; then
  (cd "$VA" && "${LEAN[@]}" "$TMP/Check.lean") > "$TMP/out.txt" 2>&1 || { cat "$TMP/out.txt"; echo "FAIL: build" >&2; exit 1; }
else
  cp "$TMP/Check.lean" "$VA/.Check.lean"
  (cd "$VA" && lake env lean --trust=0 .Check.lean) > "$TMP/out.txt" 2>&1 || { rm -f "$VA/.Check.lean"; cat "$TMP/out.txt"; echo "FAIL: build" >&2; exit 1; }
  rm -f "$VA/.Check.lean"
fi
cat "$TMP/out.txt"
if grep -q "error" "$TMP/out.txt"; then echo "FAIL: errors" >&2; exit 1; fi
# the last #print axioms line must list only the allowed axioms
AX="$(grep "depends on axioms" "$TMP/out.txt" | tail -1)"
[ -n "$AX" ] || { echo "FAIL: no axiom line (no axioms line for result)" >&2; exit 1; }
REST="$(echo "$AX" | sed -E 's/.*\[(.*)\].*/\1/' | tr ',' '\n' | sed 's/ //g' | grep -vxE 'propext|Classical.choice|Quot.sound' || true)"
[ -z "$REST" ] || { echo "FAIL: disallowed axioms: $REST" >&2; exit 1; }
grep -q "sorryAx" "$TMP/out.txt" && { echo "FAIL: sorryAx" >&2; exit 1; }

# assembled bundle must equal the standalone source; its packaged copy must also build
python3 -I "$VA/checks/prepare_bundle.py" "$TMP/Packaged.lean" || { echo "FAIL: bundle drift" >&2; exit 1; }
if [ -n "$LP" ]; then
  (cd "$VA" && lean --trust=0 "$TMP/Packaged.lean") > "$TMP/pk.txt" 2>&1 || { cat "$TMP/pk.txt"; echo "FAIL: packaged build" >&2; exit 1; }
else
  cp "$TMP/Packaged.lean" "$VA/.Packaged.lean"
  (cd "$VA" && lake env lean --trust=0 .Packaged.lean) > "$TMP/pk.txt" 2>&1 || { rm -f "$VA/.Packaged.lean"; cat "$TMP/pk.txt"; echo "FAIL: packaged build" >&2; exit 1; }
  rm -f "$VA/.Packaged.lean"
fi
cat "$TMP/pk.txt"
grep -q "error" "$TMP/pk.txt" && { echo "FAIL: packaged errors" >&2; exit 1; }
echo "replay OK (PARTIAL proof: Mathlib-only transcription, canonical size cap unmet)"
