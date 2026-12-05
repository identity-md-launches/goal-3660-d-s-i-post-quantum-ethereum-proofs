#!/bin/bash
# Independent check of lean/Q02/TweakableHashDomainSep.lean.
# Pins: Lean 4.36.0 (611c117b), Mathlib fc4f59e5, EthLib 212d502f, PolyFun 7f64d8b2.
# Compiles the needed EthLib/PolyFun closure into a scratch dir, then runs
# `lake env ... lean --trust=0` on the proof; fails on errors, sorry, native_decide, bv_decide,
# a missing theorem/axiom report, or any axiom beyond propext, Classical.choice, Quot.sound.
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
SRC=$ROOT/lean/Q02/TweakableHashDomainSep.lean
W=$(mktemp -d "${TMPDIR:-/tmp}/q02replay.XXXXXX"); trap 'rm -rf "$W"' EXIT
LEANBIN=$ROOT/.imd/fetch/lean/lean-4.36.0-linux/bin
[ -x "$LEANBIN/lean" ] && export PATH=$LEANBIN:$PATH
lean --version | grep -q "4.36.0.*611c117b" || { echo "FAIL: need Lean 4.36.0 (611c117b)"; exit 1; }
PK=$ROOT/.imd/fetch/lean-packages
[ -d "$PK/mathlib/.lake/build/lib/lean" ] || { echo "FAIL: prebuilt Mathlib missing at $PK"; exit 1; }
LP=$W/build
for p in mathlib batteries Qq aesop proofwidgets importGraph plausible LeanSearchClient Cli; do LP=$LP:$PK/$p/.lake/build/lib/lean; done
# no sorry / native_decide / bv_decide in the source (comments excluded)
if grep -vE '^\s*(--|/-)' "$SRC" | grep -nE '\b(sorry|native_decide|bv_decide|axiom)\b'; then echo "FAIL: forbidden token"; exit 1; fi
clone() { git clone -q "https://github.com/$1" "$W/src/$2" && git -C "$W/src/$2" checkout -q "$3" \
  && [ "$(git -C "$W/src/$2" rev-parse HEAD)" = "$3" ] || { echo "FAIL: clone/verify $2"; exit 1; }; }
mkdir -p "$W/src"
clone ethereum/EthLib EthLib 212d502f4cdecf59985e427a7c31e5a623be5416
clone Verified-zkEVM/PolyFun PolyFun 7f64d8b21a0e52d5f84b1a9477e9e65e44edf429
MODS="EthLib.Cryptography.Proofs.Sphincs.Address EthLib.Cryptography.Proofs.Sphincs.TweakableHash EthLib.Cryptography.Proofs.Xmss.Address EthLib.Cryptography.Proofs.Xmss.TweakableHash EthLib.Cryptography.Sphincs.Digest EthLib.Cryptography.Sphincs.Fors EthLib.Cryptography.Sphincs.Ots EthLib.Cryptography.Sphincs.Tree EthLib.Cryptography.Xmss.Tree"
export LEAN_PATH=$LP
for m in $(python3 -I "$ROOT/lean/Q02/checks/closure.py" "$W/src/EthLib" "$W/src/PolyFun" $MODS); do
  r=${m%%.*}; f=$W/src/$r/$(echo "$m" | tr . /).lean; o=$W/build/$(echo "$m" | tr . /); mkdir -p "$(dirname "$o")"
  (cd "$(dirname "$f")" && lean --trust=0 -R "$W/src/$r" -o "$o.olean" -i "$o.ilean" "$f" >"$W/dep.log" 2>&1)
  [ -f "$o.olean" ] || { echo "FAIL: dependency $m"; cat "$W/dep.log"; exit 1; }
done
echo "== lake env lean --trust=0 lean/Q02/TweakableHashDomainSep.lean"
mkdir -p "$W/lk" && cp "$ROOT/lean/Q02/lean-toolchain" "$W/lk/" && printf 'name = "q02empty"\n' > "$W/lk/lakefile.toml"
if command -v lake >/dev/null; then RUN="lake env env LEAN_PATH=$LP"; else RUN="env LEAN_PATH=$LP"; fi
(cd "$W/lk" && $RUN lean --trust=0 "$SRC") >"$W/out.log" 2>&1; EC=$?
grep -v "linter\|^Note\|^$" "$W/out.log" | sed -n 1,40p
echo "exit: $EC"
[ $EC -eq 0 ] || { echo "FAIL: lean exit $EC"; exit 1; }
grep -q "error" "$W/out.log" && { echo "FAIL: errors"; exit 1; }
grep -q "declaration uses" "$W/out.log" && { echo "FAIL: sorry"; exit 1; }
for t in tweakEncoding_injective hMsg_wotsEnc_coincide sphincs_truncation_collision sphincs_hMsg_ne_addressed_of_not_enc; do
  grep -q "'Wave3.Qrom.*$t' depends on axioms" "$W/out.log" || { echo "FAIL: no axiom report for $t"; exit 1; }
done
grep -q "^tweakEncoding_injective :" "$W/out.log" || { echo "FAIL: theorem type not shown"; exit 1; }
BAD=$(grep "depends on axioms" "$W/out.log" | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Classical.choice|Quot.sound|')
[ -z "$BAD" ] || { echo "FAIL: axioms outside the allowed three: $BAD"; exit 1; }
grep -q "no axioms" "$W/out.log" || true
echo "OK: Q02 replay passed"
