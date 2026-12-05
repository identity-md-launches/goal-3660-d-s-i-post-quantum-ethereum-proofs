#!/usr/bin/env bash
# Independent check of target VT (VE-4), a PARTIAL result:
#   StagedDuplexTranscript.lean : VT.refines / VT.refines_whir (leanVM d3228718, real run/absorbNonce/powOk)
#   QualifiedSplice.lean        : VT.qualifiedSplice with V#7/V#9/V#44 inlined (Mathlib fc4f59e5 only)
# Run from the repository root. Needs network (git clone of leanVM, Mathlib cache) unless
# VT_LEANVM_DIR points at a prepared leanVM checkout's formal/Statement directory.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
cd "$ROOT"
LEANVM_SHA=d3228718029c792de015f75f469624ba2ac8f080
VT=lean/VT
fail() { echo "REPLAY FAILED: $*" >&2; exit 1; }

# 1. toolchain: Lean 4.36.0
for d in "$ROOT/.imd/fetch/lean/lean-4.36.0-linux/bin" "$HOME/.elan/bin"; do
  [ -d "$d" ] && PATH="$d:$PATH"
done
command -v lake >/dev/null || fail "no lake on PATH (need Lean 4.36.0)"
lean --version | grep -q '4\.36\.0' || fail "Lean is not 4.36.0: $(lean --version)"
lean --version | grep -q '611c117b' || fail "Lean commit is not 611c117b"

# 2. dependency bundles: sha256 of the stored V#7/V#9/V#44 artifacts, and that their sources are
#    inlined byte-for-byte in QualifiedSplice.lean
python3 -I - <<'PY' || fail "dependency hash/source check"
import hashlib, json, sys
want = {
 'V7':  'bde7b6f485dd2aa98d66e3e408f833145ec25c74a1b5bcd20c644e2ea0794a0e',
 'V9':  '9a7deca7d89fec364c3c0c394cfe7217f9c2bb60521ae6760d99d7c4915d5197',
 'V44': '2c99ddcdd542e3179faee12f6853386690aafa38ed94c95895b843fd934889f9'}
splice = open('lean/VT/QualifiedSplice.lean', encoding='utf-8').read()
for n, h in want.items():
    raw = open(f'lean/VT/Deps/{n}.json', 'rb').read()
    got = hashlib.sha256(raw).hexdigest()
    if got != h: sys.exit(f'{n}: sha256 {got} != {h}')
    src = json.loads(raw)['source']
    block = f'namespace B_{h}\n{src}\nend B_{h}\n'
    if block not in splice: sys.exit(f'{n}: source not inlined verbatim')
    print(f'{n}: sha256 {got} ok, source inlined verbatim')
PY

# 3. forbidden constructs in the delivered sources
for f in $VT/StagedDuplexTranscript.lean $VT/QualifiedSplice.lean; do
  if grep -nE '\b(sorry|admit|native_decide|bv_decide)\b|^\s*axiom\b|ofReduceBool' "$f" \
      | grep -vE '^\s*[0-9]+:\s*(--|/-)'; then fail "forbidden construct in $f"; fi
done

# 4. pinned leanVM checkout with Mathlib fc4f59e5 (cache) and the Transcript modules built
if [ -n "${VT_LEANVM_DIR:-}" ]; then STMT="$VT_LEANVM_DIR"; else
  WORK="${VT_REPLAY_WORK:-$(mktemp -d)}"
  if [ ! -d "$WORK/leanVM/.git" ]; then
    git clone -q https://github.com/leanEthereum/leanVM.git "$WORK/leanVM"
  fi
  git -C "$WORK/leanVM" checkout -q "$LEANVM_SHA"
  STMT="$WORK/leanVM/formal/Statement"
fi
cd "$STMT"
grep -q fc4f59e577feb1a4956671bc04ac18aaaf8cd842 lake-manifest.json || fail "Mathlib pin missing"
lake exe cache get >/dev/null 2>&1 || echo "note: cache get failed; building from source"
lake build Statement.Verifier.Transcript Statement.LeanVmVerifier

# 5. build each file with --trust=0 and check output
check() { # file, expected axiom decls...
  local f="$1"; shift
  local cmd="lake env lean --trust=0 $ROOT/$f"
  echo "\$ (cd $STMT && $cmd)"
  local out; out="$(eval "$cmd" 2>&1)" && rc=0 || rc=$?
  echo "$out"; echo "exit: $rc"
  [ "$rc" = 0 ] || fail "$f did not build"
  if echo "$out" | grep -E 'error|sorryAx|declaration uses'; then fail "$f: diagnostics"; fi
  for d in "$@"; do
    line="$(echo "$out" | grep -F "'$d' depends on axioms:" || true)"
    [ -n "$line" ] || fail "$f: no #print axioms line for $d"
    rest="${line#*: [}"; rest="${rest%]}"
    IFS=',' read -ra axs <<<"$rest"
    for a in "${axs[@]}"; do a="$(echo "$a" | xargs)"
      case "$a" in propext|Classical.choice|Quot.sound) ;; *) fail "$d uses axiom $a";; esac
    done
  done
  for d in "$@"; do echo "$out" | grep -F "$d" >/dev/null; done
}
check $VT/StagedDuplexTranscript.lean VT.refines VT.refines_whir VT.regressionVectors
check $VT/QualifiedSplice.lean VT.qualifiedSplice VT.qualifiedSplice_right_reuse VT.fourPendingCounterexample
# theorem types must be shown
lake env lean --trust=0 "$ROOT/$VT/StagedDuplexTranscript.lean" 2>&1 | grep -q '@VT.refines :' || fail "types not shown"
echo "REPLAY OK (partial result: refines + qualifiedSplice proved separately; their link is not proved)"
