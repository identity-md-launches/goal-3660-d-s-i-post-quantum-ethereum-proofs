#!/usr/bin/env bash
# Independent round-4 replay of the accepted VA source (lean/VA at de429538).
# Run from the repository root:  bash research/rebuild/VA/baseline/replay.sh
#
# Required steps (any failure => exit 1, a missing toolchain => "not built", exit 2):
#   1  toolchain and Mathlib pins (Lean 4.36.0 611c117b, Mathlib fc4f59e5 file hashes)
#   2  proof inputs from `git archive de429538 lean/VA`, sha256 checked
#   3  standalone build      lake env lean --trust=0 SphincsVerifierConformance.lean
#   4  bundle reconstruction + build of the namespaced v2 bundle (sha256 4a5023e3...)
#   5  axiom audit of every declaration, #print axioms of every theorem
#   6  inspection of the three conjuncts and of the bounded outputs
#   7  vendored EthLib@212d502f closure compiled with lake env lean --trust=0
#   8  checks/Replay.lean against EthLib: seven cases, expected output compared
# Optional upstream step (recorded, never fatal; skip with VA_SKIP_RUST=1):
#   9  leanVM d3228718: cargo test --locked --offline -p lean_sphincs --test lean_sphincs verify_matches_ethlib
#
# Environment overrides: VA_LEAN_BIN (dir with lean and lake), VA_LEAN_PACKAGES (dir with the prebuilt
# mathlib, batteries, ... packages), VA_WORK (work dir), VA_WRITE_LOG=1 (copy the log to logs/replay.log).
set -u -o pipefail

PIN=de429538e1683e38b16eb1fead32632aac32bc0d
BUNDLE_SHA=4a5023e314594cc2b3b98ebf04e55f08c14993ee95b1eba6043584732a7edd8b
LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
LEANVM_SHA=d3228718029c792de015f75f469624ba2ac8f080
LEANVM_TGZ_SHA=e861a92e07afb309aeb155119add09226cdcdb62d3f3a84b16df213894cbd57e
ALLOWED="[propext, Classical.choice, Quot.sound]"

ROOT=$(git rev-parse --show-toplevel 2>/dev/null) || { echo "replay.sh: run inside the goal repository" >&2; exit 1; }
HERE=$ROOT/research/rebuild/VA/baseline
WORK=${VA_WORK:-$(mktemp -d "${TMPDIR:-/tmp}/va-replay.XXXXXX")}
mkdir -p "$WORK"
LOG=$WORK/replay.log
: > "$LOG"
FAIL=0
declare -a SUMMARY=()

say() { printf '%s\n' "$*" | tee -a "$LOG"; }
record() { SUMMARY+=("$1"); }
# run <label> <required:1|0> <cwd> <cmd...>: logs cwd, command, full output and exit code.
run() {
  local label=$1 req=$2 cwd=$3; shift 3
  say ""; say "=== $label"; say "cwd: $cwd"; say "\$ $*"
  local out rc
  out=$(cd "$cwd" && "$@" 2>&1); rc=$?
  printf '%s\n' "$out" | tee -a "$LOG"
  say "exit $rc"
  LAST_OUT=$out
  if [ $rc -ne 0 ]; then
    if [ "$req" = 1 ]; then FAIL=1; record "FAIL  $label (exit $rc)"; else record "WARN  $label (exit $rc, recorded, optional)"; fi
  else record "ok    $label"; fi
  return $rc
}
finish() {
  say ""; say "=== summary (work dir $WORK)"
  for s in "${SUMMARY[@]}"; do say "$s"; done
  if [ "${VA_WRITE_LOG:-0}" = 1 ]; then mkdir -p "$HERE/logs"; sed "s#$WORK#\$WORK#g; s#$ROOT#\$ROOT#g" "$LOG" > "$HERE/logs/replay.log"; fi
  exit "$1"
}

say "VA baseline replay, pinned proof commit $PIN, started $(date -u +%Y-%m-%dT%H:%M:%SZ)"

# ---- 1. toolchain and dependency pins
LEAN_BIN=${VA_LEAN_BIN:-}
if [ -z "$LEAN_BIN" ]; then
  for c in "$ROOT/.imd/fetch/lean/lean-4.36.0-linux/bin" "$(dirname "$(command -v lean 2>/dev/null || echo /nonexistent/x)")"; do
    [ -x "$c/lean" ] && [ -x "$c/lake" ] && { LEAN_BIN=$c; break; }
  done
fi
PKGS=${VA_LEAN_PACKAGES:-$ROOT/.imd/fetch/lean-packages}
if [ -z "$LEAN_BIN" ] || ! "$LEAN_BIN/lean" --version 2>/dev/null | grep -q "$LEAN_COMMIT"; then
  say "NOT BUILT: Lean 4.36.0 ($LEAN_COMMIT) not found (set VA_LEAN_BIN)."; record "NOT BUILT toolchain missing"; finish 2
fi
if [ ! -f "$PKGS/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  say "NOT BUILT: prebuilt Mathlib not found under $PKGS (set VA_LEAN_PACKAGES)."; record "NOT BUILT Mathlib missing"; finish 2
fi
export PATH="$LEAN_BIN:$PATH"
run "1a toolchain version" 1 "$ROOT" lean --version
run "1b lake version" 1 "$ROOT" lake --version
run "1c Mathlib fc4f59e5 file hashes" 1 "$PKGS" sha256sum -c "$HERE/deps.sha256"
LP=""
for p in "$PKGS"/*/; do [ -d "$p.lake/build/lib/lean" ] && LP="$LP:${p}.lake/build/lib/lean"; done
export LEAN_PATH=${LP#:}

# ---- 2. proof inputs, exactly as at the pinned commit
SRC=$WORK/src; rm -rf "$SRC"; mkdir -p "$SRC"
if ! run "2a git archive $PIN lean/VA" 1 "$ROOT" bash -c "git archive $PIN lean/VA | tar -x -C '$SRC' && find '$SRC/lean/VA' -type f | sort | sed 's#$SRC/##'"; then
  say "proof inputs unavailable: commit $PIN missing from this clone (git fetch it)"; finish 1
fi
run "2b input sha256" 1 "$SRC" sha256sum -c "$HERE/inputs.sha256" || finish 1
VA=$SRC/lean/VA

# lake project: no requires; Mathlib comes from LEAN_PATH, our oleans from .lake/build/lib/lean
PROJ=$WORK/proj; mkdir -p "$PROJ"
printf 'name = "VABaselineReplay"\n' > "$PROJ/lakefile.toml"
cp "$VA/lean-toolchain" "$PROJ/lean-toolchain"
OUT=$PROJ/.lake/build/lib/lean; mkdir -p "$OUT"
cp "$VA/SphincsVerifierConformance.lean" "$VA/checks/Replay.lean" "$PROJ/"
cp "$HERE/checks/AxiomsAll.lean" "$HERE/checks/Inspect.lean" "$PROJ/"

axioms_ok() { # <theorem name> : the build output prints exactly the allowed axiom list for it
  local flat; flat=$(printf '%s' "$LAST_OUT" | tr -s '\n ' '  ')
  if printf '%s' "$flat" | grep -qF "'$1' depends on axioms: $ALLOWED"; then record "ok    axioms of $1 = $ALLOWED"
  else FAIL=1; record "FAIL  axioms of $1 not exactly $ALLOWED"; fi
}
nowarn() { # build output must not mention sorry or errors
  if printf '%s' "$LAST_OUT" | grep -qiE "declaration uses .sorry.|error[:(]"; then FAIL=1; record "FAIL  $1: sorry or error in output"; fi
}

# ---- 3. standalone build
run "3 standalone build" 1 "$PROJ" lake env lean --trust=0 SphincsVerifierConformance.lean
nowarn "standalone build"; axioms_ok VA.result

# ---- 4. bundle: inherited checker, independent reconstruction, build
run "4a inherited prepare_bundle.py" 1 "$ROOT" python3 -I "$VA/checks/prepare_bundle.py" "$WORK/PackagedInherited.lean"
run "4b independent reconstruction" 1 "$ROOT" python3 -I "$HERE/checks/reconstruct_bundle.py" "$VA" "$BUNDLE_SHA" "$PROJ/Packaged.lean"
run "4c both reconstructions identical" 1 "$ROOT" cmp "$WORK/PackagedInherited.lean" "$PROJ/Packaged.lean"
run "4d bundle build" 1 "$PROJ" lake env lean --trust=0 Packaged.lean
nowarn "bundle build"; axioms_ok "B_$BUNDLE_SHA.VA.result"

# ---- 5. module olean, then the per-declaration axiom audit
run "5a module olean" 1 "$PROJ" lake env lean --trust=0 -o "$OUT/SphincsVerifierConformance.olean" -i "$OUT/SphincsVerifierConformance.ilean" SphincsVerifierConformance.lean
run "5b axiom audit, every declaration" 1 "$PROJ" lake env lean --trust=0 AxiomsAll.lean
nowarn "axiom audit"
if printf '%s' "$LAST_OUT" | grep -q "axiom audit passed"; then :; else FAIL=1; record "FAIL  axiom audit did not report a pass"; fi

# ---- 6. conjuncts and bounded outputs
run "6 inspect the three conjuncts" 1 "$PROJ" lake env lean --trust=0 Inspect.lean
nowarn "inspection"
for want in "(268, 271)" "(342, 352)" "(416, 433)" "(491, 515)"; do
  printf '%s' "$LAST_OUT" | grep -qF "$want" || { FAIL=1; record "FAIL  exitCost value $want missing"; }
done

# ---- 7. vendored EthLib closure
ETH=$WORK/ethlib; rm -rf "$ETH"; cp -r "$HERE/vendor/ethlib-212d502f" "$ETH"
run "7a EthLib 212d502f vendored file hashes" 1 "$ETH" sha256sum -c SHA256SUMS
ETH_MODULES="EthLib.Cryptography.Merkle.Tree EthLib.Base.Bytes EthLib.Cryptography.Hash.Keccak EthLib.Cryptography.Sphincs.Constants EthLib.Base.ByteOrder EthLib.Cryptography.HashSig EthLib.Cryptography.Sphincs.Types EthLib.Cryptography.Sphincs.Address EthLib.Cryptography.Sphincs.TweakableHash EthLib.Cryptography.Sphincs.Encoding EthLib.Cryptography.Wots EthLib.Cryptography.Sphincs.Ots EthLib.Cryptography.Sphincs.Tree EthLib.Cryptography.Sphincs.Fors EthLib.Cryptography.Sphincs.Digest EthLib.Cryptography.Sphincs.Verify EthLib.Cryptography.Sphincs.Errors EthLib.Cryptography.Sphincs.Serialization"
ETH_OK=1
for m in $ETH_MODULES; do
  rel=$(printf '%s' "$m" | tr . /); mkdir -p "$OUT/$(dirname "$rel")"
  run "7b compile $m" 1 "$PROJ" lake env lean --trust=0 -R "$ETH" -o "$OUT/$rel.olean" -i "$OUT/$rel.ilean" "$ETH/$rel.lean" || { ETH_OK=0; break; }
done

# ---- 8. differential replay against EthLib
if [ $ETH_OK = 1 ]; then
  run "8a checks/Replay.lean against EthLib 212d502f" 1 "$PROJ" lake env lean --trust=0 --run Replay.lean "$ETH"
  printf '%s\n' "$LAST_OUT" | grep -v '^replaying ' > "$WORK/replay-actual.txt"
  run "8b replay output equals expected seven cases" 1 "$WORK" diff -u "$HERE/expected-replay.txt" "$WORK/replay-actual.txt"
else
  FAIL=1; record "FAIL  8 replay not run: EthLib closure did not compile"
fi

# ---- 9. optional upstream Rust check (leanVM d3228718)
if [ "${VA_SKIP_RUST:-0}" = 1 ]; then record "skip  9 Rust verify_matches_ethlib (VA_SKIP_RUST=1)";
elif ! command -v cargo >/dev/null; then record "WARN  9 Rust verify_matches_ethlib not run: cargo missing";
else
  LVM=$WORK/leanvm; mkdir -p "$LVM"
  if run "9a fetch leanVM $LEANVM_SHA" 0 "$LVM" bash -c "curl -fsSL -o leanvm.tar.gz https://codeload.github.com/leanEthereum/leanVM/tar.gz/$LEANVM_SHA && echo '$LEANVM_TGZ_SHA  leanvm.tar.gz' | sha256sum -c && tar -xzf leanvm.tar.gz"; then
    LSRC=$LVM/leanVM-$LEANVM_SHA
    run "9b leanVM vendored EthLib vectors: commit and the two replay fixtures" 0 "$LSRC" bash -c "cat crates/lean_sphincs/tests/lean_sphincs/ethlib/COMMIT; for c in verify_valid_zero_seed verify_wrong_root; do cmp crates/lean_sphincs/tests/lean_sphincs/ethlib/verify/\$c/data.yaml '$ETH/tests/cryptography/sphincs/verify/'\$c/data.yaml && echo \"\$c identical to EthLib 212d502f\"; done"
    export CARGO_HOME=$WORK/cargo-home CARGO_TARGET_DIR=$WORK/cargo-target
    run "9c cargo fetch --locked" 0 "$LSRC" timeout 900 cargo fetch --locked --quiet &&
    run "9d Rust verify_matches_ethlib" 0 "$LSRC" timeout 1800 cargo test --locked --offline -p lean_sphincs --test lean_sphincs verify_matches_ethlib
  fi
fi

say ""
if [ $FAIL = 0 ]; then say "RESULT: VA.result rebuilt (standalone and bundle), axioms $ALLOWED, replay matches"; finish 0
else say "RESULT: FAILED (see FAIL lines above)"; finish 1; fi
