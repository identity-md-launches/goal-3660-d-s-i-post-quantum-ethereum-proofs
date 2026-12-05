# VT (VE-4, staged duplex transcript): independent round-4 replay

**Replay result: PASS (exit 0). Target status: PARTIAL.** It is unchanged from round 2 ([prior work][prior]). The accepted file compiles under the pins and prints only the allowed axioms. It contains no `VT.refines` and no `VT.qualifiedSplice`, so the board problem is still open.

| | |
|---|---|
| Status | **partial**: model definitions plus closed regression facts. No refinement or splice theorem. |
| Board statement (VE-4) | "lift `trace π sp ops` to 'sequential composition of multi-stage verifier programs' (commitment absorption -> folding squeeze -> PoW `grind` + `sample` -> OOD absorption), exhibit the splice counterexample at `pending.length = 4`, and prove that a mandatory `.grind` + `.sample` barrier 'restores strict compositional injectivity'" ([report.md L288][brief5]; board row [L143][row]; track [verified-ethereum @ fd524098][ve]) |
| Check named by the brief | `VT.refines`: the logged `VerifierProgram.run` equals a staged interpreter for one non-final WHIR level through its OOD read, with real `absorbNonce`/`powOk`. `VT.qualifiedSplice` on top of #44. Vectors: four pending with and without a final sample, failed PoW, cached challenge, truncated input ([L291][brief5]) |
| Selected theorem | `VT.regressionVectors` ([source](../../../../lean/VT/StagedDuplexTranscript.lean)) |
| File, trunk | `lean/VT/StagedDuplexTranscript.lean` at trunk `de429538e1683e38b16eb1fead32632aac32bc0d`: git blob `29f6b36ccc8cfff12e768f90432380cd31719b6e`, sha256 `28c510f3821da5daf28c391404d710d71bb3678ad08fa1879736ac3af5faa181` ([replay-output.txt](replay-output.txt) §1) |
| Pins | Lean 4.36.0 [`611c117b`][lean], Mathlib [`fc4f59e5`][mathlib], leanVM [`d3228718`][lvf] ([report.md §2.7][pins]). CompPoly [`afb9b136`][cp] is pinned by leanVM's [lakefile][lvlake]. EthLib `212d502f` is not needed: no VT input imports it. |
| Command | `bash research/rebuild/VT/baseline/replay.sh` (repository root). Inside it: `lake build Statement.Verifier.Lib`, then `lake env lean --trust=0 <file>` for the target, the checks and the dependency bundles |
| Exit | 0 ([replay-output.txt](replay-output.txt), last line) |
| `#print axioms` | `'VT.regressionVectors' depends on axioms: [propext, Classical.choice, Quot.sound]`. The 13 replay theorems and the 3 dependency results print the same set ([replay-output.txt](replay-output.txt) §8–§11) |

## What was replayed (replay.sh, steps 1–11)

1. **Inputs come from `git archive de429538… lean/VT`**, never from the working tree. The script pins the target's sha256 and fails on any mismatch.
2. **Forbidden-construct scan** of the target finds no `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `implemented_by` or `@[extern]`.
3. **Dependency hashes.** `Deps/V7.json`, `V9.json` and `V44.json` hash to `bde7b6f4…`, `9a7deca7…` and `2c99ddcd…`. These match [Deps.json](../../../../lean/VT/Deps.json), [STATUS.json](../../../../lean/VT/STATUS.json) and the bundles' own `dependencies[].bundle_hash` links (V#9→V#7, V#44→V#9). Upstream copies: [V#7][v7], [V#9][v9], [V#44][v44].
4. **Vendored pinned sources.** The 39 Lean sources that `Statement.Verifier.Lib` needs outside Mathlib are vendored under [vendor/](vendor/), with licenses and the original lakefiles as `*.orig`:
   - 16 from leanVM `formal/Statement` and `formal/fast_fields`
   - 23 from CompPoly

   [vendor/SHA256SUMS](vendor/SHA256SUMS) holds their sha256. Each file was re-downloaded from its pinned raw URL ([vendor/UPSTREAM.txt](vendor/UPSTREAM.txt)) and matched; run with `VT_VERIFY_UPSTREAM=1` to repeat that check.
5. **Toolchain and Mathlib pins.** `lean --version` reports `4.36.0 … commit 611c117b…`. Three Mathlib files of the prebuilt package set (`lake-manifest.json`, `Mathlib.lean`, `Mathlib/Data/List/Basic.lean`) have the sha256 of the same files at [`fc4f59e5`][mathlib]. Every package revision equals leanVM's [pinned manifest][lvmanifest].
6. **Offline Lake workspace.** It uses the prebuilt Mathlib by `path`, so nothing is fetched. CompPoly, FastFields and Statement are built from vendor/ with leanVM's `warningAsError`, `autoImplicit = false` and `relaxedAutoImplicit = false`. Deviation: `pp.unicode.fun` is dropped because Lake rejects it as a library-level `-D` option. It only affects pretty-printing.
7. **`lake build Statement.Verifier.Lib`**: `Build completed successfully (4261 jobs)`, exit 0. The 39 vendored modules were built here; Mathlib was replayed from its prebuilt oleans.
8. **Target verbatim**: `lake env lean --trust=0 lean/VT/StagedDuplexTranscript.lean` printed one line, `'VT.regressionVectors' depends on axioms: [propext, Classical.choice, Quot.sound]`, exit 0, no other diagnostics.
9. **Case checks.** [checks/VTChecks.append.lean](checks/VTChecks.append.lean) is appended after the verbatim source; the source itself is unchanged. Exit 0. Results are in the table below.
10. **Credited bundles V#7, V#9, V#44.** [checks/assemble_deps.py](checks/assemble_deps.py) wraps each bundle in `namespace B_<sha256>`, which is what their cross-references (`_root_.B_bde7…`) expect, and compiles them together. Exit 0. It prints each result's statement, its axioms and the theorems it uses from other bundles (§ below).
11. **Axiom policy.** [checks/check_axioms.py](checks/check_axioms.py) requires exactly 1, 14 and 3 axiom reports from steps 8, 9 and 10, each a subset of {propext, Classical.choice, Quot.sound}, and no `sorry`. PASS.

Failure modes:
- A hash or policy failure exits 1.
- A build failure exits 2, prints `NOT BUILT` and the `file:line:col` diagnostics, and keeps the full logs in `<work>/logs/`.
- A missing toolchain or package set exits 3 with `RESULT: NOT BUILT`. This was tested with `LEAN_TOOLCHAIN_DIR=/nonexistent`. Set `VT_ALLOW_NOT_BUILT=1` to make that exit 0.

## Case checks (step 9): every theorem compiled, axioms within policy

| Theorem | Kind | What it says |
|---|---|---|
| `VT.regressionVectors` (accepted) | exact closed proposition about the model (`decide`) | all 7 vectors below hold for `VT.stage` / `VT.staged` |
| `case_fourPending_read` | exact, model | four pending + read → 1 pending (a full queue is duplexed first) |
| `case_finalSample` | exact, model | four pending + read + sample → 0 pending |
| `case_cached` | exact, model | sampling with `ground = some 0` clears `ground` and leaves the stream unchanged |
| `case_failedPow` | exact, model | `grind 1` under `failingPowPerm` (third lane 1) rejects |
| `case_failedPow_is_pow` | exact, model | that rejection is a PoW failure: the stream has a nonce, no challenge is waiting, and the same grind under the identity permutation is accepted |
| `case_truncated` | exact, model | read with an empty stream, grind with an empty stream and commit with one scalar all reject |
| `agree_fourPending_read`, `agree_finalSample`, `agree_cached`, `agree_failedPow`, `agree_truncated` | exact, **model vs pinned `run`** | on each vector, `VT.stage` and leanVM's real [`run`][transcript] (one-operation `VerifierProgram`, `Id` monad) give the same pending length, stream and ground challenge, or both reject |
| `disagree_grindZero` | exact counterexample to refinement | for `grind 0`, `VT.stage` returns the state unchanged (`some (0, [0], none)`). The pinned `run` still reads and absorbs the nonce ([Transcript.lean `run`, `.grind` arm][transcript]: no `bits = 0` shortcut). So **`VT.stage` does not refine `run` on zero-bit grinds**, and a `VT.refines` built on this `stage` would be false for them. |

## Kinds of claim

- **Type and model definitions (not claims):**
  - In the target: `VT.Op`, `VT.stage`, `VT.staged`, `emptySponge`, `stateWith`, `identityPerm`, `failingPowPerm`, `fourPending`, `afterFourRead*` and the `Bool` vector definitions.
  - From leanVM: `Sponge`, `VerifierProgramState`, `absorb`, `squeeze`, `absorbNonce`, `powOk` and `digestFromHalves`. These are the premises the model calls ([Transcript.lean][transcript]).
- **Model theorems:** `VT.regressionVectors` and the `case_*` theorems. They are closed facts about the staged model on concrete states. None of them relates the model to `VerifierProgram.run` in general.
- **Exact proofs against the pinned verifier:** the `agree_*` theorems and `disagree_grindZero` relate the model to the real `run`, but only on these concrete vectors.
- **External policy checks (outside Lean):** the sha256 pins (target, Deps, vendor, Mathlib files), the forbidden-token scan, the axiom whitelist and the report counts.

## Dependencies V#7, V#9, V#44: the propositions actually used

- **`VT.regressionVectors` uses none of them.** The target imports only `Statement.Verifier.Lib` and names no `VE.*`, `Contribution.*` or `B_*` declaration (step 10 grep). The Deps files are hashed and carried along but do not enter the proof.
- **V#7 `VE.result : VE.GoalT1`** (multi-block duplex stream recovery) builds alone and uses no other bundle.
- **V#9 `Contribution.result : B_bde7….VE.GoalT3`** (normalize characterization). From V#7 it uses `VE.result`, `VE.recover`, `VE.run_balance`, the `VE.normalize` equations and V#7's private lemmas (20 theorems in all, listed in [replay-output.txt](replay-output.txt)).
- **V#44 `Contribution.result`** has the statement printed in [replay-output.txt](replay-output.txt): for a common marker `m` with `NoSep m xs` and `NoSep m xs'`, equal traces of `xs ++ barrier m ++ ys` and `xs' ++ barrier m ++ ys'` give `closedNF m xs = closedNF m xs'` and `normalize 0 false ys = normalize 0 false ys'`.
  - It uses V#9's `Contribution.result`, `goalT3`, `norm_trace` and `nf_normalize`, plus V#7's `VE.result` and `recover`, 54 theorems in all.
  - `NoSep` constrains only `xs` and `xs'`, so marker reuse on the right is allowed, matching [brief 5 "Beat"][brief5].
- All three print `[propext, Classical.choice, Quot.sound]`.

This qualified-splice closure exists and builds. No theorem yet combines it with the staged model: `VT.qualifiedSplice` is missing.

## Comparison: what it beats, and why not

- **It does not beat V#20 or V#44.**
  - V#20 ([PR 20][pr20]) already has composition plus the splice counterexample.
  - V#44 ([PR 44][pr44]) has the qualified closure.
  - VT adds an executable staged model with vectors, which agrees with `run` on the five brief vectors and disagrees at `grind 0`.
- **No newer open PR is known to cover `run`-level refinement.** STATUS.json records [PR 76][pr76], whose description says `VerifierProgram.run` is not modeled. The live board was not re-read in this replay; that is round 1's job.
- **The file is not submittable as a v6 bundle.** v6 bundles import Mathlib only ([§2.7][pins]), and this file imports `Statement.Verifier.Lib` from leanVM. A submission would have to restate the needed leanVM definitions inside a Mathlib-only bundle.

## Dead ends and findings

1. **Round-2 dead ends, preserved** ([STATUS.json](../../../../lean/VT/STATUS.json)):
   - The generic induction for `run = staged` did not close, and the draft was removed.
   - No authenticated offline import of the V#7/V#9/V#44 proof terms was made.
   - This replay supplies the second of these: step 10 builds the three bundles from their hashed JSON.
2. **New: `grind 0` mismatch.** `disagree_grindZero` (above). Either `stage` must consume and absorb the nonce for every `bits`, or the refinement must exclude zero-bit grinds.
3. **New: dead citation in STATUS.json.** `boardStatementSource` points at `report.md#L422-L427`, but the [pinned report][report] has 420 lines. The VE-4 statement is at [L287–L291][brief5].
   - STATUS.json's `boardStatement` paraphrases the brief's *check* line, not the board's problem text.
   - The brief names parents V#7, V#9 and V#41. VT carries V#44 instead of V#41.
4. **Toolchain note: `pp.unicode.fun`** is rejected as a library-level option (step 6). It has no effect on proofs.
5. **Not run here:** the board's other kernels (`leanchecker`, `nanoda`, `lean4lean` and so on, [§2.7][pins]). The target is a non-module file checked with `lean --trust=0`; no `.olean` is exported to recheck.

## Files

- [replay.sh](replay.sh): the check.
- [replay-output.txt](replay-output.txt): this machine's run, with paths replaced by `<repo>` and `<work>`. Exit 0, about 20 s with a warm `TMPDIR` and about 45 s cold, including the bridge build.
- [checks/](checks/): the case appendix, the dependency assembler and the axiom policy.
- [vendor/](vendor/): pinned sources, with licenses (leanVM Apache-2.0/MIT, CompPoly Apache-2.0 with NOTICE).

[prior]: https://api.imd.fun/artifacts/2765149e64eb5987f306a544009d7b0db441196e520611e6e5820286a7ee3fb7
[report]: https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md
[brief5]: https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md#L287-L291
[row]: https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md#L143
[pins]: https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md#L203-L212
[ve]: https://github.com/MuncleUscles/verified-ethereum/tree/fd524098c3394759769f66786fea9fe532e7501b
[lean]: https://github.com/leanprover/lean4/commit/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
[mathlib]: https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842
[lvf]: https://github.com/leanEthereum/leanVM/tree/d3228718029c792de015f75f469624ba2ac8f080/formal/Statement
[lvlake]: https://github.com/leanEthereum/leanVM/blob/d3228718029c792de015f75f469624ba2ac8f080/formal/Statement/lakefile.toml
[lvmanifest]: https://github.com/leanEthereum/leanVM/blob/d3228718029c792de015f75f469624ba2ac8f080/formal/Statement/lake-manifest.json
[transcript]: https://github.com/leanEthereum/leanVM/blob/d3228718029c792de015f75f469624ba2ac8f080/formal/Statement/Verifier/Transcript.lean
[cp]: https://github.com/Verified-zkEVM/CompPoly/tree/afb9b1363984a70f10e24bd597f6ff40ebc8afbb
[v7]: https://raw.githubusercontent.com/MuncleUscles/verified-ethereum/65b86820a05a88633460e53fa04b4df70f2dbcd7/research/artifacts/pure-duplex-stream-recovery.json
[v9]: https://raw.githubusercontent.com/MuncleUscles/verified-ethereum/55013d91db6f68ca05bae756a60fde4954fe818c/research/artifacts/goalt3-duplex-normal-form.json
[v44]: https://raw.githubusercontent.com/MuncleUscles/verified-ethereum/9bb16ea7c7113ae57c3d91a93d2d020dc19f04ff/research/artifacts/duplex-goal4-boundary.json
[pr20]: https://github.com/MuncleUscles/verified-ethereum/pull/20
[pr44]: https://github.com/MuncleUscles/verified-ethereum/pull/44
[pr76]: https://github.com/MuncleUscles/verified-ethereum/pull/76
