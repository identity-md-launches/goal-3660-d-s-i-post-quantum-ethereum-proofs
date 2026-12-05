# AF baseline replay (wave 4, target `base-af`)

This is an independent round-4 rebuild of the accepted AF source
`lean/AF/PqAccountEipsSpec.lean` and its selected theorem
`EipAccountSpecs.frameIntrospection_well_formed`. It follows Part 4, brief 1 and the pins in
§2.7 of the [D.S.I goal 3cdb32c2 report](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md).
Prior work: [imd artifact 68140c9c…](https://api.imd.fun/artifacts/68140c9c3113a9fc0be60552997a97a1f3540479d6398f533d9d40fdccd753b5).

| Field | Value |
|---|---|
| Replay status | **built**: the file, all accepted lemmas and all frame vectors compile with `--trust=0`, and the axioms are within {propext, Classical.choice, Quot.sound} |
| Target status | **partial**. The replay does not change this. The theorem is exact about the file's own model, but that model is not EthLib's interpreter (see "What the relations actually do") |
| File | `lean/AF/PqAccountEipsSpec.lean`, sha256 `c135c4a40454c172c93ad126ebb60551148b70cc96b7c3db0ca04a5d4a576993`, 36891 bytes |
| Trunk | `de429538e1683e38b16eb1fead32632aac32bc0d` of this goal's repository ([origin](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs)), read with `git archive` |
| Lean | 4.36.0, commit [`611c117b`](https://github.com/leanprover/lean4/commit/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) (`lean --version` is checked by `replay.sh`) |
| EthLib | [`ethereum/EthLib@212d502f`](https://github.com/ethereum/EthLib/tree/212d502f4cdecf59985e427a7c31e5a623be5416), vendored (see below) |
| Mathlib | [`fc4f59e5`](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). It is pinned in `lean/AF/lake-manifest.json` and in EthLib's own manifest, and `replay.sh` checks both. It is **not imported**: the source imports only `EthLib.Execution.Evm`, whose closure is core Lean plus Std |

## Exact board statement

Node `EIPAA.FrameIntrospectionSpec` in
[`blueprints/pq-account-eips.blueprint.json` @ 9c20dbed](https://github.com/MuncleUscles/pq-evm-blueprints/blob/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141/blueprints/pq-account-eips.blueprint.json),
with `leanTarget = {modulePath: "lean/PqAccountEipsSpec.lean", topTheorem: "EipAccountSpecs.frameIntrospection_well_formed"}`, `status: "ready"`, `claim: null`, `settlement: null`:

> Formalizes EIP-8141 VERIFY/SENDER/DEFAULT frames alongside EIP-8504/8288 mode-4 frames (96*k-byte (0^31 || 0x10, data_hash, pk) triples), FRAMEPARAM, FRAMEDATACOPY, and APPROVE semantics over EthLib.Execution.Evm.

I re-read the node on the board's `main` (commit `620c1f65`, 2026-12-05T22:12Z) at 2026-12-05T22:47Z.
It still reads `ready`, claim `null` and settlement `null`, with the same statement
([main](https://github.com/MuncleUscles/pq-evm-blueprints/blob/main/blueprints/pq-account-eips.blueprint.json)).
The board gives prose only. There is no Lean statement, so the theorem is this repository's formalization of that prose.

## Theorem and premises

The theorem is `frameIntrospection_well_formed (c : Ctx) (hv : txValid c.tx) : (1) ∧ (2) ∧ (3) ∧ (4) ∧ (5)`.
It is defined at `lean/AF/PqAccountEipsSpec.lean:296` and paraphrased in `lean/AF/STATUS.json`.

- The only premise is `txValid c.tx` (line 121): every frame satisfies `frameOk`, and proof frames come first.
- The conclusions:
  1. FRAMEDATACOPY's effect and the memory read-back of `bufferBytes`.
  2. A proof frame's data is unreadable.
  3. FRAMEPARAM's ranges and halts.
  4. Mode-4 triple decoding and the `compute_sig_hash` substitution.
  5. APPROVE's guards and effects.

  All of them are stated over the file's own `Ctx`/`step`, not over EthLib's `Evm`.

## Command, build output, exit

The command is `bash research/rebuild/AF/baseline/replay.sh`. The full output of a clean run is in
[`BUILD.log`](BUILD.log), and the compiler's complete output for the source file is in
[`spec-full-output.log`](spec-full-output.log). The script runs these steps:

1. `git archive de429538 lean/AF`. If this clone lacks the commit, it uses the byte-identical copy in `source/`. Either way, the sha256 of all four files is checked against `source/SHA256SUMS`.
2. Checks the pins: `lean-toolchain` = v4.36.0, and the manifest has EthLib `212d502f` and mathlib `fc4f59e5`.
3. Checks every vendored EthLib file two ways: by sha256 (`vendor/EthLib.SHA256SUMS`), and by `git hash-object` against the blob ids that `git ls-tree -r 212d502f` lists for upstream (`vendor/EthLib.git-ls-tree.txt`).
4. Scans the proof input for forbidden tokens (`sorry`, `native_decide`, `bv_decide`, `admit`, `axiom`, `implemented_by`, `@[extern]`). It finds none.
5. Looks for Lean 4.36.0 @611c117b: first `LEAN_BIN_DIR`, then `.imd/fetch/lean/lean-4.36.0-linux/bin`, then elan, then `PATH`. If none is found, it prints `STATUS: NOT BUILT` and exits 0. Set `AF_REPLAY_REQUIRE_BUILD=1` to make that a failure.
6. Builds in a scratch directory (`$AF_REPLAY_WORK`, default `$TMPDIR/af-baseline-replay`):
   - `lake build EthLib.Execution.Evm`: 321 jobs, exit 0, about 21 s on 32 cores.
   - `lake env lean --trust=0 spec/PqAccountEipsSpec.lean`: exit 0, 0 errors, 40 warnings (deprecated `if_pos`/`if_neg`/`if_true`/`if_false`, and unused simp args).
   - `lake build PqAccountEipsSpec`, then `lake env lean --trust=0 checks/AFReplayChecks.lean`: exit 0.
7. Parses every `#print axioms` line. It fails on any axiom outside {propext, Classical.choice, Quot.sound}, on any `error:`, on `declaration uses 'sorry'`, or if any of the six selected declarations is missing.

It exits 0 only if every check passes; any failure prints the `FAIL:` line and the compiler diagnostics.

**Exit: 0** (`RESULT: PASS`).

The checks really do run. In a first run, `checks/AFReplayChecks.lean` had an ambiguous `Op`
(EthLib's `Op` against `EipAccountSpecs.Op`). The script exited 1 and reported the three
`error: Ambiguous term` lines, plus `sorryAx` as a FORBIDDEN axiom. The fix was to qualify `EipAccountSpecs.Op` in the check file.

## `#print axioms`

Output of the accepted file's own six `#print axioms` lines, and of `checks/AFReplayChecks.lean`:

| Declaration | Kind | Axioms |
|---|---|---|
| `EipAccountSpecs.frameIntrospection_well_formed` | selected theorem (model theorem) | propext, Classical.choice, Quot.sound |
| `EipAccountSpecs.runFrame_rollback` | model theorem | propext, Quot.sound |
| `EipAccountSpecs.xapprove_payment` | model theorem | propext, Quot.sound |
| `EipAccountSpecs.mode_translation` | exact proof (wire-number translation, all `n`) | propext |
| `EipAccountSpecs.evmStep_spec` | model theorem (`evmStep` ↔ `xstep`) | propext, Classical.choice, Quot.sound |
| `EipAccountSpecs.evm_frameDataCopy` | model theorem over EthLib memory | propext, Classical.choice, Quot.sound |
| `EipAccountSpecs.modeOfWire_code` | exact proof | none |
| `EipAccountSpecs.xstep_next_appr` | model lemma | propext, Quot.sound |
| `pad_size`, `bufferBytes_size`, `memoryWrite_size`, `expandFor_size` | exact lemmas about EthLib's `bufferBytes`/`memoryWrite`/`memoryExtend` | propext, Quot.sound |
| `memoryWrite_readback` | exact lemma about EthLib `memoryWrite`/`memoryReadBytes` | propext, Classical.choice, Quot.sound |
| `decodeTriples_length` | exact lemma | propext |
| `AFReplay.view_ignores_stack_gas` (new, replay) | model fact | propext, Classical.choice, Quot.sound |
| `AFReplay.xstep_view_ignores_stack_gas` (new) | model fact | propext, Classical.choice, Quot.sound |
| `AFReplay.evmStep_preserves_stack_gas_state` (new) | model fact | propext, Classical.choice, Quot.sound |
| `AFReplay.runFrame_restores_only_frame_start` (new) | model fact | propext, Quot.sound |

The frame vectors are the source's `example`s at lines 462–494 and 775–817, all closed by `rfl`/`decide`. They cover:

- the zero-`data_hash` substitution;
- malformed rows;
- DEFAULT-frame and wrong-ADDRESS APPROVE spoofs;
- out-of-bounds FRAMEDATACOPY and copies of proof data;
- payment with a nonce bump, and a wrong-nonce revert;
- rollback, the atomic-batch rejection, and wire-mode translation.

They are elaborated and kernel-checked as part of the `--trust=0` run of the file, which exits 0. An `example` has no name, so it has no `#print axioms` line.

## Kinds of declaration

- **Type definitions**: `FrameMode`, `RawDependencyTriple`, `Frame`, `FrameTx`, `Ctx`, `Outcome`, `Op`, `Accounts`, `FeeTx`, `Approval`, `XCtx`, `XOutcome`, `FrameEvm`, `EvmOutcome`.
- **Model definitions**: `step`, `xstep`, `runFrame`, `evmStep`, `payOk`, `collect`, `frameParam`, `frameData`, `txValid`, `atomicOk`, `txValidX`.
- **Model theorems**: the selected theorem, `runFrame_rollback`, `xapprove_payment`, `evmStep_spec`, `evm_frameDataCopy`, and the four `AFReplay.*` facts.
- **Exact proofs about EthLib functions or pure codecs**: `memoryWrite_readback`, `bufferBytes_size`, `memoryWrite_size`, `expandFor_size`, `pad_size`, `decodeTriples_length`, `mode_translation`, `modeOfWire_code`.
- **External policy checks**, done by `replay.sh` and not by Lean: the source hashes, the toolchain and manifest pins, the git-blob identity of EthLib, the forbidden-token scan, and the axiom allow-list.

## What the relations actually do: stack, gas, outer atomic batch

The brief asks which relation reads the EthLib stack, charges gas and restores the outer atomic batch. **None of them does.** `checks/AFReplayChecks.lean` proves this:

- **Stack.** Operands are explicit fields of `EipAccountSpecs.Op` (`frameParam p i`, `frameDataCopy mo dof len i`, `approve off len scope`). `AFReplay.view_ignores_stack_gas` and `xstep_view_ignores_stack_gas` prove by `rfl` that replacing `Evm.stack` and `Evm.gas` leaves `FrameEvm.view`, and so `xstep`, unchanged. Pushed words come back in the outcome's `push` list, not on `Evm.stack`.
- **Gas.** `AFReplay.evmStep_preserves_stack_gas_state` shows that every `.next`/`.exit` of `evmStep` leaves `stack`, `gas`, `state`, `substate`, `returnData` and `error` of the [EthLib `Evm` frame](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Evm/Machine/Frame.lean#L314) unchanged. Only `memory`/`pc` change, or `output`/`running`. So no gas is charged.
- **Gas cost.** `maxCost` (line 524) is a balance debit at payer approval, `(Σ execLimit + stateLimit) * maxFeePerGas`, made through `collect`. It is not EVM gas metering.
- **Rollback.** `runFrame s x ops` (line 578) restores only `appr` (approval, payer, accounts) to the single frame start `s`, and only on halt/revert. Memory and other frames are not restored. `AFReplay.runFrame_restores_only_frame_start` restates `runFrame_rollback` to show its scope.
- **Atomic batch.** There is no relation over a batch of several SENDER frames. `atomicOk` (line 692) is a static shape predicate only.

This matches the open gaps in `lean/AF/STATUS.json`. The three opcodes are not wired into EthLib's interpreter, opcode tables or gas schedule.

## Comparison (the result it beats, or why not)

There is no credited result for this node: the blueprint has `claim: null` at 9c20dbed and on main as read above.

The narrower prior results are:

- E#28 ([pq-evm-blueprints#28](https://github.com/MuncleUscles/pq-evm-blueprints/pull/28)): the frame-mode codec only.
- [pq-evm-blueprints#52](https://github.com/MuncleUscles/pq-evm-blueprints/pull/52): a FRAMEDATALOAD observation bound.

The baseline [`PqAccountEipsSpec.lean` @ 9c20dbed](https://github.com/MuncleUscles/pq-evm-blueprints/blob/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141/baselines/eip-account-and-peerdas-specs/lean/PqAccountEipsSpec.lean) has the types but no well-formedness theorem.

The replay confirms that the accepted file builds and is axiom-clean. It does not make the target **proved**. The statement says "over EthLib.Execution.Evm", and the model only embeds an `Evm` record next to its own step relation (see above). So the status stays **partial**, as in `lean/AF/STATUS.json`. I wrote no submission file.

The EIP sources are [EIP-8141 @ 7188434f](https://github.com/ethereum/EIPs/blob/7188434ff8a816c192663fb8b150ae344ad52fa3/EIPS/eip-8141.md) and [EIP-8504, ethereum/EIPs#12672](https://github.com/ethereum/EIPs/pull/12672). In the pinned 8141, the proof frame is mode 3; the node uses mode 4. `mode_translation` proves the 3↔4 renumbering for every wire value.

## Dead ends in this replay

- The goal's `.imd/fetch/lean-packages` has Mathlib and its closure but **no EthLib, VCVio, QuantumFoundations, PolyFun or cslib**. EthLib@212d502f was fetched once from GitHub. Its import closure for `EthLib.Execution.Evm` is 160 modules, all core Lean plus Std (`Std.Data.ExtTreeMap`, `Std.Data.ExtTreeSet`, `Std.Data.TreeMap.Basic`). So only those modules are vendored under `vendor/EthLib` (2.5 MB, with LICENSE and the upstream lakefile and manifest). The replay is fully offline and does not need Mathlib.
- A Lake library with `roots := #[EthLib.Execution.Evm]` alone does not build imported modules outside the root. The first build failed with "object file … EthLib/Base/U256.olean does not exist". Adding `globs := #[.submodules EthLib]` fixed it.
- `open EthLib.Execution.Evm` together with `EipAccountSpecs` makes `Op` ambiguous. The check file qualifies it.
- The 40 warnings in the source (deprecations and unused simp args) are kept as they are. The brief forbids changing the source.

## Files

- `replay.sh`: the check.
- `workspace/lakefile.lean`, `workspace/lean-toolchain`: the offline Lake workspace.
- `checks/AFReplayChecks.lean`: the replay facts and the `#print axioms` lines.
- `source/`: the byte-identical fallback copy of `lean/AF/{PqAccountEipsSpec.lean, lake-manifest.json, lakefile.toml, lean-toolchain}` at de429538, plus `SHA256SUMS`.
- `vendor/EthLib/`, `vendor/EthLib.SHA256SUMS`, `vendor/EthLib.git-ls-tree.txt`: the pinned EthLib closure.
- `BUILD.log`, `spec-full-output.log`: the recorded outputs.
