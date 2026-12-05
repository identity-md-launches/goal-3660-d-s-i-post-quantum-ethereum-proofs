# VA baseline rebuild, round 4 (second holder)

**Status: partial.** The accepted VA source replays cleanly on this machine. The standalone file, the reconstructed v2 bundle, an axiom audit of all 350 declarations, the inspection of the three conjuncts, the seven-case differential replay against EthLib, and leanVM's Rust `verify_matches_ethlib` test all pass. The board target is still not fully proved, for the reasons the work target already records: there is no all-input refinement to EthLib, and the canonical statement was measured over the 32,768-byte cap. This rebuild adds no new formal result. It is an independent re-check of [`lean/VA` at `de429538`](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/tree/de429538e1683e38b16eb1fead32632aac32bc0d/lean/VA) (repository named in the [prior work](https://api.imd.fun/artifacts/b6009a2f4274108650895faf647d8fa28cde62166e1d9822d626e56f2dd54888)). Full transcript: [`logs/replay.log`](logs/replay.log).

Reproduce from the repository root with `bash research/rebuild/VA/baseline/replay.sh`. The script exits 0 on success, 1 on any failed required step, and 2 ("not built") if the pinned toolchain or prebuilt Mathlib is missing.

## Board statement (exact)

> ### 3. `[Target]` `EthLib` `leanSPHINCS` (`Sphincs/Verify.lean` + `Sphincs/Address.lean`) `515`-Permutation & `ADRS` Tweak-Injectivity Conformance
> Pinned upstream sources: `EthLib@212d502f` `EthLib/Cryptography/Sphincs/{Constants,Address,TweakableHash,Fors,Ots,Verify,Serialization}.lean` (cited normatively by `EIP-8504`).
> - Transcribe `EthLib`'s concrete 32-byte `ADRS` eight-`UInt32` address layout and `verifyWith` hash-call schedule.
> - Prove **(a)** strict `ADRS` domain-separation injectivity across all hash roles (`H_msg`, `FORS`, `WOTS+C`, and hypertree `fold` steps across `.bottom`, `.middle`, `.top`), **(b)** canonical `Signature` byte-serialization bijection, and **(c)** exact conformance to `Verify.lean`'s constant **`515`-permutation `Keccak-f[1600]` verification bound**.

Source: [verified-ethereum README L31-L34 @3a8cdbde](https://github.com/MuncleUscles/verified-ethereum/blob/3a8cdbde14be5e29b57cfbeb46c22894585342d6/README.md#L31-L34). It is VE-3 in [§2.3 and Brief 9 of the source report](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md#L315-L320).

## Theorem, premises, file, trunk

- Theorem: `VA.result : VA.RoleSeparation ∧ VA.CodecAgreement ∧ VA.VerifyAgreement`, [SphincsVerifierConformance.lean#L624](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/VA/SphincsVerifierConformance.lean#L624). Premises: none. The statement is closed and quantifies over every oracle `H`, public key, message and signature.
- Trunk SHA of the proof inputs: `de429538e1683e38b16eb1fead32632aac32bc0d`, extracted with `git archive`. The sha256 of every input file is checked against [`inputs.sha256`](inputs.sha256) (source `72f341e8…`, bundle `4a5023e3…`, Replay.lean `36a72463…`).
- Pins ([§2.7](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md#L203-L212)):
  - Lean 4.36.0 [`611c117b`](https://github.com/leanprover/lean4/commit/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). Printed by `lean --version`.
  - Mathlib [`fc4f59e5`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The prebuilt package's `lake-manifest.json`, `lean-toolchain` and `Mathlib.lean` match the raw files at that commit byte for byte ([`deps.sha256`](deps.sha256)).
  - EthLib [`212d502f`](https://github.com/ethereum/EthLib/tree/212d502f4cdecf59985e427a7c31e5a623be5416), vendored ([`vendor/SOURCES.md`](vendor/SOURCES.md), archive sha256 `03d8ad4d…`).
  - leanVM [`d3228718`](https://github.com/leanEthereum/leanVM/tree/d3228718029c792de015f75f469624ba2ac8f080) (archive sha256 `e861a92e…`).
  - Runner v6 [`a2a28236`](https://github.com/MuncleUscles/pnp.fun/tree/a2a28236abd2f4f91cd637333a4c75b36e625b31).

## Commands, outputs, exits (this machine, 2026-12-05)

`lake env` runs in a lake project with no `require` lines. Mathlib and its dependencies come from the prebuilt pinned packages on `LEAN_PATH`, and there is no network build. Every step is in [`logs/replay.log`](logs/replay.log).

| Step | Command | Exit | Output that matters |
|---|---|---|---|
| 3 standalone | `lake env lean --trust=0 SphincsVerifierConformance.lean` | 0 | `'VA.result' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| 4a/4b bundle | inherited `checks/prepare_bundle.py`, plus independent [`checks/reconstruct_bundle.py`](checks/reconstruct_bundle.py) | 0 / 0 | sha256 `4a5023e3…`; v2 fields; 5 Mathlib-only imports; `dependencies: []`; imports + source reproduce the standalone file byte for byte; the two generated files are identical (`cmp`, 4c) |
| 4d bundle build | `lake env lean --trust=0 Packaged.lean` | 0 | `'B_4a5023e3….VA.result' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| 5 axiom audit | `lake env lean --trust=0 -o …/SphincsVerifierConformance.olean …`, then `lake env lean --trust=0 AxiomsAll.lean` ([source](checks/AxiomsAll.lean)) | 0 / 0 | 350 declarations: 117 theorems, 184 defs, 10 inductives, 29 constructors, 10 recursors, no axiom or opaque declarations. `#print axioms` on all 117 theorems: each prints the three allowed axioms or none |
| 6 inspection | `lake env lean --trust=0 Inspect.lean` ([source](checks/Inspect.lean)) | 0 | `example : RoleSeparation ∧ CodecAgreement ∧ VerifyAgreement := VA.result` type-checks; the three definitions are printed; each conjunct's theorem shows the allowed axioms; `exitCost` evaluates to (268,271), (342,352), (416,433), (491,515) |
| 7 EthLib | `lake env lean --trust=0 -R ethlib -o … <module>.lean` for 18 modules | 0 ×18 | Vendored hashes match. The closure of `Sphincs.Serialization` imports only Lean core |
| 8 replay | `lake env lean --trust=0 --run Replay.lean ethlib`, then diff with [`expected-replay.txt`](expected-replay.txt) | 0 / 0 | 7/7 cases match the inherited output byte for byte, including `verify_valid_zero_seed: complete, accepted=true, calls=491, permutations=515` and `verify_wrong_root: bottom, …, calls=268, permutations=271` |
| 9 Rust | `cargo fetch --locked`, then `cargo test --locked --offline -p lean_sphincs --test lean_sphincs verify_matches_ethlib` (leanVM `d3228718`) | 0 / 0 | `test ethlib::verify_matches_ethlib ... ok`, `1 passed` |

Forbidden tokens: `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `extern`, `unsafe`, and `axiom`/`opaque` declarations are absent from the bundle source (reconstruct_bundle.py). The audit also rejects `sorryAx` and any axiom outside the allowed three. A scratch negative test with an `axiom` and a `sorry` made the audit exit 1 and name both.

## What kind of result each part is

- **Type definitions** (transcription, no proof content): `Byte`, `Bytes`, `Address` (eight words, [EthLib Address.lean](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Cryptography/Sphincs/Address.lean#L38-L153)), `Signature`/`LayerSignature`/`Opening` ([Types.lean](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Cryptography/Sphincs/Types.lean#L98-L140)), `Tag`, `Layer`, `VerifyRole`, `Exit`, `Counted`, and the model `verifyWith` ([L384](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/VA/SphincsVerifierConformance.lean#L384), transcribing [Verify.lean L64-L127](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Cryptography/Sphincs/Verify.lean#L64-L127)).
- **Model theorems**, kernel-checked over the Mathlib transcription rather than over EthLib:
  - `roleSeparation`: (a) for inputs satisfying `HasInput`.
  - `codecAgreement`: (b) inverse, exact 7,740-byte acceptance, boundaries 0/16/4240/5396/6552/7740.
  - `verifyAgreement`: (c) cost = `exitCost` on every input.
  - `result`: their conjunction.
- **External checks (executable, not proofs):**
  - `Replay.lean`: 7 concrete differential cases against compiled EthLib.
  - The Rust `verify_matches_ethlib` test. Its vectors come from EthLib `c4474ed4` per leanVM's `ethlib/COMMIT`. The two fixtures this replay uses are byte-identical to `212d502f`, and the whole `verify/` directory matched in a manual `diff -rq`.
  - The runner's 32,768-byte canonical-statement policy (not replayed, see below).
- **Exact proofs relative to EthLib:** none. No theorem states equality between the model and EthLib's `verifyWith`/codec on all inputs.

## Comparison

The rebuilt result matches what the work target claims and nothing more. Against the board record (from [STATUS.json at de429538](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/VA/STATUS.json)):

- [V#25](https://github.com/MuncleUscles/verified-ethereum/pull/25#issuecomment-7429916465) was rejected because its digest did not drive the indices and it lacked a codec. VA.result covers both: `digestIndex d` feeds `layerRoot`, and the codec is included.
- [V#80](https://github.com/MuncleUscles/verified-ethereum/pull/80) covers (b) only.
- [V#62](https://github.com/MuncleUscles/verified-ethereum/pull/62/files) and the credited [V#19](https://github.com/MuncleUscles/verified-ethereum/pull/19#issuecomment-7426289864) are prose audits with the same 271/352/433/515 counts.

Whether this beats them as a submission depends on the open gaps below.

## Dead ends and open gaps

- **Renderer.** The canonical-rendering replay of [export.py L287-L383](https://github.com/MuncleUscles/pnp.fun/blob/a2a28236abd2f4f91cd637333a4c75b36e625b31/lean/full_lean/export.py#L287-L383) was not run. It needs the runner image's `LeanExport` library, `problem_check` and a baseline export, and [audit_driver.py](https://github.com/MuncleUscles/pnp.fun/blob/a2a28236abd2f4f91cd637333a4c75b36e625b31/lean/full_lean/audit_driver.py) reads them from `/input`. The inherited measurement of 520,369 bytes against the 32,768-byte cap is therefore not independently confirmed. If it holds, the bundle is not fileable as is.
- **Universal refinement.** No universal refinement to EthLib exists, and there is no call-site coverage theorem for `RoleSeparation` (open gaps in STATUS.json). The seven replay cases exercise each exit but prove nothing universally.
- **Earlier round.** Round 2 could not build because it had no toolchain. This round used the prebuilt Lean 4.36.0 and Mathlib, so that blocker is gone.
- **Rust offline mode.** `cargo test --offline` fails on a cold cache (`no matching package named tikv-jemallocator`). It needs a prior `cargo fetch --locked`, which `replay.sh` runs. The Rust step is recorded but never fatal.
