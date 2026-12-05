# AS baseline: independent round-4 replay of `lean/AS/SetCodeFromSemantics.lean`

Target `base-as` of batch `wave-4` ([board](https://api.imd.fun/goals/a57a830b-17ff-4fbd-9ff4-1fac8232bed0/board?batch=wave-4)).
The task comes from Part 4, brief 2, and §2.7 of the
[D.S.I goal 3cdb32c2 report](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md).
The prior work is [artifact d8cf6dd8](https://api.imd.fun/artifacts/d8cf6dd87dc4f37d5e7a3aaeec739ffd9d246dc297dab1e74bf413cef21122bc).

## Status: **partial**. Built in full, and the target theorem is absent.

- **Full pinned build (new in this replay): BUILT, exit 0.** The unchanged file was compiled with its original
  `import Mathlib` and `import EthLib.Execution.Evm`, using `lake env lean --trust=0`. Log: [`logs/replay.log`](logs/replay.log).
- **The board's target theorem `EipAccountSpecs.setCodeFrom_frame_invariants` is ABSENT** at trunk `de42953`. The fixture
  confirms this with an environment lookup that prints `AS_TARGET_THEOREM_ABSENT`. The file defines only the statement
  `setCodeFrom_frame_invariants_statement : Prop`
  ([L226-L277](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L226-L277)).
  The node is therefore **partial**, not proved. No submission file is warranted.
- **Every accepted lemma rebuilds**, and each one prints `[propext, Classical.choice, Quot.sound]`. That covers 14 theorems plus the statement definition (see the table below).

## Board statement (exact)

| Field | Value | Source |
| --- | --- | --- |
| node | `EIPAA.SetCodeFromSemantics`, kind `lemma`, `dependsOn: ["EIPAA.FrameIntrospectionSpec"]`, status `pending`, claim `null` | [blueprint L58-L76 @ main 9c20dbe](https://github.com/MuncleUscles/pq-evm-blueprints/blob/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141/blueprints/pq-account-eips.blueprint.json#L58-L76) |
| title | "EIP-8298 (SETCODEFROM 0xA7) Pending-codeHash & Frame Rollback Semantics" | same |
| statementSummary | "Extends EthLib.Execution.Evm.Delegation (EIP-7702) with EIP-8298 SETCODEFROM(source): DELEGATECALL/CALLCODE rejection, child-frame revert discard, and CREATE non-empty return exceptional halt." | same |
| leanTarget | `lean/SetCodeFromSemantics.lean :: EipAccountSpecs.setCodeFrom_frame_invariants` | same |
| README | "Formalize `SETCODEFROM` pending-`codeHash` semantics (…) over `EthLib.Execution.Evm` and prove permanent `EIP-3607` / `EIP-7702` `secp256k1` retirement." | [README L73-L74](https://github.com/MuncleUscles/pq-evm-blueprints/blob/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141/README.md#L73-L74) |

This replay did not re-read the board. That is round 1's job; the brief makes this target a replay at a fixed commit. The
read recorded at trunk ([`lean/AS/STATUS.json`](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/STATUS.json)) stands.

## Theorem and premises

The target is the conjunction `setCodeFrom_frame_invariants_statement`
([L209-L277](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L209-L277)).
It quantifies over `fork`, `Meter` with `[GasMeter Meter]`, and `isSystem : Address → Bool`. It has no other premises and adds no axioms.

| Conjunct | Lemma at trunk (exact proof) | Lines | Replayed |
| --- | --- | --- | --- |
| 1 halt: static | `setCodeFromStep_static` | [L281-L285](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L281-L285) | yes |
| 1 halt: system contract (guard) | `setCodeFromStep_system` | [L287-L291](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L287-L291) | yes |
| 1 halt: not own code (guard) | `setCodeFromStep_notOwnCode` | [L293-L298](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L293-L298) | yes |
| 2 call-kind commutation | none | | **open** |
| 3 recording | none | | **open** |
| 4 rollback (error) | `pendingAfterChild_error` | [L300-L301](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L300-L301) | yes |
| 4 rollback (ok) | `pendingAfterChild_ok` | [L303](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L303) | yes (the file does not print it; the fixture does) |
| 5 commit | `commitPending_spec` (uses `foldWrite_spec`, `writeCodeHash_spec`, `getAccount_*`) | [L316-L392](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L316-L392) | yes |
| 6a creation, non-empty return | `finishCreation_adoptedAndReturned` | [L305-L312](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L305-L312) | yes |
| 6b creation, empty return | `finishCreation_empty` | [L394-L411](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L394-L411) | yes |
| 2′ DELEGATECALL non-vacuity witness | none | | **open** |

### What each item is

- **Type definitions** (data only, nothing proved): `Pending := Std.ExtTreeMap Address Hash32`, `XFrame`, `XError`
  ([L46-L80](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L46-L80)).
  The fixture `#check`s them.
- **Model definitions** (the job's own EIP-8298 extension, beside EthLib and not part of it): `setCodeFromStep`, `pendingAfterChild`,
  `writeCodeHash`, `commitPending`, `finishCreation`, `withCallKind`
  ([L83-L205](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L83-L205)).
  The **model theorems** above hold about these definitions. EthLib's interpreter does not dispatch `0xA7` itself, as the open gap in `STATUS.json` notes.
- **Statement**: `setCodeFrom_frame_invariants_statement : Prop` is a *definition*. Its `#print axioms` output only shows that it elaborates; it is not a proof.
- **Exact proofs**: the 14 theorems listed under Axioms. None of them uses `sorry`, `native_decide`, `bv_decide` or `axiom`.
- **External policy checks** (done by `replay.sh`, not by Lean): sha256 of the inputs at the trunk, the toolchain commit, the Mathlib file
  hash, dependency revisions against the manifest, sha256 of the vendored EthLib, a scan for banned tokens in the comment-stripped source,
  and an allow-list on every printed axiom set.

## File, trunk, pins

| Item | Value |
| --- | --- |
| file | [`lean/AS/SetCodeFromSemantics.lean` @ `de429538e1683e38b16eb1fead32632aac32bc0d`](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean), sha256 `d4977c915d41c1895299c7f9503cf435b1ba4629d033bd1ca8f9aa844cc548f2`. It matches `fileSha256` in [STATUS.json](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/STATUS.json). All four inputs are listed in [`inputs.sha256`](inputs.sha256). They are taken with `git archive de42953 lean/AS`. |
| Lean | 4.36.0, commit [`611c117b`](https://github.com/leanprover/lean4/commit/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). `lean --version` prints that commit, and the script checks it. |
| Mathlib | [`fc4f59e5`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The prebuilt fetch's `Mathlib.lean` sha256 `e71c7fdc…e6a7` equals [the file at that commit](https://raw.githubusercontent.com/leanprover-community/mathlib4/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib.lean). All 8 dependency revisions in the fetched Mathlib manifest (batteries `b4b25a38`, aesop `66ff77cf`, Qq `ff055a2f`, plausible `054b228c`, proofwidgets `2f0f3520`, importGraph `8370c640`, LeanSearchClient `4fb58e74`, Cli `50810f72`) equal [`lean/AS/lake-manifest.json`](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/lake-manifest.json). |
| EthLib | [`212d502f`](https://github.com/ethereum/EthLib/tree/212d502f4cdecf59985e427a7c31e5a623be5416), from [codeload tarball](https://codeload.github.com/ethereum/EthLib/tar.gz/212d502f4cdecf59985e427a7c31e5a623be5416) sha256 `03d8ad4d204267705a5c7b1b9f50012a1a201fd87073721ab6c00f232a080311`. The import closure of `EthLib.Execution.Evm` has 160 modules and imports only `Std` and EthLib: no Mathlib, VCVio, cslib, PolyFun or QuantumFoundations module. Those 160 files are vendored unchanged in [`vendor/EthLib-212d502f/`](vendor/EthLib-212d502f/), with `LICENSE`, `lakefile.lean`, `lake-manifest.json`, [`MODULES.txt`](vendor/EthLib-212d502f/MODULES.txt) and [`SHA256SUMS`](vendor/EthLib-212d502f/SHA256SUMS), so the replay runs offline. EthLib's own manifest also pins Mathlib `fc4f59e5`. |

The brief's other pins ("Blueprints v7, runner 20d4440e") do not enter the Lean build of this file, so this replay does not check them.

## Command, build output, exit

```
bash research/rebuild/AS/baseline/replay.sh
```
The script:
1. runs `git archive de42953 lean/AS`;
2. checks the hashes;
3. runs `lake build EthLib.Execution.Evm` from the vendored sources (321 jobs);
4. runs `lake env lean --trust=0 SetCodeFromSemantics.lean` on the **unchanged** file;
5. runs `lake env lean --trust=0 checks/AxiomsCheck.lean`, which imports the compiled file;
6. applies the policy checks.

Toolchain and packages come from `.imd/fetch/lean` and `.imd/fetch/lean-packages`, or from `LEAN_HOME`/`LEAN_PACKAGES`.
A missing toolchain prints `NOT BUILT` and exits 3. A failed compile prints Lean's `file:line:col` diagnostics and exits 1.
Both failure paths were tested. A missing toolchain gave exit 3. The policy step, fed a `sorry` source and a `sorryAx` axiom line, gave exit 1.

Cold run on 2026-12-05T22:46Z (x86_64, 32 cpus): **exit 0**, wall time 25.7 s. Compiling the main file took 7 s with `import Mathlib`.
The full transcript is [`logs/replay.log`](logs/replay.log). Main-file diagnostics: 6 deprecation **warnings** and no errors.
They are `if_pos` (L346:37, L351:33), `if_neg` (L347:37, L347:81, L352:33) and `if_true` (L402:35).

### `#print axioms` output (fixture `checks/AxiomsCheck.lean`)

```
'EipAccountSpecs.setCodeFrom_frame_invariants_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.setCodeFromStep_static' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.setCodeFromStep_system' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.setCodeFromStep_notOwnCode' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.pendingAfterChild_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.pendingAfterChild_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.finishCreation_adoptedAndReturned' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.finishCreation_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.getAccount_setAccount' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.getAccount_recordAccountRead' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.getAccount_destroyAccount' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.writeCodeHash_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.foldWrite_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'EipAccountSpecs.commitPending_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
AS_TARGET_THEOREM_ABSENT EipAccountSpecs.setCodeFrom_frame_invariants
```
The file's own 9 `#print axioms` lines
([L415-L423](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/SetCodeFromSemantics.lean#L415-L423))
print the same set. In total the policy saw 23 lines, all within {propext, Classical.choice, Quot.sound}.

## Full build vs. the earlier import-light replay (kept separate)

| Replay | Command | Outcome |
| --- | --- | --- |
| Round 2, prior worker ([BUILD.log](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/BUILD.log), [artifact](https://api.imd.fun/artifacts/d8cf6dd87dc4f37d5e7a3aaeec739ffd9d246dc297dab1e74bf413cef21122bc)): full file | `timeout 580 lake env lean --trust=0 SetCodeFromSemantics.lean` | **exit 124**, timed out loading `import Mathlib`. Not built. |
| Round 2, prior worker: import-light | `lean --trust=0` on the file minus line 1 | exit 0, 9 axiom lines within the allow-list |
| **This replay: full file, unchanged** | `lake env lean --trust=0 SetCodeFromSemantics.lean` | **exit 0, built**, 7 s |
| This replay: import-light (informational step 8, scratch copy minus line 1) | `lake env lean --trust=0 light/NoMathlib.lean` | exit 0, same 9 axiom lines. It does not affect the script's exit code. |

## Comparison (what it beats, or why not)

It beats nothing yet. The board's target theorem is absent, so there is no proof to compare against the board's entries.
The claims about other PRs below are as recorded at trunk in [STATUS.json `bestNow`](https://github.com/identity-md-launches/goal-3660-d-s-i-post-quantum-ethereum-proofs/blob/de429538e1683e38b16eb1fead32632aac32bc0d/lean/AS/STATUS.json):
- [E#23](https://github.com/MuncleUscles/pq-evm-blueprints/pull/23) is a credited research note, not a Lean proof.
- [E#34](https://github.com/MuncleUscles/pq-evm-blueprints/pull/34) and [V#31](https://github.com/MuncleUscles/verified-ethereum/pull/31) were not accepted (0 points).
- [V#22](https://github.com/MuncleUscles/verified-ethereum/pull/22) is open with no verdict.

What this replay adds is a second machine's confirmation that conjuncts 1, 4, 5, 6a and 6b are exact, axiom-clean proofs under the full pinned imports.

## Dead ends hit in this replay

- The first `lake build EthLib.Execution.Evm` failed: `object file …/EthLib/Execution/ErrorFormat.olean of module EthLib.Execution.ErrorFormat does not exist`.
  The cause was a local `lean_lib` with `roots = ["EthLib.Execution.Evm"]`, which does not own sibling modules such as `EthLib.Execution.ErrorFormat`.
  Changing it to `globs = ["EthLib.+"]` fixed the build.
- Building EthLib's full manifest closure (VCVio, cslib, PolyFun, QuantumFoundations) is unnecessary. The 160-module closure of `EthLib.Execution.Evm` is Std-only.

## Open (owned by `work-as`, not this target)

Conjuncts 2, 2′ and 3 and the assembly of `setCodeFrom_frame_invariants` are open. So is the connection to AF (EIP-8141).
Those changes belong to target `work-as` under `lean/AS/**`. This baseline stays pinned to `de42953` whatever lands there.
