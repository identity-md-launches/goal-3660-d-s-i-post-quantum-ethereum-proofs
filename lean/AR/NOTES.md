# AR — irreversible ECDSA retirement (round 3)

**Status: partial.** `EipAccountSpecs.ecdsa_retirement_irreversible` is proved, with no `sorry`,
over EthLib `212d502f` and the AS semantics of this goal's trunk
[`de429538`](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md).
The future-step relation is still an explicit summary rather than EthLib's interpreter, and AS's own target is
unproved, so this is not the exact board proposition. No submission JSON is produced. No pull request, issue, claim,
account, wallet, signature, transaction or live-board/GenLayer tool was used.

* File: `lean/AR/IrreversibleEcdsaRetirement.lean`; vendored AS module `lean/AR/AS/SetCodeFromSemantics.lean`
  (byte-identical to `lean/AS/SetCodeFromSemantics.lean` at trunk `de429538`, sha256
  `d4977c915d41c1895299c7f9503cf435b1ba4629d033bd1ca8f9aa844cc548f2`, checked by `checks/SHA256SUMS`).
* Pins: Lean 4.36.0 `611c117b`, Mathlib `fc4f59e5` (`import Mathlib`), EthLib
  [`212d502f`](https://github.com/ethereum/EthLib/tree/212d502f4cdecf59985e427a7c31e5a623be5416) and the closure in
  `lake-manifest.json` (VCVio `de1c84d6`, QuantumFoundations `5ecbeec2`, PolyFun `7f64d8b2`, cslib `22b39634`), each
  checked out and verified by `git rev-parse` in the replay.
* Command: `bash lean/AR/checks/replay.sh` (from the repository root). It checks forbidden tokens, the vendored
  hash and the `STATUS.json` fixture, builds the EthLib closure, compiles the AS module with
  `lake env lean --trust=0 -o …`, runs `lake env lean --trust=0 IrreversibleEcdsaRetirement.lean`, prints the theorem
  types and `#print axioms`, and fails on any axiom outside `propext, Classical.choice, Quot.sound`.
  Result: exit 0, 13 declarations, all `[propext, Classical.choice, Quot.sound]`. The output is in `BUILD.log`.

## Board statement

> Formalize `SETCODEFROM` pending-`codeHash` semantics (including child-frame revert discard,
> `DELEGATECALL`/`CALLCODE` prohibition, and `CREATE` non-empty return exceptional halt) over
> `EthLib.Execution.Evm` and prove permanent `EIP-3607` / `EIP-7702` `secp256k1` retirement.

[README L73–L74 at `9c20dbed`](https://github.com/MuncleUscles/pq-evm-blueprints/blob/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141/README.md#L73-L74).

## What is proved

`ecdsa_retirement_irreversible (fork) : ecdsa_retirement_irreversible_statement (CommittedMigration fork) (ReachableFuture fork)`.
For every account, committed state and reachable future, the future account has regular non-empty code, no
transaction accepted by EthLib's `checkInclusion` has it as recovered sender, and `authorityAccepts` never returns
`true` for it. The statement is the round-1 prepared statement. The round-1 `let` was inlined, which does not change
its meaning.

* `CommittedMigration fork a c`: from `s0`, where `a` was an EIP-7702 delegated account (its code satisfies
  `isValidDelegation`) not created in the transaction, AS's `commitPending s0 p = .ok (c, ∅)` ran with `p[a]? = some h`
  and every pending hash valid (`ValidPendingHash`: stored, non-empty, AS `isRegularCode`).
* `ReachableFuture fork` = `Reachable`, the closure under `LegalStep` plus **revert** to any earlier reachable snapshot
  with the reads of the reverted run kept (EthLib `withReadsOf`). `LegalStep` has these cases:
  * `frame`: any write that keeps every `codeHash` (value, nonce, storage, a new transaction or block);
  * `create c`: **creation** only at an address with empty code (EIP-684/7610), which changes only `c`;
  * `destroyCreated c`: SELFDESTRUCT under **EIP-6780**, only for an account created in the transaction;
  * `authorize`: EthLib `delegate`, only after `authorityAccepts … = .ok true`;
  * `setCodeFrom`: AS `commitPending` of valid pending hashes, including a later SETCODEFROM by the account itself.

Checked lemmas, each labelled partial: `legalStep_inv`/`reachable_inv` (regular-code preservation, with "not created
in this transaction"), `noIncluded_of_rnc` via `checkInclusion_checkSender` + `checkSender_rejects` (EIP-3607 through
the whole of
[`checkInclusion`](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Transactions/Inclusion.lean#L176-L347)),
`authorityAccepts_ne_true` (EIP-7702,
[`authorityAccepts`](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Transactions/Authorization.lean#L77-L87)),
`delegate_frame`, `modifyState_frame`, `setCode_frame`
([Tracker](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/State/Tracker.lean#L115-L430)),
`commitPending_keeps`, `commit_inv` and `isValidDelegation_of_regular`.

**Template hash stability is kept separate and not claimed.** The `setCodeFrom` case lets the account move to another
valid source, which changes its `codeHash`. Retirement holds anyway, because it needs only regular non-empty code.

## Remaining premises (AS and modelling)

1. **AS-1**: AS's selected theorem `setCodeFrom_frame_invariants` is unproved at `de429538`. AR uses only proved AS
   lemmas: `commitPending_spec`, `foldWrite_spec`, `getAccount_setAccount` and `getAccount_destroyAccount`.
2. **AS-2**: EthLib does not dispatch `0xA7` or thread `Pending`. The validity of pending hashes is therefore a guard on
   `LegalStep.setCodeFrom`, not a consequence of `setCodeFromStep` (AS conjunct 3).
3. **AS-3**: `ValidPendingHash` requires `0 < code.size`. AS `validSource` gives `codeHash ≠ EMPTY_CODE_HASH`, and
   linking the two needs Keccak-256 of the empty code evaluated in the kernel (`native_decide` is banned).
4. **STEP-1**: `frame`, `create` and `destroyCreated` summarise EthLib's interpreter (CALL/CREATE/SELFDESTRUCT); they
   are not derived from it.
5. **STEP-2**: `authorize` carries `CodeStoreKept`. EthLib `setCode` stores code under its keccak256, so it could
   overwrite another code only on a collision.

## Comparison

* [E#92](https://github.com/MuncleUscles/pq-evm-blueprints/pull/92) (head `2becc0fa`) is merged to `research` and
  credited 600 points. It proves `ecdsa_retirement_irreversible` over a one-account, core-Lean EIP-8298 event model, with
  EthLib execution out of scope. It is a credited result on this node but not the exact EthLib-level proposition, so AR
  is **not dropped**. This partial grounds both rejections in EthLib's own `checkInclusion` and `authorityAccepts`, and
  the migration in AS `commitPending` over EthLib `TransactionState`. Its future-step relation is still a summary, so it
  **does not beat E#92**.
* E#34 / V#31: no `hasSetCodeFrom h = false` premise and no `CleanRun` premise. Events on the account itself,
  including its own later SETCODEFROM commits, are included.

## Dead ends

* `lake build` of the vendored AS module fails on this machine. Lake writes trace files into the read-only prebuilt
  Mathlib (`…/Mathlib/Analysis/Convex/Slope.ir.sig.hash: read-only file system`), so the replay compiles the module
  with `lake env lean -o`.
* `omega` could not close the `authorityAccepts` goal after `simp`, because the hypothesis was
  `code = ByteArray.empty ∧ …`; substituting the empty code closed it.
* Rejecting the sender also needs `codeHash ≠ EMPTY_CODE_HASH` on its own, which follows from
  `getCode EMPTY_CODE_HASH = .ok empty`.
* Round 1 dead ends stand: V#31 `CleanRun`, and E#34 `hasSetCodeFrom h = false` with a custom `AccountCodeState`.
