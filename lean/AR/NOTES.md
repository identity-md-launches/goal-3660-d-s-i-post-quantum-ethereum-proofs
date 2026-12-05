# AR round-1 preparation notes

Status: **partial**. This is the statement-preparation round; the proof waits for
the AS `SETCODEFROM` transition semantics required by the pinned brief. No pull
request, issue, claim, account, wallet, signature, transaction, pnp command, or
live-board command was made.

## Board re-read

At 2026-12-05T19:17:08Z, current `main` commit
[`9c20dbed`](https://github.com/MuncleUscles/pq-evm-blueprints/tree/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141)
still states the target as:

> Formalize `SETCODEFROM` pending-`codeHash` semantics (including child-frame
> revert discard, `DELEGATECALL`/`CALLCODE` prohibition, and `CREATE` non-empty
> return exceptional halt) over `EthLib.Execution.Evm` and prove permanent
> `EIP-3607` / `EIP-7702` `secp256k1` retirement.

This is the exact text at
[`README.md` lines 73–74](https://github.com/MuncleUscles/pq-evm-blueprints/blob/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141/README.md#L73-L74).
The credited-building-block list at that commit does not list this node, and the
[open-PR search](https://github.com/MuncleUscles/pq-evm-blueprints/pulls?q=is%3Apr+is%3Aopen+base%3Aresearch)
found no post-cutoff PR for `EIPAA.IrreversibleEcdsaRetirement`.
The only open ECDSA/SETCODEFROM overlap was
[#34 at head `c80ee4d2`](https://github.com/MuncleUscles/pq-evm-blueprints/pull/34),
created at 2026-12-05T12:31:39Z, before the 14:18Z cutoff.

The pinned brief records V#30 head `e6f6c92e` as the 300-point finite V0/V1 note,
E#23 as a note, and no credited retirement theorem. It also records V#31's
`CleanRun` exclusion and E#34's `hasSetCodeFrom h = false` assumption as zero-point
dead ends; see
[`report.md` lines 260–264](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md#L260-L264).
PR #34's submitted artifact likewise defines its own `AccountCodeState` and states
the `hasSetCodeFrom h = false` premise, rather than refining EthLib's state and the
exact target; its declared limitation is visible in the
[`submission file`](https://github.com/MuncleUscles/pq-evm-blueprints/blob/c80ee4d2b5011eb9ea2732d5460cfba4e47de37d/research/submissions/eip8298-setcodefrom-retirement.json).

## Pinned EthLib definitions used

All source links below pin
[`ethereum/EthLib@212d502f`](https://github.com/ethereum/EthLib/tree/212d502f4cdecf59985e427a7c31e5a623be5416):

- [`Evm.Delegation.isValidDelegation`](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Evm/Delegation.lean#L25-L51)
  distinguishes regular code from the 23-byte EIP-7702 delegation indicator.
- [`Transactions.Inclusion.Included` and `checkSender`](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Transactions/Inclusion.lean#L176-L263)
  expose the recovered sender and enforce the EIP-3607/EIP-7702 code rule for
  ordinarily signed transactions.
- [`Transactions.Inclusion.checkInclusion`](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Transactions/Inclusion.lean#L265-L347)
  is the block-inclusion predicate used by `NoIncludedTransactionFrom`.
- [`Transactions.Authorization.recoverAuthority`](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Transactions/Authorization.lean#L50-L66)
  defines the recovered EIP-7702 authority.
- [`Transactions.Authorization.authorityAccepts`](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Transactions/Authorization.lean#L77-L87)
  accepts only empty code or a valid delegation indicator, with matching nonce.
- [`Transactions.Authorization.applyAuthorization`](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Transactions/Authorization.lean#L188-L225)
  orders signature recovery, scope, authority acceptance, charging, and delegation.

The corresponding pinned EIP rules are
[`EIP-8298` SETCODEFROM](https://github.com/ethereum/EIPs/blob/7188434ff8a816c192663fb8b150ae344ad52fa3/EIPS/eip-8298.md#specification),
[`EIP-3607` sender rejection](https://github.com/ethereum/EIPs/blob/7188434ff8a816c192663fb8b150ae344ad52fa3/EIPS/eip-3607.md#specification),
and [`EIP-7702` authorization/origination rules](https://github.com/ethereum/EIPs/blob/7188434ff8a816c192663fb8b150ae344ad52fa3/EIPS/eip-7702.md#specification).

## Prepared statement and remaining gap

`EipAccountSpecs.ecdsa_retirement_irreversible_statement` quantifies over EthLib
`Address` and `TransactionState`, then concludes for every committed migration and
reachable future that the account has regular non-empty code, no included signed
transaction recovers it as sender, and no EIP-7702 authorization passes
`authorityAccepts` for it. `CommittedMigration` and `ReachableFuture` are explicit
relation parameters because pinned EthLib predates EIP-8298 and contains no
`SETCODEFROM` transition. Round 3 must instantiate those parameters with AS's
EthLib refinement and prove the selected theorem
`EipAccountSpecs.ecdsa_retirement_irreversible`; replacing them with an abstract
state machine or assuming the installed code cannot contain `SETCODEFROM` would
repeat the rejected dead ends above.

No credited bundle is used, so there is no `Deps/` copy. Because the status is
partial, no v2 submission JSON is produced.
