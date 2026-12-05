# AR baseline replay (round 4): irreversible ECDSA retirement

**Status: partial.** The accepted source builds, but it declares only the *statement* `EipAccountSpecs.ecdsa_retirement_irreversible_statement`. The selected theorem `EipAccountSpecs.ecdsa_retirement_irreversible` does not exist in it (the fixture reports it `ABSENT`).

## Board statement (exact)
> Formalize `SETCODEFROM` pending-`codeHash` semantics (including child-frame revert discard, `DELEGATECALL`/`CALLCODE` prohibition, and `CREATE` non-empty return exceptional halt) over `EthLib.Execution.Evm` and prove permanent `EIP-3607` / `EIP-7702` `secp256k1` retirement.

Source: [README L73-L74 @ 9c20dbed](https://github.com/MuncleUscles/pq-evm-blueprints/blob/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141/README.md#L73-L74). It is quoted from the prior round's record, [`lean/AR/STATUS.json`](../../../../lean/AR/STATUS.json), and I did not re-read the board. Brief: [report.md Part 4 / §2.7](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md). Prior work: [artifact fb83238a…](https://api.imd.fun/artifacts/fb83238ab9fb28e22d6a939cb5747dfca0e8c3499d73678259656b4115835815) (not re-fetched in this replay).

## Inputs
- Trunk commit used for every proof input: `de429538e1683e38b16eb1fead32632aac32bc0d`, extracted with `git archive` (`lean/AR`). The source is unmodified, sha256 `b7cc9719ba4c2fb2f790e49c66a774d3c6f01f3e4005348817d6da71220fc306`.
- File: `lean/AR/IrreversibleEcdsaRetirement.lean` (59 lines).
- Toolchain: Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, from `.imd/fetch/lean`. Mathlib [fc4f59e5](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and its closure come from the prebuilt `.imd/fetch/lean-packages`.
- EthLib [212d502f](https://github.com/ethereum/EthLib/tree/212d502f4cdecf59985e427a7c31e5a623be5416): the 168-module import closure of `EthLib.Execution.Evm`, `…Transactions.Inclusion` and `…Transactions.Authorization` is vendored in `deps/EthLib/`, for offline replay. The closure has no VCVio, PolyFun or ToMathlib import. Each file's git blob hash was compared with the pinned tree. `deps/SHA256SUMS` (169 files) is re-checked on every run.

## Command and output
`bash research/rebuild/AR/baseline/replay.sh` exits **0** (log: `last-replay.log`). Steps:
1. Check hashes, `git archive`, and scan for `sorry`, `native_decide`, `bv_decide` and `axiom`. Result: none.
2. Compile the 168 EthLib modules one at a time with `lean -o`. This took about 4 minutes on this machine and is cached afterwards.
3. Run `IrreversibleEcdsaRetirement.lean` with `--trust=0`. Output: `'EipAccountSpecs.ecdsa_retirement_irreversible_statement' depends on axioms: [propext, Classical.choice, Quot.sound]`, exit 0.
4. Run `fixtures/Inspect.lean`, which prints and classifies the declarations (see below), exit 0. The script rejects any axiom outside `propext`, `Classical.choice`, `Quot.sound`.

**Deviation, stated plainly:** `lake env lean` could not be used offline. In a scratch workspace Lake tried to fetch EthLib and Mathlib from git (see log line 12). The replay therefore falls back to `lean --trust=0` with `LEAN_PATH` over the same pinned oleans, and labels the command that way in the log. On a machine where `lake env` works, the script uses it automatically.

## `#print axioms`
`[propext, Classical.choice, Quot.sound]` for `ecdsa_retirement_irreversible_statement`. There is no `sorryAx`.

## Classification of the declarations
| Declaration | Kind |
|---|---|
| `RegularNonemptyCode state account` | type definition: a `Prop` over EthLib `TransactionState`. The account's code exists, is non-empty, and `isValidDelegation code = false`. |
| `NoIncludedTransactionFrom state account` | type definition. No `checkInclusion … = .ok included` has `included.sender = account`. This is an **external policy check** over EthLib's EIP-3607 / EIP-7702 `checkInclusion`. |
| `NoAcceptedAuthorizationBy state account` | type definition. `authorityAccepts state account auth ≠ .ok true` for every authorization. External policy check over EthLib. |
| `ecdsa_retirement_irreversible_statement CommittedMigration ReachableFuture` | type definition (a `Prop`-valued `def`, **not a theorem**). It is the proposition "∀ committed, future, related ⇒ the three conjuncts". |
| `ecdsa_retirement_irreversible` | **absent**. |

- **Supporting lemmas:** none. The module declares exactly 4 constants, all `def`s.
- **Model theorems:** none.
- **Exact proofs:** none. Nothing is proved beyond type-checking the statement.

## Relations that remain parameters
`CommittedMigration : Address → TransactionState → Prop` and `ReachableFuture : TransactionState → TransactionState → Prop` are free arguments of the statement. They are not instantiated, constrained, or connected to EIP-8298 `SETCODEFROM` semantics (pending `codeHash`, child-frame revert discard, `DELEGATECALL`/`CALLCODE` prohibition, `CREATE` halt). Pinned EthLib has no such transition, per [`lean/AR/NOTES.md`](../../../../lean/AR/NOTES.md). Even the statement is only meaningful once the AS target supplies them.

## Comparison
It does not beat the prior results. The prior round records V#30 as a finite 300-point note, E#23 as a note, E#34/PR #34 as an assumption-laden custom model, and V#31's `CleanRun` as a dead end. See [report.md L260-L264](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md#L260-L264). I did not re-read the live board in this replay.

## Dead ends / notes
- A first attempt with an inline `.olean.tmp` output failed. Lean's module system writes `.olean.server` and `.olean.private` siblings named after the output, so oleans are now written under their final names.
- The `Cli` package has no prebuilt output in the fetch. It is not needed for this import closure.
- `lake env` is offline-unusable (above).
