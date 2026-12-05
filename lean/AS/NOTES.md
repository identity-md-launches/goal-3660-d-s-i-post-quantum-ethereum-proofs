# AS — EIP-8298 `SETCODEFROM` semantics: round-1 notes

Board node `EIPAA.SetCodeFromSemantics` (blueprints track), target
`lean/SetCodeFromSemantics.lean :: EipAccountSpecs.setCodeFrom_frame_invariants`
([blueprint, main `9c20dbe`, lines 58–76](https://github.com/MuncleUscles/pq-evm-blueprints/blob/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141/blueprints/pq-account-eips.blueprint.json#L58-L76)).
Brief: Part 4, Brief 2 and §2.7 of the
[D.S.I goal 3cdb32c2 report](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md).

Round 1 prepares: the file states the target as
`EipAccountSpecs.setCodeFrom_frame_invariants_statement : Prop` over EthLib's own types and proves
the easy parts; the theorem `setCodeFrom_frame_invariants` itself is round 2's (after AF).

## Board re-read (2026-12-05T18:34Z)

* Node status on `main` (`9c20dbe`): `"status": "pending"`, `"claim": null`, `"settlement": null` —
  [blueprint L69-L71](https://github.com/MuncleUscles/pq-evm-blueprints/blob/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141/blueprints/pq-account-eips.blueprint.json#L69-L71).
  Not credited.
* README statement:
  [README L73-L74](https://github.com/MuncleUscles/pq-evm-blueprints/blob/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141/README.md#L73-L74).
* [E#23](https://github.com/MuncleUscles/pq-evm-blueprints/pull/23) (head `5c4ea2b4`): merged to
  `research` 2026-12-05T08:17Z, credited 300 research points — a research **note**
  ([`research/notes/eip8298-pending-retirement.md`](https://github.com/MuncleUscles/pq-evm-blueprints/blob/5c4ea2b46d2f97e6e8cd3f882521be708b33093f/research/notes/eip8298-pending-retirement.md)),
  not a Lean proof of the node. Its finding (guard tests the own-code hash, not the call kind;
  pending hash commits or rolls back with the frame) is what this statement formalises.
* [E#34](https://github.com/MuncleUscles/pq-evm-blueprints/pull/34) (head `c80ee4d2`): kernel check
  passed, "Review complete — not accepted (0 points)" on merit (2026-12-05T12:41Z). PR still open.
* [V#22](https://github.com/MuncleUscles/verified-ethereum/pull/22) (head `73d80d0b`): open,
  "Claim Comment Verified — Awaiting Studio Wallet Submission" (2026-12-05T13:36Z); no verdict.
* [V#31](https://github.com/MuncleUscles/verified-ethereum/pull/31) (head `85ee93ad`): "not accepted
  (0 points)" (2026-12-05T05:57Z).
* No pull request in either repository created after 2026-12-05T14:18Z mentions `SETCODEFROM`,
  `8298` or `EIPAA` (scan of `GET /repos/MuncleUscles/{pq-evm-blueprints,verified-ethereum}/pulls?state=all`,
  75 and 77 PRs). The newest touching the node is E#34 (12:31Z). So: **not dropped**.

## EthLib definitions this extends (EthLib `212d502f`)

| Definition | Use here |
| --- | --- |
| [`DELEGATION_MARKER`, `isValidDelegation`, `delegatedAddress` — `Evm/Delegation.lean` L26-L51](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Evm/Delegation.lean#L26-L51) | own-code row "EIP-7702 delegation indicator" of `executesOwnCode` |
| [`Message` — `Evm/Machine/Frame.lean` L249-L287](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Evm/Machine/Frame.lean#L249-L287) | `currentTarget`, `target` (none = creation frame), `isStatic`, `isCallCode`, `codeAddress` |
| [`Evm`, `chargeGas` — `Frame.lean` L314-L349](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Evm/Machine/Frame.lean#L314-L349) | the frame that `XFrame` wraps unchanged; gas charges |
| [`GasMeter Nat` — `Frame.lean` L119-L136](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Evm/Machine/Frame.lean#L119-L136) | meter of the non-vacuity witness |
| [DELEGATECALL/CALLCODE message — `Evm/Call/Instructions.lean` L283-L307](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Evm/Call/Instructions.lean#L283-L307) | DELEGATECALL keeps `currentTarget`, `target := some current`, `shouldTransferValue := false` |
| [creation message `target := none` — `Evm/Call/Create.lean` L174](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Evm/Call/Create.lean#L174) | `isCreationFrame` |
| [`TransactionState.createdAccounts` — `State/Tracker.lean` L127](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/State/Tracker.lean#L127) | EIP-6780 "created in the current transaction" for `validSource` |
| [`getAccountOptional`, `getAccount`, `getCode` — `Tracker.lean` L156-L187](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/State/Tracker.lean#L156-L187) | source validity, own-code check |
| [`modifyState` — `Tracker.lean` L372-L384](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/State/Tracker.lean#L372-L384) | `writeCodeHash` (commit, creation install) |
| [`EMPTY_CODE_HASH` — `State/Account.lean` L41](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/State/Account.lean#L41) | `source.codeHash != EMPTYCODEHASH` |
| [`toAddressMasked` — `Base/Address.lean` L36](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Base/Address.lean#L36) | low 160 bits of the popped word |
| [`EvmError` — `Evm/Errors.lean` L24-L66](https://github.com/ethereum/EthLib/blob/212d502f4cdecf59985e427a7c31e5a623be5416/EthLib/Execution/Evm/Errors.lean#L24-L66) | `XError.evm`; REVERT vs exceptional halt |

EthLib has no pending-hash state and no opcode `0xA7`; the extension adds the map
`Pending := Std.ExtTreeMap Address Hash32` beside the unchanged `Evm fork Meter` (`XFrame`).

## EIP-8298 rules used (ethereum/EIPs `06f4e92e`, 2026-12-04T15:56Z)

File: [`EIPS/eip-8298.md` @ `06f4e92ed06a8a123e39df4e437119583b621e86`](https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md).

| Rule | Lines | Lean |
| --- | --- | --- |
| Source validity (exists, non-empty hash, not `0xEF`, not created this tx) | [L42-L47](https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#L42-L47) | `validSource` |
| Halts: static context, system contract | [L49](https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#L49) | conjuncts 1a, 1b |
| Own-code table; creation frame | [L51-L59](https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#L51-L59) | `executesOwnCode`, conjunct 1c |
| **DELEGATECALL and CALLCODE**: "Code is compared by hash, so the address it was loaded from is irrelevant: a frame entered by `DELEGATECALL` or `CALLCODE` executes the account's own code if its target holds code with the required hash or is delegated to an account that does." | [L61](https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#L61) | conjuncts 2 and 2′ |
| **Pending codeHash**: recording, push `1`/`0`, no change to `codeHash` | [L63-L65](https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#L63-L65) | `setCodeFromStep`, conjunct 3 |
| Revert/halt restores the pending hash at frame entry | [L67](https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#L67) | `pendingAfterChild`, conjunct 4 |
| **End-of-transaction commit** (top-level frame success; per frame for EIP-8141) | [L69-L79](https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#L69-L79) | `commitPending`, conjunct 5 |
| **CREATE with non-empty return**: pending + non-empty → exceptional halt; pending + empty → write | [L81-L91](https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#L81-L91) | `finishCreation`, conjunct 6 |
| Gas: source, current-access, write | [L97-L119](https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#L97-L119) | `sourceGas`, `priorCodeHash` |
| ECDSA origination after the write (for AR) | [L93-L95](https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#L93-L95) | not here; AR's target |

## Settled: the same-hash allowance contradicts the blueprint's blanket ban

The blueprint ([L61](https://github.com/MuncleUscles/pq-evm-blueprints/blob/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141/blueprints/pq-account-eips.blueprint.json#L61))
and README ([L74](https://github.com/MuncleUscles/pq-evm-blueprints/blob/9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141/README.md#L74))
say "DELEGATECALL/CALLCODE rejection" / "prohibition". EIP-8298 at `06f4e92e` L61 says the opposite
for own-hash code: a DELEGATECALL or CALLCODE frame whose loaded code has the own-code hash **may**
execute `SETCODEFROM`. Only *foreign* code reached by DELEGATECALL/CALLCODE is rejected — and it is
rejected because of its hash, by the same guard that rejects foreign code under CALL.

So the two **do** contradict as written: a machine that halts on every DELEGATECALL/CALLCODE frame
is not a refinement of the EIP (it halts where the EIP records a pending hash). E#23 reached the same
reading at EIP revision `2531ce09`; the text is unchanged in substance at `06f4e92e`.

Decision for this target: follow the EIP. The guard is `executesOwnCode` (loaded code hash vs.
own-code hash), which never reads `isCallCode`, `codeAddress`, `caller` or `shouldTransferValue`.
The statement records both halves:

* conjunct 2: changing only the call-kind fields of the message commutes with the step, so the
  verdict cannot depend on the call kind;
* conjunct 2′: for every non-system account there is a DELEGATECALL-shaped frame
  (`isCallCode = false`, `shouldTransferValue = false`, `codeAddress ≠ some a`, `target = some a`)
  whose `SETCODEFROM` records a new pending hash — the allowance is inhabited, so the blanket
  ban is refuted inside the statement, not stipulated.

The blueprint wording should read "foreign-code rejection (by own-code hash or creation frame),
including foreign code under DELEGATECALL/CALLCODE".

## Round-2 plan and hints

* Conjuncts 1, 4, 6a are already proved in the file (`setCodeFromStep_static`, `_system`,
  `_notOwnCode`, `pendingAfterChild_*`, `finishCreation_adoptedAndReturned`).
* Conjunct 2: unfold `setCodeFromStep`; `executesOwnCode`, `chargeGas`, `Stack.pop/push` never read
  the four call-kind fields; case on each `Except` bind.
* Conjunct 2′: avoid computing Keccak in the kernel. Build the state with `a` holding a delegation
  indicator to `d` under an arbitrary hash `H_a`, set `d.codeHash := keccak256 x.evm.code`, and pick
  `H_a`, the source hash, from two distinct 32-byte vectors by `by_cases … = EMPTY_CODE_HASH`.
  Take `x.pending = ∅` so `y.pending[a]? = some _ ≠ none`. `BlockEnvironment fork` and
  `TransactionEnvironment fork` values must be constructed.
* Conjunct 5: induction over `Std.ExtTreeMap.foldlM`; `modifyState` at `b ≠ a` leaves
  `getAccount a`; when Paris deletes an empty account, `getAccount` returns `EMPTY_ACCOUNT` whose
  `codeHash` equals the written `EMPTY_CODE_HASH`.
* What this does **not** yet connect: EthLib's interpreter (`Interpreter.lean`, `Call/*`) does not
  dispatch `0xA7` or carry `Pending`; the frame-boundary conjuncts are stated on the extension's own
  `pendingAfterChild`/`commitPending`/`finishCreation`, not on `processMessage`. A full simulation
  against EthLib's recursion is the open gap (see `STATUS.json`).

## Dead ends recorded (from the brief and the board)

* E#34 (0 points) and V#31 (rejected) entered outcomes as Boolean premises. Here every outcome is
  computed by a defined function (`setCodeFromStep`, `pendingAfterChild`, `commitPending`,
  `finishCreation`); no hypothesis states an outcome.
* A blanket DELEGATECALL/CALLCODE ban would contradict EIP L61 (settled above).

## Round 3 (wave-4, work-as)

* `EipAccountSpecs.setCodeFrom_frame_invariants` is now present and kernel-checked:
  conjunct 2 (`setCodeFromStep_withCallKind`), 3 (`setCodeFromStep_record`) and 2′
  (`delegatecall_sameHash_witness`, permitted by
  [EIP-8298 @06f4e92e](https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md))
  closed; fixtures nesting, equal hash, invalid source, mismatched hash, DELEGATECALL same hash and
  CREATE return in `checks/Fixtures.lean`.
* Check: `bash lean/AS/checks/replay.sh` exit 0; every `#print axioms` ⊆ {propext, Classical.choice, Quot.sound}.
  Source sha256 `c09767916b681ee5154ec1dcbff0e678a0623e3ac6ab9c261bc5cbaf25d641c0`, 36494 bytes.
* Board status: **partial** — the proof is of this file's statement, over the extension functions,
  not of EthLib's interpreter recursion; AF's frame relation not connected. No
  `research/submissions/AS.json` / `dsi-as.json`: not an exact proof of the board proposition and the
  source exceeds the 30000-byte v2 cap.
