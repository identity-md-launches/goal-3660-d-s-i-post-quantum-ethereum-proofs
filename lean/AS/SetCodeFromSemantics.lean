import Mathlib
import EthLib.Execution.Evm

/-!
# EIP-8298 `SETCODEFROM` (0xA7): pending code hash and frame semantics

Board node `EIPAA.SetCodeFromSemantics` of `MuncleUscles/pq-evm-blueprints`
(`blueprints/pq-account-eips.blueprint.json`), target
`lean/SetCodeFromSemantics.lean :: EipAccountSpecs.setCodeFrom_frame_invariants`.

This file states the target as `setCodeFrom_frame_invariants_statement : Prop` and proves it:
`theorem setCodeFrom_frame_invariants : setCodeFrom_frame_invariants_statement` (round 2 of goal
a57a830b, after AF). No `sorry`, `native_decide` or `bv_decide`; axioms `propext`,
`Classical.choice`, `Quot.sound`. The non-vacuity witness (conjunct 2′) never evaluates Keccak in
the kernel: the frame runs the empty code, whose hash is the code hash of an absent account.

Sources (see `NOTES.md` for permalinks):

* EIP-8298 at ethereum/EIPs `06f4e92ed06a8a123e39df4e437119583b621e86`.
* EthLib `212d502f4cdecf59985e427a7c31e5a623be5416`: `EthLib.Execution.Evm.Delegation`
  (`isValidDelegation`, `delegatedAddress`), `Machine.Frame` (`Message`, `Evm`, `chargeGas`),
  `State.Tracker` (`TransactionState`, `getAccount`, `getCode`, `modifyState`, `createdAccounts`).

The extension keeps EthLib's frame `Evm fork Meter` unchanged and adds beside it the one piece of
state that EIP-8298 introduces: the map of pending code hashes. The guard of the instruction tests
the hash of the code loaded for the frame against the current account's own code, never the call
kind, so a DELEGATECALL or CALLCODE frame that runs code of the account's own hash may adopt.
-/

namespace EipAccountSpecs

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State

/-! ## Parameters of EIP-8298 -/

/-- The opcode of `SETCODEFROM`. -/
def SETCODEFROM_OPCODE : UInt8 := 0xA7

/-- `COLD_ACCOUNT_ACCESS` under the EIP-8038 parameters that EIP-8298 quotes. -/
def COLD_ACCOUNT_ACCESS : Nat := 3000

/-- `WARM_ACCESS` under the EIP-8038 parameters that EIP-8298 quotes. -/
def WARM_ACCESS : Nat := 100

/-- `ACCOUNT_WRITE` under the EIP-8038 parameters that EIP-8298 quotes. -/
def ACCOUNT_WRITE : Nat := 9000

/-! ## The extended machine -/

/-- The pending code hashes of a transaction: at most one per account. -/
abbrev Pending := Std.ExtTreeMap Address Hash32

/-- An EthLib frame together with the pending code hashes of its transaction. -/
structure XFrame (fork : Fork) (Meter : Type) where
  /-- EthLib's frame, unchanged. -/
  evm : Evm fork Meter
  /-- The pending code hashes, which no instruction reads and no observer sees. -/
  pending : Pending

/-- Why the extended machine stops a frame: an EthLib error, or one of EIP-8298's halts. -/
inductive XError where
  /-- An error of EthLib's machine, including `EvmError.revert`. -/
  | evm (e : EvmError)
  /-- `SETCODEFROM` runs for a system contract. -/
  | systemContract
  /-- `SETCODEFROM` runs in a frame that does not execute the current account's own code. -/
  | notOwnCode
  /-- A creation whose initcode adopted a code hash returned non-empty data. -/
  | adoptedAndReturned
  deriving DecidableEq

/-- Whether an error is an exceptional halt, that is, anything but REVERT. -/
def XError.isExceptionalHalt : XError → Bool
  | .evm .revert => false
  | _ => true

/-- Lift an EthLib result into the extended machine. -/
def liftE {α : Type} : Except EvmError α → Except XError α
  | .ok a => .ok a
  | .error e => .error (.evm e)

variable {fork : Fork} {Meter : Type}

/-- The hash of the code loaded for the frame. -/
def loadedCodeHash (x : XFrame fork Meter) : Hash32 :=
  EthLib.Cryptography.Hash.Keccak.keccak256 x.evm.code

/-- Whether the frame is a creation frame: EthLib gives a creation message no target. -/
def isCreationFrame (x : XFrame fork Meter) : Bool :=
  x.evm.message.target.isNone

/-- Whether the frame executes the current account's own code, by the table of EIP-8298:

* no code: the frame is the account's creation frame;
* an EIP-7702 delegation indicator: the loaded code hash is the named account's `codeHash`;
* any other code: the loaded code hash is the account's `codeHash`.

The call kind (`isCallCode`, `codeAddress`, `caller`) is not consulted. -/
def executesOwnCode (x : XFrame fork Meter) : Bool :=
  let tx := x.evm.state
  let account := tx.getAccount x.evm.message.currentTarget
  if account.codeHash = EMPTY_CODE_HASH then
    isCreationFrame x
  else
    match tx.getCode account.codeHash with
    | .error _ => false
    | .ok code =>
      match delegatedAddress code with
      | some delegate => decide (loadedCodeHash x = (tx.getAccount delegate).codeHash)
      | none => decide (loadedCodeHash x = account.codeHash)

/-- Whether code is regular deployed code: it does not start with `0xef` (EIP-3541, EIP-7702). -/
def isRegularCode (code : ByteArray) : Bool :=
  code.data[0]? != some 0xef

/-- Whether `source` is a valid source account of EIP-8298: it exists, has code, the code is
regular, and it was not created in the current transaction. -/
def validSource (tx : TransactionState) (source : Address) : Bool :=
  match tx.getAccountOptional source with
  | none => false
  | some account =>
    account.codeHash != EMPTY_CODE_HASH &&
    (match tx.getCode account.codeHash with
      | .ok code => isRegularCode code
      | .error _ => false) &&
    !(tx.createdAccounts.contains source)

/-- `SETCODEFROM_SOURCE_GAS`: the access of `source`, then the read of its first code byte. -/
def sourceGas (evm : Evm fork Meter) (source : Address) : Nat :=
  (if evm.substate.accessedAddresses.contains source then WARM_ACCESS else COLD_ACCOUNT_ACCESS) +
    WARM_ACCESS

/-- The code hash that a new pending hash is compared with: the pending one, else `codeHash`. -/
def priorCodeHash (x : XFrame fork Meter) (account : Address) : Hash32 :=
  (x.pending[account]?).getD (x.evm.state.getAccount account).codeHash

/-- One step of `SETCODEFROM` at the program counter, by EIP-8298.

`isSystem` names the system contracts, which the protocol calls from `SYSTEM_ADDRESS`.

The halts come first and charge nothing. An invalid source pushes `0` and changes nothing but
gas and the accessed addresses. A valid source records its `codeHash` as the pending code hash
of the current account, pushes `1`, and leaves every `codeHash` of the state unchanged. -/
def setCodeFromStep [GasMeter Meter] (isSystem : Address → Bool) (x : XFrame fork Meter) :
    Except XError (XFrame fork Meter) := do
  let evm := x.evm
  if evm.message.isStatic then throw (.evm .writeInStaticContext)
  let current := evm.message.currentTarget
  if isSystem current then throw .systemContract
  if !executesOwnCode x then throw .notOwnCode
  let (word, stack) ← liftE evm.stack.pop
  let source := toAddressMasked word
  let evm ← liftE (chargeGas evm (sourceGas evm source))
  let evm := { evm with substate := { evm.substate with
    accessedAddresses := evm.substate.accessedAddresses.insert source } }
  if validSource evm.state source then
    let h := (evm.state.getAccount source).codeHash
    let evm ← liftE (chargeGas evm WARM_ACCESS)
    let evm ← if h ≠ priorCodeHash x current then liftE (chargeGas evm ACCOUNT_WRITE)
      else pure evm
    let stack ← liftE (stack.push 1)
    return { evm := { evm with stack, pc := evm.pc + 1 }, pending := x.pending.insert current h }
  else
    let stack ← liftE (stack.push 0)
    return { evm := { evm with stack, pc := evm.pc + 1 }, pending := x.pending }

/-- The pending hashes of the parent after a child frame: the child's on success, otherwise
those at the child's entry (EIP-8298: "each account has again the pending code hash, if any,
that it had when the frame was entered"). -/
def pendingAfterChild (atEntry : Pending) (child : Except XError Pending) : Pending :=
  match child with
  | .ok p => p
  | .error _ => atEntry

/-- Write one pending code hash. -/
def writeCodeHash (tx : TransactionState) (address : Address) (h : Hash32) :
    Except StateError TransactionState :=
  tx.modifyState fork address fun account => .ok { account with codeHash := h }

/-- The end of a top-level frame that succeeded: write every pending code hash, then clear. -/
def commitPending (tx : TransactionState) (p : Pending) :
    Except StateError (TransactionState × Pending) := do
  let tx ← p.foldlM (fun tx a h => writeCodeHash (fork := fork) tx a h) tx
  return (tx, ∅)

/-- What a creation installs when its initcode succeeds, with `created` the new account:
returned code when nothing is pending; the pending hash when the return data is empty;
an exceptional halt when both a pending hash and return data are present.
`installReturned` is EthLib's ordinary deposit of returned code. -/
def finishCreation (installReturned : TransactionState → ByteArray →
      Except XError TransactionState)
    (tx : TransactionState) (p : Pending) (created : Address) (output : ByteArray) :
    Except XError (TransactionState × Pending) :=
  match p[created]? with
  | none => do return (← installReturned tx output, p)
  | some h =>
    if output.size = 0 then do
      let tx ← (writeCodeHash (fork := fork) tx created h).mapError (fun e => .evm (.state e))
      return (tx, p.erase created)
    else throw .adoptedAndReturned

/-- The frame `x` with the call-kind fields of its message replaced: the entry type of a
CALL, DELEGATECALL or CALLCODE frame that runs the same code for the same current account. -/
def withCallKind (x : XFrame fork Meter) (caller : Address) (codeAddress : Option Address)
    (isCallCode shouldTransferValue : Bool) : XFrame fork Meter :=
  { x with evm := { x.evm with message := { x.evm.message with
      caller, codeAddress, isCallCode, shouldTransferValue } } }

/-! ## The target -/

/-- The statement of `EipAccountSpecs.setCodeFrom_frame_invariants`: the extended EthLib
machine follows the EIP-8298 rules at every frame boundary.

1. Halt: a static frame, a system contract, or a frame that does not execute the current
   account's own code halts exceptionally.
2. Call kind: the verdict of the guard depends only on the loaded code, not on the entry type;
   and there is a DELEGATECALL frame whose `SETCODEFROM` records a pending hash (the EIP's
   same-hash allowance, which the blueprint's blanket ban would forbid).
3. Recording: a valid source sets the pending hash of the current account to the source's
   `codeHash`, pushes `1`, and leaves every account of the state unchanged; an invalid source
   pushes `0` and leaves the pending hashes unchanged.
4. Rollback: a child frame that reverts or halts leaves its parent the pending hashes it had at
   the child's entry; one that succeeds passes its own on.
5. Commit: when a top-level frame succeeds, every pending hash is written as the `codeHash` of
   its account, and the pending hashes are cleared.
6. Creation: initcode that adopted a hash and returned data halts exceptionally; with empty
   return data the adopted hash becomes the created account's `codeHash`. -/
def setCodeFrom_frame_invariants_statement : Prop :=
  (∀ (fork : Fork) (Meter : Type) [GasMeter Meter] (isSystem : Address → Bool),
    -- 1. Halt.
    (∀ x : XFrame fork Meter, x.evm.message.isStatic = true →
      setCodeFromStep isSystem x = .error (.evm .writeInStaticContext)) ∧
    (∀ x : XFrame fork Meter, x.evm.message.isStatic = false →
      isSystem x.evm.message.currentTarget = true →
      setCodeFromStep isSystem x = .error .systemContract) ∧
    (∀ x : XFrame fork Meter, x.evm.message.isStatic = false →
      isSystem x.evm.message.currentTarget = false → executesOwnCode x = false →
      setCodeFromStep isSystem x = .error .notOwnCode) ∧
    -- 2. Call kind.
    (∀ (x : XFrame fork Meter) caller codeAddress isCallCode shouldTransferValue,
      setCodeFromStep isSystem (withCallKind x caller codeAddress isCallCode shouldTransferValue)
        = (setCodeFromStep isSystem x).map
            (fun y => withCallKind y caller codeAddress isCallCode shouldTransferValue)) ∧
    -- 3. Recording.
    (∀ x y : XFrame fork Meter, setCodeFromStep isSystem x = .ok y →
      (∀ a, y.evm.state.getAccount a = x.evm.state.getAccount a) ∧
      (∀ w, x.evm.stack.pop.toOption.map Prod.fst = some w →
        let source := toAddressMasked w
        (validSource x.evm.state source = true →
          y.pending = x.pending.insert x.evm.message.currentTarget
            (x.evm.state.getAccount source).codeHash ∧
          y.evm.stack.pop.toOption.map Prod.fst = some 1) ∧
        (validSource x.evm.state source = false →
          y.pending = x.pending ∧ y.evm.stack.pop.toOption.map Prod.fst = some 0))) ∧
    -- 4. Rollback.
    (∀ (atEntry : Pending) (e : XError), pendingAfterChild atEntry (.error e) = atEntry) ∧
    (∀ (atEntry p : Pending), pendingAfterChild atEntry (.ok p) = p) ∧
    -- 5. Commit.
    (∀ (tx tx' : TransactionState) (p p' : Pending),
      commitPending (fork := fork) tx p = .ok (tx', p') →
      p' = ∅ ∧ ∀ a h, p[a]? = some h → (tx'.getAccount a).codeHash = h) ∧
    -- 6. Creation.
    (∀ installReturned (tx : TransactionState) (p : Pending) created output h,
      p[created]? = some h → output.size ≠ 0 →
      finishCreation (fork := fork) installReturned tx p created output
        = .error .adoptedAndReturned) ∧
    (∀ installReturned (tx tx' : TransactionState) (p p' : Pending) created h,
      p[created]? = some h →
      finishCreation (fork := fork) installReturned tx p created ByteArray.empty = .ok (tx', p') →
      (tx'.getAccount created).codeHash = h ∧ p'[created]? = none)) ∧
  -- 2'. Non-vacuity of the same-hash allowance, with EthLib's pre-Glamsterdam meter `Nat`:
  -- for every non-system account `a` some DELEGATECALL frame (no value transfer, no CALLCODE,
  -- code loaded from another address) executing as `a` records a new pending hash for `a`.
  ∀ (fork : Fork) (isSystem : Address → Bool) (a : Address), isSystem a = false →
    ∃ x y : XFrame fork Nat,
      x.evm.message.currentTarget = a ∧ x.evm.message.target = some a ∧
      x.evm.message.isCallCode = false ∧ x.evm.message.shouldTransferValue = false ∧
      x.evm.message.codeAddress ≠ some a ∧
      setCodeFromStep isSystem x = .ok y ∧ y.pending[a]? ≠ x.pending[a]?

/-! ## Conjuncts 1, 4, 6a (round 1) -/

theorem setCodeFromStep_static [GasMeter Meter] (isSystem : Address → Bool) (x : XFrame fork Meter)
    (h : x.evm.message.isStatic = true) :
    setCodeFromStep isSystem x = .error (.evm .writeInStaticContext) := by
  simp [setCodeFromStep, h]
  rfl

theorem setCodeFromStep_system [GasMeter Meter] (isSystem : Address → Bool) (x : XFrame fork Meter)
    (hs : x.evm.message.isStatic = false) (h : isSystem x.evm.message.currentTarget = true) :
    setCodeFromStep isSystem x = .error .systemContract := by
  simp [setCodeFromStep, hs, h]
  rfl

theorem setCodeFromStep_notOwnCode [GasMeter Meter] (isSystem : Address → Bool)
    (x : XFrame fork Meter) (hs : x.evm.message.isStatic = false)
    (hsys : isSystem x.evm.message.currentTarget = false) (h : executesOwnCode x = false) :
    setCodeFromStep isSystem x = .error .notOwnCode := by
  simp [setCodeFromStep, hs, hsys, h]
  rfl

theorem pendingAfterChild_error (atEntry : Pending) (e : XError) :
    pendingAfterChild atEntry (.error e) = atEntry := rfl

theorem pendingAfterChild_ok (atEntry p : Pending) : pendingAfterChild atEntry (.ok p) = p := rfl

theorem finishCreation_adoptedAndReturned
    (installReturned : TransactionState → ByteArray → Except XError TransactionState)
    (tx : TransactionState) (p : Pending) (created : Address) (output : ByteArray) (h : Hash32)
    (hp : p[created]? = some h) (hout : output.size ≠ 0) :
    finishCreation (fork := fork) installReturned tx p created output
      = .error .adoptedAndReturned := by
  simp [finishCreation, hp, hout]
  rfl

/-! ## Round 2: frame-boundary parts (5 commit, 6b creation with empty return) -/

theorem getAccount_setAccount (tx : TransactionState) (a b : Address) (o : Option Account) :
    (tx.setAccount a o).getAccount b = if a = b then o.getD EMPTY_ACCOUNT else tx.getAccount b := by
  unfold TransactionState.getAccount TransactionState.getAccountOptional TransactionState.setAccount
  by_cases h : a = b
  · subst h; simp
  · have : compare a b ≠ .eq := by rw [Ne, Std.compare_eq_iff_eq]; exact h
    simp [Std.ExtTreeMap.getElem?_insert, this, h]

theorem getAccount_recordAccountRead (tx : TransactionState) (a b : Address) :
    (tx.recordAccountRead a).getAccount b = tx.getAccount b := rfl

theorem getAccount_destroyAccount (tx : TransactionState) (a b : Address) :
    (tx.destroyAccount a).getAccount b = if a = b then EMPTY_ACCOUNT else tx.getAccount b := by
  unfold TransactionState.destroyAccount
  rw [getAccount_setAccount]; rfl

theorem writeCodeHash_spec (tx tx' : TransactionState) (a : Address) (h : Hash32)
    (hw : writeCodeHash (fork := fork) tx a h = .ok tx') :
    (tx'.getAccount a).codeHash = h ∧ ∀ b, b ≠ a → tx'.getAccount b = tx.getAccount b := by
  unfold writeCodeHash TransactionState.modifyState at hw
  simp only [bind, Except.bind, pure, Except.pure] at hw
  split at hw
  · rename_i hd
    cases hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    have he := hd.2
    simp only [TransactionState.accountExistsAndIsEmpty, TransactionState.getAccountOptional,
      TransactionState.setAccount, Std.ExtTreeMap.getElem?_insert_self, Bool.and_eq_true,
      decide_eq_true_eq] at he
    refine ⟨?_, fun b hb => ?_⟩
    · rw [getAccount_destroyAccount, if_pos rfl]; exact he.1.2.symm
    · rw [getAccount_destroyAccount, if_neg (Ne.symm hb), getAccount_setAccount, if_neg (Ne.symm hb)]
      rfl
  · cases hw
    refine ⟨?_, fun b hb => ?_⟩
    · rw [getAccount_setAccount, if_pos rfl]; rfl
    · rw [getAccount_setAccount, if_neg (Ne.symm hb)]; rfl

theorem foldWrite_spec : ∀ (l : List (Address × Hash32)) (tx tx' : TransactionState),
    l.Pairwise (fun x y => ¬ compare x.1 y.1 = .eq) →
    l.foldlM (fun tx (b : Address × Hash32) => writeCodeHash (fork := fork) tx b.1 b.2) tx = .ok tx' →
    (∀ a h, (a, h) ∈ l → (tx'.getAccount a).codeHash = h) ∧
    (∀ b, (∀ h, (b, h) ∉ l) → tx'.getAccount b = tx.getAccount b)
  | [], tx, tx', _, hf => by
    cases hf; exact ⟨by simp, fun _ _ => rfl⟩
  | (a, h) :: rest, tx, tx', hp, hf => by
    simp only [List.foldlM_cons, bind, Except.bind] at hf
    split at hf
    · cases hf
    · rename_i t1 h1
      obtain ⟨hA, hB⟩ := writeCodeHash_spec tx t1 a h h1
      obtain ⟨ih1, ih2⟩ := foldWrite_spec rest t1 tx' (List.pairwise_cons.mp hp).2 hf
      have hnot : ∀ h', (a, h') ∉ rest := by
        intro h' hm
        have := (List.pairwise_cons.mp hp).1 _ hm
        exact this (Std.compare_eq_iff_eq.mpr rfl)
      refine ⟨fun b hb hm => ?_, fun b hb => ?_⟩
      · rcases List.mem_cons.mp hm with e | hm
        · cases e; rw [ih2 _ hnot]; exact hA
        · exact ih1 b hb hm
      · have hba : b ≠ a := by
          rintro rfl; exact hb h (List.mem_cons_self ..)
        rw [ih2 b (fun h' hm => hb h' (List.mem_cons_of_mem _ hm)), hB b hba]

theorem commitPending_spec (tx tx' : TransactionState) (p p' : Pending)
    (hc : commitPending (fork := fork) tx p = .ok (tx', p')) :
    p' = ∅ ∧ ∀ a h, p[a]? = some h → (tx'.getAccount a).codeHash = h := by
  unfold commitPending at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  · rename_i t1 h1
    cases hc
    refine ⟨rfl, fun a h ha => ?_⟩
    rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList] at h1
    exact (foldWrite_spec _ _ _ Std.ExtTreeMap.distinct_keys_toList h1).1 a h
      (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr ha)

theorem finishCreation_empty
    (installReturned : TransactionState → ByteArray → Except XError TransactionState)
    (tx tx' : TransactionState) (p p' : Pending) (created : Address) (h : Hash32)
    (hp : p[created]? = some h)
    (hf : finishCreation (fork := fork) installReturned tx p created ByteArray.empty = .ok (tx', p')) :
    (tx'.getAccount created).codeHash = h ∧ p'[created]? = none := by
  unfold finishCreation at hf
  rw [hp] at hf
  simp only [ByteArray.size_empty, if_true, bind, Except.bind, pure, Except.pure, Except.mapError] at hf
  split at hf
  · cases hf
  · rename_i t1 heq
    cases hf
    split at heq
    · cases heq
    · rename_i t2 h1
      cases heq
      exact ⟨(writeCodeHash_spec _ _ _ _ h1).1, Std.ExtTreeMap.getElem?_erase_self⟩


theorem push_pop {s s' : Stack} {v : U256} (h : s.push v = .ok s') : s'.pop = .ok (v, s) := by
  unfold Stack.push at h
  split at h
  · cases h
  · cases h; rfl

/-! ## Round 2 (wave 4): conjuncts 2, 3, 2′ and the theorem -/

macro "xsimp" : tactic => `(tactic| (simp [withCallKind, bind, Except.bind, pure, Except.pure, liftE,
  chargeGas, sourceGas, Except.map, throw, throwThe, MonadExceptOf.throw, *] <;> rfl))

theorem setCodeFromStep_withCallKind [GasMeter Meter] (isSystem : Address → Bool)
    (x : XFrame fork Meter) caller codeAddress isCallCode shouldTransferValue :
    setCodeFromStep isSystem (withCallKind x caller codeAddress isCallCode shouldTransferValue)
      = (setCodeFromStep isSystem x).map
          (fun y => withCallKind y caller codeAddress isCallCode shouldTransferValue) := by
  have hown : executesOwnCode (withCallKind x caller codeAddress isCallCode shouldTransferValue)
    = executesOwnCode x := rfl
  have hpr : priorCodeHash (withCallKind x caller codeAddress isCallCode shouldTransferValue)
    = priorCodeHash x := rfl
  unfold setCodeFromStep
  rw [hown, hpr]
  clear hown hpr
  by_cases h1 : x.evm.message.isStatic = true
  · xsimp
  by_cases h2 : isSystem x.evm.message.currentTarget = true
  · xsimp
  by_cases h3 : executesOwnCode x = true
  swap
  · xsimp
  rcases hp : x.evm.stack.pop with e | ⟨w, st⟩
  · xsimp
  rcases hc : GasMeter.charge x.evm.gas (sourceGas x.evm (toAddressMasked w)) with e | g1 <;>
    simp [sourceGas] at hc
  · xsimp
  by_cases hv : validSource x.evm.state (toAddressMasked w) = true
  · rcases hc2 : GasMeter.charge g1 WARM_ACCESS with e | g2
    · xsimp
    by_cases hn : (x.evm.state.getAccount (toAddressMasked w)).codeHash
        = priorCodeHash x x.evm.message.currentTarget
    · rcases hs : st.push 1#256 with e | st' <;> xsimp
    · rcases hc3 : GasMeter.charge g2 ACCOUNT_WRITE with e | g3
      · xsimp
      rcases hs : st.push 1#256 with e | st' <;> xsimp
  · rcases hs : st.push 0#256 with e | st' <;> xsimp
macro "hsimp" h:ident : tactic => `(tactic| (simp [bind, Except.bind, pure, Except.pure, liftE,
  chargeGas, sourceGas, throw, throwThe, MonadExceptOf.throw, *] at $h:ident))

theorem setCodeFromStep_record [GasMeter Meter] (isSystem : Address → Bool)
    (x y : XFrame fork Meter) (h : setCodeFromStep isSystem x = .ok y) :
    (∀ a, y.evm.state.getAccount a = x.evm.state.getAccount a) ∧
    (∀ w, x.evm.stack.pop.toOption.map Prod.fst = some w →
      let source := toAddressMasked w
      (validSource x.evm.state source = true →
        y.pending = x.pending.insert x.evm.message.currentTarget
          (x.evm.state.getAccount source).codeHash ∧
        y.evm.stack.pop.toOption.map Prod.fst = some 1) ∧
      (validSource x.evm.state source = false →
        y.pending = x.pending ∧ y.evm.stack.pop.toOption.map Prod.fst = some 0)) := by
  unfold setCodeFromStep at h
  by_cases h1 : x.evm.message.isStatic = true
  · hsimp h
  by_cases h2 : isSystem x.evm.message.currentTarget = true
  · hsimp h
  by_cases h3 : executesOwnCode x = true
  swap
  · hsimp h
  rcases hp : x.evm.stack.pop with e | ⟨w, st⟩
  · hsimp h
  rcases hc : GasMeter.charge x.evm.gas (sourceGas x.evm (toAddressMasked w)) with e | g1 <;>
    simp [sourceGas] at hc
  · hsimp h
  by_cases hv : validSource x.evm.state (toAddressMasked w) = true
  · rcases hc2 : GasMeter.charge g1 WARM_ACCESS with e | g2
    · hsimp h
    by_cases hn : (x.evm.state.getAccount (toAddressMasked w)).codeHash
        = priorCodeHash x x.evm.message.currentTarget
    · rcases hs : st.push 1#256 with e | st'
      · hsimp h
      hsimp h
      subst h
      refine ⟨fun a => rfl, fun w' hw => ?_⟩
      simp [Except.toOption] at hw; subst hw
      simp [hv, hn, push_pop hs, Except.toOption]
    · rcases hc3 : GasMeter.charge g2 ACCOUNT_WRITE with e | g3
      · hsimp h
      rcases hs : st.push 1#256 with e | st'
      · hsimp h
      hsimp h
      subst h
      refine ⟨fun a => rfl, fun w' hw => ?_⟩
      simp [Except.toOption] at hw; subst hw
      simp [hv, push_pop hs, Except.toOption]
  · rcases hs : st.push 0#256 with e | st'
    · hsimp h
    hsimp h
    subst h
    refine ⟨fun a => rfl, fun w' hw => ?_⟩
    simp [Except.toOption] at hw; subst hw
    simp [hv, push_pop hs, Except.toOption]
theorem delegatedAddress_delegationIndicator (d : Address) :
    delegatedAddress (delegationIndicator d) = some d := by
  have hsz : (delegationIndicator d).size = 23 := by
    simp [delegationIndicator, DELEGATION_MARKER, ByteArray.size]
  have hv : isValidDelegation (delegationIndicator d) = true := by
    simp only [isValidDelegation, hsz, DELEGATION_SIZE, decide_true, Bool.true_and,
      decide_eq_true_eq]
    unfold delegationIndicator
    apply ByteArray.ext
    simp [DELEGATION_MARKER, ByteArray.extract, ByteArray.copySlice]
  unfold delegatedAddress
  rw [dif_pos hv]
  simp only [Option.some.injEq]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  unfold delegationIndicator
  simp [DELEGATION_MARKER, ByteArray.getElem_eq_getElem_data]

theorem ins2_fst {n : Nat} {β : Type} (k1 k2 : Vector UInt8 n) (v1 v2 : β) (h : k1 ≠ k2) :
    (((∅ : Std.ExtTreeMap (Vector UInt8 n) β).insert k1 v1).insert k2 v2)[k1]? = some v1 := by
  rw [Std.ExtTreeMap.getElem?_insert, if_neg (by rw [Std.compare_eq_iff_eq]; exact Ne.symm h),
    Std.ExtTreeMap.getElem?_insert_self]

theorem ins2_snd {n : Nat} {β : Type} (k1 k2 : Vector UInt8 n) (v1 v2 : β) :
    (((∅ : Std.ExtTreeMap (Vector UInt8 n) β).insert k1 v1).insert k2 v2)[k2]? = some v2 :=
  Std.ExtTreeMap.getElem?_insert_self

theorem ins2_none {n : Nat} {β : Type} (k1 k2 k : Vector UInt8 n) (v1 v2 : β) (h1 : k1 ≠ k)
    (h2 : k2 ≠ k) : (((∅ : Std.ExtTreeMap (Vector UInt8 n) β).insert k1 v1).insert k2 v2)[k]? = none := by
  rw [Std.ExtTreeMap.getElem?_insert, if_neg (by rw [Std.compare_eq_iff_eq]; exact h2),
    Std.ExtTreeMap.getElem?_insert, if_neg (by rw [Std.compare_eq_iff_eq]; exact h1)]
  simp

theorem decide_self {α : Type} (a : α) (inst : Decidable (a = a)) : @decide (a = a) inst = true :=
  decide_eq_true rfl

section witness
variable (a s d : Address) (Ha Hs : Hash32)

/-- The state of the witness frame. -/
def witnessState : TransactionState :=
  { parent := ⟨⟨∅, ∅, ∅⟩, ∅, ∅, ∅, ∅⟩,
    accountWrites := ((∅ : Std.ExtTreeMap Address (Option Account)).insert a
      (some ⟨0, 0, Ha⟩)).insert s (some ⟨0, 0, Hs⟩),
    storageWrites := ∅,
    codeWrites := ((∅ : Std.ExtTreeMap Hash32 ByteArray).insert Ha (delegationIndicator d)).insert
      Hs .empty,
    createdAccounts := ∅, storageClears := ∅, transientStorage := ∅, accountReads := ∅,
    storageReads := ∅ }

variable {a s d Ha Hs}
variable (has : a ≠ s) (had : a ≠ d) (hsd : s ≠ d) (hHa : Ha ≠ EMPTY_CODE_HASH)
  (hHs : Hs ≠ EMPTY_CODE_HASH) (hne : Ha ≠ Hs)
include has
theorem witnessState_a : (witnessState a s d Ha Hs).getAccount a = ⟨0, 0, Ha⟩ := by
  simp only [witnessState, TransactionState.getAccount, TransactionState.getAccountOptional,
    ins2_fst _ _ _ _ has]; rfl
omit has
theorem witnessState_s : (witnessState a s d Ha Hs).getAccountOptional s = some ⟨0, 0, Hs⟩ := by
  simp only [witnessState, TransactionState.getAccountOptional, ins2_snd]
include had hsd
theorem witnessState_d : (witnessState a s d Ha Hs).getAccount d = EMPTY_ACCOUNT := by
  simp only [witnessState, TransactionState.getAccount, TransactionState.getAccountOptional,
    ins2_none _ _ _ _ _ had hsd]
  simp [State.getAccountOptional]
omit had hsd
include hHa hne
theorem witnessState_codeA :
    (witnessState a s d Ha Hs).getCode Ha = .ok (delegationIndicator d) := by
  simp only [witnessState, TransactionState.getCode, if_neg hHa, ins2_fst _ _ _ _ hne]
omit hHa hne
include hHs
theorem witnessState_codeS : (witnessState a s d Ha Hs).getCode Hs = .ok .empty := by
  simp only [witnessState, TransactionState.getCode, if_neg hHs, ins2_snd]
/-- The witness frame of conjunct 2′: account `a` holds an EIP-7702 indicator to `d` under the
code hash `Ha`; the DELEGATECALL-shaped frame (code loaded from `d`, no value, not CALLCODE) runs
the empty code, whose hash is the code hash of `d` (no account, so `EMPTY_CODE_HASH`) — no Keccak
evaluation is needed; the source `s` holds regular code under `Hs`. -/
def witnessFrame (fork : Fork) (a s d : Address) (Ha Hs : Hash32) (w : U256) : XFrame fork Nat :=
  let blockEnv : BlockEnvironment fork :=
    { chainId := 0, coinbase := a, number := 0, gasLimit := 0, timestamp := 0, difficulty := 0,
      blockHashes := [], baseFeePerGas := fun _ => 0, prevRandao := fun _ => Vector.replicate 32 0,
      excessBlobGas := fun _ => 0, parentBeaconBlockRoot := fun _ => Ha, slotNumber := fun _ => 0 }
  let txEnv : TransactionEnvironment fork :=
    { origin := a, gasPrice := 0, blobVersionedHashes := fun _ => [] }
  let message : Message fork :=
    { blockEnv := blockEnv, txEnv := txEnv, caller := a, target := some a, currentTarget := a,
      gas := 100000, value := 0, data := .empty, codeAddress := some d, code := .empty,
      depth := 1, shouldTransferValue := false, isStatic := false, disablePrecompiles := false,
      isCallCode := false }
  let stack : Stack := ⟨[w], by simp [STACK_LIMIT]⟩
  { evm :=
      { pc := 0, stack := stack, memory := ByteArray.empty, code := ByteArray.empty,
        validJumpDestinations := #[], gas := 100000, running := true, message := message,
        output := ByteArray.empty, returnData := ByteArray.empty,
        state := witnessState a s d Ha Hs, substate := Substate.empty, error := none },
    pending := ∅ }

include has had hsd hHa hne
omit hHs in
theorem witnessFrame_executesOwnCode (fork : Fork) (w : U256) :
    executesOwnCode (witnessFrame fork a s d Ha Hs w) = true := by
  simp only [executesOwnCode, witnessFrame, witnessState_a has, if_neg hHa,
    witnessState_codeA hHa hne, delegatedAddress_delegationIndicator, witnessState_d had hsd]
  simp only [loadedCodeHash, EMPTY_ACCOUNT, EMPTY_CODE_HASH]
  exact decide_self _ _
omit has had hsd hHa hne

include hHs
theorem witnessState_validSource : validSource (witnessState a s d Ha Hs) s = true := by
  simp only [validSource, witnessState_s, witnessState_codeS hHs]
  simp [hHs, isRegularCode, witnessState]

include has had hsd hHa hne
set_option maxRecDepth 100000 in
theorem witnessFrame_step (fork : Fork) (isSystem : Address → Bool) (w : U256)
    (hsys : isSystem a = false) (hw : toAddressMasked w = s) :
    ∃ y, setCodeFromStep isSystem (witnessFrame fork a s d Ha Hs w) = .ok y ∧
      y.pending[a]? = some Hs := by
  unfold setCodeFromStep
  rw [witnessFrame_executesOwnCode (has := has) (had := had) (hsd := hsd) (hHa := hHa) (hne := hne)]
  have hv : validSource (witnessState a s d Ha Hs) s = true := witnessState_validSource hHs
  simp [witnessFrame, hsys, liftE, bind, Except.bind, pure, Except.pure, Stack.pop, chargeGas,
    GasMeter.charge, sourceGas, hw, hv, Stack.push, STACK_LIMIT, WARM_ACCESS, COLD_ACCOUNT_ACCESS,
    ACCOUNT_WRITE, Substate.empty]
  split <;> exact ⟨_, rfl, by
    simp only [TransactionState.getAccount, witnessState_s]; exact Std.ExtTreeMap.getElem?_insert_self⟩
omit has had hsd hHa hne hHs
end witness
/-- Three distinct masked addresses: for any `a`, two of them differ from `a`. -/
theorem address_choice (a : Address) : ∃ w s d, toAddressMasked w = s ∧ a ≠ s ∧ a ≠ d ∧ s ≠ d := by
  have h01 : toAddressMasked 0 ≠ toAddressMasked 1 := by decide
  have h02 : toAddressMasked 0 ≠ toAddressMasked 2 := by decide
  have h12 : toAddressMasked 1 ≠ toAddressMasked 2 := by decide
  by_cases ha0 : a = toAddressMasked 0
  · subst ha0; exact ⟨1, _, _, rfl, h01, h02, h12⟩
  by_cases ha1 : a = toAddressMasked 1
  · subst ha1; exact ⟨0, _, _, rfl, Ne.symm h01, h12, h02⟩
  · exact ⟨0, _, toAddressMasked 1, rfl, ha0, ha1, h01⟩

/-- Two distinct code hashes other than `EMPTY_CODE_HASH`, without computing it. -/
theorem hash_choice : ∃ Ha Hs : Hash32, Ha ≠ EMPTY_CODE_HASH ∧ Hs ≠ EMPTY_CODE_HASH ∧ Ha ≠ Hs := by
  have h01 : (Vector.replicate 32 0 : Hash32) ≠ Vector.replicate 32 1 := by decide
  have h02 : (Vector.replicate 32 0 : Hash32) ≠ Vector.replicate 32 2 := by decide
  have h12 : (Vector.replicate 32 1 : Hash32) ≠ Vector.replicate 32 2 := by decide
  by_cases e0 : EMPTY_CODE_HASH = Vector.replicate 32 0
  · rw [e0]; exact ⟨_, _, Ne.symm h01, Ne.symm h02, h12⟩
  by_cases e1 : EMPTY_CODE_HASH = Vector.replicate 32 1
  · rw [e1]; exact ⟨_, _, h01, Ne.symm h12, h02⟩
  · exact ⟨_, _, Ne.symm e0, Ne.symm e1, h01⟩

/-- Conjunct 2′: the same-hash allowance of EIP-8298 L61 is inhabited. -/
theorem delegatecall_sameHash_witness (fork : Fork) (isSystem : Address → Bool) (a : Address)
    (hsys : isSystem a = false) :
    ∃ x y : XFrame fork Nat,
      x.evm.message.currentTarget = a ∧ x.evm.message.target = some a ∧
      x.evm.message.isCallCode = false ∧ x.evm.message.shouldTransferValue = false ∧
      x.evm.message.codeAddress ≠ some a ∧
      setCodeFromStep isSystem x = .ok y ∧ y.pending[a]? ≠ x.pending[a]? := by
  obtain ⟨w, s, d, hw, has, had, hsd⟩ := address_choice a
  obtain ⟨Ha, Hs, hHa, hHs, hne⟩ := hash_choice
  obtain ⟨y, hy, hpy⟩ := witnessFrame_step has had hsd hHa hHs hne fork isSystem w hsys hw
  refine ⟨witnessFrame fork a s d Ha Hs w, y, rfl, rfl, rfl, rfl, ?_, hy, ?_⟩
  · simp only [witnessFrame, ne_eq, Option.some.injEq]; exact Ne.symm had
  · rw [hpy]; simp [witnessFrame]

/-- **`EipAccountSpecs.setCodeFrom_frame_invariants`**: the extended EthLib machine follows the
EIP-8298 rules at every frame boundary (conjuncts 1–6 and 2′ of
`setCodeFrom_frame_invariants_statement`). -/
theorem setCodeFrom_frame_invariants : setCodeFrom_frame_invariants_statement := by
  refine ⟨fun fork Meter _ isSystem => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    delegatecall_sameHash_witness⟩
  · exact fun x h => setCodeFromStep_static isSystem x h
  · exact fun x hs h => setCodeFromStep_system isSystem x hs h
  · exact fun x hs hsys h => setCodeFromStep_notOwnCode isSystem x hs hsys h
  · exact fun x c ca ic st => setCodeFromStep_withCallKind isSystem x c ca ic st
  · exact fun x y h => setCodeFromStep_record isSystem x y h
  · exact pendingAfterChild_error
  · exact pendingAfterChild_ok
  · exact fun tx tx' p p' h => commitPending_spec tx tx' p p' h
  · exact fun ir tx p c o h hp ho => finishCreation_adoptedAndReturned ir tx p c o h hp ho
  · exact fun ir tx tx' p p' c h hp hf => finishCreation_empty ir tx tx' p p' c h hp hf
end EipAccountSpecs

#print axioms EipAccountSpecs.setCodeFrom_frame_invariants_statement
#print axioms EipAccountSpecs.setCodeFromStep_static
#print axioms EipAccountSpecs.setCodeFromStep_system
#print axioms EipAccountSpecs.setCodeFromStep_notOwnCode
#print axioms EipAccountSpecs.pendingAfterChild_error
#print axioms EipAccountSpecs.pendingAfterChild_ok
#print axioms EipAccountSpecs.finishCreation_adoptedAndReturned
#print axioms EipAccountSpecs.writeCodeHash_spec
#print axioms EipAccountSpecs.foldWrite_spec
#print axioms EipAccountSpecs.commitPending_spec
#print axioms EipAccountSpecs.finishCreation_empty
#print axioms EipAccountSpecs.push_pop
#print axioms EipAccountSpecs.setCodeFromStep_withCallKind
#print axioms EipAccountSpecs.setCodeFromStep_record
#print axioms EipAccountSpecs.delegatedAddress_delegationIndicator
#print axioms EipAccountSpecs.witnessFrame_executesOwnCode
#print axioms EipAccountSpecs.witnessState_validSource
#print axioms EipAccountSpecs.witnessFrame_step
#print axioms EipAccountSpecs.address_choice
#print axioms EipAccountSpecs.hash_choice
#print axioms EipAccountSpecs.delegatecall_sameHash_witness
#print axioms EipAccountSpecs.setCodeFrom_frame_invariants
