import Mathlib
import EthLib.Execution.Evm
import EthLib.Execution.Transactions.Inclusion
import EthLib.Execution.Transactions.Authorization
import AS.SetCodeFromSemantics

/-!
# AR: irreversible ECDSA retirement after EIP-7702 + EIP-8298 `SETCODEFROM` migration

Board node of `MuncleUscles/pq-evm-blueprints` (README L73-L74 at `9c20dbed`), target
`EipAccountSpecs.ecdsa_retirement_irreversible`. `AS.SetCodeFromSemantics` is the AS file of
this goal's trunk `de429538`, vendored byte for byte (sha256 in `checks/SHA256SUMS`).

Status: **partial**. Every declaration below is proved, but the legally reachable
futures are the explicit relation `LegalStep`/`Reachable`, a summary of EthLib's interpreter
plus AS's `commitPending`, not EthLib's interpreter itself, and AS's own target
`setCodeFrom_frame_invariants` is still unproved. See `NOTES.md` for the remaining premises.
-/

namespace EipAccountSpecs

open EthLib.Base
open EthLib.Execution
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-! ## The prepared statement (round 1, unchanged in meaning) -/

/-- The account has code, and that code is neither empty nor an EIP-7702 delegation
indicator. This is the account-code condition that makes EIP-3607 reject a signed
transaction sender and EIP-7702 reject an authorization authority. -/
def RegularNonemptyCode (state : TransactionState) (account : Address) : Prop :=
  ∃ code : ByteArray,
    state.getCode (state.getAccount account).codeHash = .ok code ∧
    0 < code.size ∧
    isValidDelegation code = false

/-- No ordinarily signed transaction that recovers `account` as its sender passes
EthLib's block-inclusion rules. The omitted `knownSender` argument is therefore
`none`; simulated transactions are intentionally outside the retirement claim. -/
def NoIncludedTransactionFrom (state : TransactionState) (account : Address) : Prop :=
  ∀ (fork : Fork) (chainId : UInt64) (env : BlockEnvironment fork)
      (used : BlockGas) (tx : Transaction) (included : Included),
    checkInclusion chainId env used state tx = .ok included →
      included.sender ≠ account

/-- No EIP-7702 authorization can pass the code-and-nonce acceptance check when
`account` is used as its recovered authority. -/
def NoAcceptedAuthorizationBy (state : TransactionState) (account : Address) : Prop :=
  ∀ auth : Authorization, authorityAccepts state account auth ≠ .ok true

/-- For every committed migration and every reachable future: regular non-empty code,
no included signed transaction from the account, no accepted authorization by it. -/
def ecdsa_retirement_irreversible_statement
    (CommittedMigration : Address → TransactionState → Prop)
    (ReachableFuture : TransactionState → TransactionState → Prop) : Prop :=
  ∀ (account : Address) (committed future : TransactionState),
    CommittedMigration account committed →
    ReachableFuture committed future →
      RegularNonemptyCode future account ∧
      NoIncludedTransactionFrom future account ∧
      NoAcceptedAuthorizationBy future account

/-! ## Round 3: the instantiated relations (AS `commitPending` at de429538) -/

/-- A code hash that a `SETCODEFROM` may commit: its code is stored, non-empty and regular
(AS `isRegularCode`: it does not start with `0xef`). Labelled AS premise P3: AS `validSource`
gives `codeHash ≠ EMPTY_CODE_HASH`, and `0 < code.size` is taken here instead of deriving it
from Keccak-256 of the empty code. -/
def ValidPendingHash (s : TransactionState) (h : Hash32) : Prop :=
  ∃ code : ByteArray, s.getCode h = .ok code ∧ 0 < code.size ∧ isRegularCode code = true

/-- Every stored code stays stored under its hash. -/
def CodeStoreKept (s s' : TransactionState) : Prop :=
  ∀ h c, s.getCode h = .ok c → s'.getCode h = .ok c

/-- No account becomes "created in this transaction" (EIP-6780) by the step. -/
def CreatedKept (s s' : TransactionState) : Prop :=
  ∀ b, b ∈ s'.createdAccounts → b ∈ s.createdAccounts

/-- The legal state steps after the migration, at `fork`.

* `frame`: any write that leaves every `codeHash` in place (value transfer, nonce, storage,
  logs, a new transaction or block over the same accounts).
* `create c`: a creation at an address with empty code (EIP-684/EIP-7610 collision rule)
  that changes only `c`, possibly marking `c` created.
* `destroyCreated c`: SELFDESTRUCT under EIP-6780, which deletes or clears only an account
  created in the same transaction.
* `authorize`: EthLib's EIP-7702 `delegate`, only after `authorityAccepts` returned `true`.
* `setCodeFrom`: AS's top-level `commitPending` of pending hashes recorded by `SETCODEFROM`.

Reverts are the `revert` constructor of `Reachable`. -/
inductive LegalStep (fork : Fork) : TransactionState → TransactionState → Prop
  | frame {s s' : TransactionState} :
      (∀ b, (s'.getAccount b).codeHash = (s.getAccount b).codeHash) →
      CodeStoreKept s s' → CreatedKept s s' → LegalStep fork s s'
  | create {s s' : TransactionState} (c : Address) :
      (s.getAccount c).codeHash = EMPTY_CODE_HASH →
      (∀ b, b ≠ c → s'.getAccount b = s.getAccount b) →
      CodeStoreKept s s' →
      (∀ b, b ∈ s'.createdAccounts → b ∈ s.createdAccounts ∨ b = c) → LegalStep fork s s'
  | destroyCreated {s s' : TransactionState} (c : Address) :
      c ∈ s.createdAccounts →
      (∀ b, b ≠ c → s'.getAccount b = s.getAccount b) →
      CodeStoreKept s s' → CreatedKept s s' → LegalStep fork s s'
  | authorize {s s' : TransactionState} (a : Address) (auth : Authorization) (refund : Nat) :
      authorityAccepts s a auth = .ok true →
      delegate fork s a auth = .ok (s', refund) →
      CodeStoreKept s s' → LegalStep fork s s'
  | setCodeFrom {s s' : TransactionState} (p : Pending) :
      (∀ (a : Address) (h : Hash32), p[a]? = some h → ValidPendingHash s h) →
      commitPending (fork := fork) s p = .ok (s', ∅) → LegalStep fork s s'

/-- The states reachable from `c`: legal steps, and reverts to an earlier snapshot that keep
the reads of the reverted run (EthLib `TransactionState.withReadsOf`). -/
inductive Reachable (fork : Fork) (c : TransactionState) : TransactionState → Prop
  | refl : Reachable fork c c
  | step {s s' : TransactionState} : Reachable fork c s → LegalStep fork s s' → Reachable fork c s'
  | revert {snap s : TransactionState} :
      Reachable fork c snap → Reachable fork c s → Reachable fork c (snap.withReadsOf s)

/-- `ReachableFuture`, instantiated. -/
def ReachableFuture (fork : Fork) (committed future : TransactionState) : Prop :=
  Reachable fork committed future

/-- `CommittedMigration`, instantiated: from a state where the account was an EIP-7702
delegated EOA not created in the transaction, a top-level `commitPending` of valid pending
hashes, one of them for the account, produced `committed`. -/
def CommittedMigration (fork : Fork) (account : Address) (committed : TransactionState) : Prop :=
  ∃ (s0 : TransactionState) (p : Pending) (h : Hash32),
    p[account]? = some h ∧
    (∀ (b : Address) (k : Hash32), p[b]? = some k → ValidPendingHash s0 k) ∧
    commitPending (fork := fork) s0 p = .ok (committed, ∅) ∧
    account ∉ s0.createdAccounts ∧
    ∃ code, s0.getCode (s0.getAccount account).codeHash = .ok code ∧ isValidDelegation code = true

/-! ## Lemmas -/

variable {fork : Fork}

theorem isValidDelegation_of_regular (code : ByteArray) (h : isRegularCode code = true) :
    isValidDelegation code = false := by
  unfold isRegularCode at h
  unfold isValidDelegation
  rw [Bool.eq_false_iff]
  intro hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hsz, heq⟩ := hv
  have h0 := congrArg (fun b : ByteArray => b.data[0]?) heq
  simp [DELEGATION_MARKER, ByteArray.data_extract, DELEGATION_SIZE] at h0 h hsz
  simp_all

theorem rnc_codeHash_ne (s : TransactionState) (a : Address) (h : RegularNonemptyCode s a) :
    (s.getAccount a).codeHash ≠ EMPTY_CODE_HASH := by
  obtain ⟨code, hc, hpos, -⟩ := h
  intro he
  rw [he] at hc
  unfold TransactionState.getCode at hc
  simp only [ite_true] at hc
  cases hc
  simp at hpos

theorem rnc_transfer (s s' : TransactionState) (a : Address)
    (hcode : (s'.getAccount a).codeHash = (s.getAccount a).codeHash)
    (hk : CodeStoreKept s s') (h : RegularNonemptyCode s a) : RegularNonemptyCode s' a := by
  obtain ⟨code, hc, hpos, hd⟩ := h
  exact ⟨code, by rw [hcode]; exact hk _ _ hc, hpos, hd⟩

/-- EIP-7702 authorization rejection. -/
theorem authorityAccepts_ne_true (s : TransactionState) (a : Address)
    (h : RegularNonemptyCode s a) (auth : Authorization) : authorityAccepts s a auth ≠ .ok true := by
  obtain ⟨code, hc, hpos, hd⟩ := h
  unfold authorityAccepts
  simp only [hc, hd, bind, Except.bind, pure, Except.pure]
  intro he
  simp at he
  obtain ⟨rfl, -⟩ := he
  simp at hpos

theorem checkSender_rejects (fork : Fork) (state : TransactionState) (sender : Address)
    (tx : Transaction) (sk : Bool) (code : ByteArray)
    (hc : state.getCode (state.getAccount sender).codeHash = .ok code)
    (hne : (state.getAccount sender).codeHash ≠ EMPTY_CODE_HASH)
    (hd : isValidDelegation code = false) :
    checkSender fork state sender tx true sk ≠ .ok () := by
  intro h
  unfold checkSender at h
  simp only [hc, hd, failIf, bind, Except.bind, pure, Except.pure, Except.mapError] at h
  repeat' split at h
  all_goals simp_all

theorem checkInclusion_checkSender {fork : Fork} (chainId : UInt64) (env : BlockEnvironment fork)
    (used : BlockGas) (state : TransactionState) (tx : Transaction) (inc : Included)
    (h : checkInclusion chainId env used state tx = .ok inc) :
    ∃ sk, checkSender fork state inc.sender tx true sk = .ok () := by
  unfold checkInclusion at h
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none] at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact ⟨_, by assumption⟩

/-- EIP-3607 sender rejection, through EthLib's whole `checkInclusion`. -/
theorem noIncluded_of_rnc (s : TransactionState) (a : Address) (h : RegularNonemptyCode s a) :
    NoIncludedTransactionFrom s a := by
  intro fork chainId env used tx inc hinc heq
  obtain ⟨sk, hs⟩ := checkInclusion_checkSender chainId env used s tx inc hinc
  have hne := rnc_codeHash_ne s a h
  obtain ⟨code, hc, -, hd⟩ := h
  subst heq
  exact checkSender_rejects fork s inc.sender tx sk code hc hne hd hs

theorem modifyState_frame (tx tx' : TransactionState) (a : Address)
    (f : Account → Except StateError Account) (hw : tx.modifyState fork a f = .ok tx') :
    (∀ b, b ≠ a → tx'.getAccount b = tx.getAccount b) ∧
    tx'.createdAccounts = tx.createdAccounts ∧ (∀ h, tx'.getCode h = tx.getCode h) := by
  unfold TransactionState.modifyState at hw
  simp only [bind, Except.bind, pure, Except.pure] at hw
  repeat' split at hw
  all_goals (try cases hw)
  all_goals first
    | exact ⟨fun b hb => by
        rw [getAccount_destroyAccount, if_neg (Ne.symm hb), getAccount_setAccount,
          if_neg (Ne.symm hb)]; rfl, rfl, fun _ => rfl⟩
    | exact ⟨fun b hb => by rw [getAccount_setAccount, if_neg (Ne.symm hb)]; rfl, rfl,
        fun _ => rfl⟩

theorem setCode_frame (tx tx' : TransactionState) (a : Address) (code : ByteArray)
    (hw : tx.setCode fork a code = .ok tx') :
    (∀ b, b ≠ a → tx'.getAccount b = tx.getAccount b) ∧ tx'.createdAccounts = tx.createdAccounts := by
  unfold TransactionState.setCode at hw
  dsimp only at hw
  obtain ⟨h1, h2, -⟩ := modifyState_frame _ _ _ _ hw
  refine ⟨fun b hb => (h1 b hb).trans ?_, h2.trans ?_⟩ <;> split <;> rfl

theorem delegate_frame (tx tx' : TransactionState) (a : Address) (auth : Authorization) (r : Nat)
    (hd : delegate fork tx a auth = .ok (tx', r)) :
    (∀ b, b ≠ a → tx'.getAccount b = tx.getAccount b) ∧ tx'.createdAccounts = tx.createdAccounts := by
  unfold delegate at hd
  simp only [bind, Except.bind, pure, Except.pure] at hd
  split at hd
  · cases hd
  · rename_i t1 h1
    split at hd
    · cases hd
    · rename_i t2 h2
      cases hd
      obtain ⟨a1, c1⟩ := setCode_frame _ _ _ _ h1
      unfold TransactionState.incrementNonce at h2
      obtain ⟨a2, c2, -⟩ := modifyState_frame _ _ _ _ h2
      exact ⟨fun b hb => (a2 b hb).trans (a1 b hb), c2.trans c1⟩

theorem foldWrite_keeps : ∀ (l : List (Address × Hash32)) (tx tx' : TransactionState),
    l.foldlM (fun tx (b : Address × Hash32) => writeCodeHash (fork := fork) tx b.1 b.2) tx
      = .ok tx' →
    tx'.createdAccounts = tx.createdAccounts ∧ ∀ h, tx'.getCode h = tx.getCode h
  | [], tx, tx', hf => by cases hf; exact ⟨rfl, fun _ => rfl⟩
  | (a, h) :: rest, tx, tx', hf => by
    simp only [List.foldlM_cons, bind, Except.bind] at hf
    split at hf
    · cases hf
    · rename_i t1 h1
      unfold writeCodeHash at h1
      obtain ⟨-, c1, g1⟩ := modifyState_frame _ _ _ _ h1
      obtain ⟨c2, g2⟩ := foldWrite_keeps rest t1 tx' hf
      exact ⟨c2.trans c1, fun k => (g2 k).trans (g1 k)⟩

theorem commitPending_keeps (tx tx' : TransactionState) (p p' : Pending)
    (hc : commitPending (fork := fork) tx p = .ok (tx', p')) :
    tx'.createdAccounts = tx.createdAccounts ∧ (∀ h, tx'.getCode h = tx.getCode h) ∧
    (∀ a, p[a]? = none → tx'.getAccount a = tx.getAccount a) := by
  unfold commitPending at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  · rename_i t1 h1
    cases hc
    rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList] at h1
    obtain ⟨c, g⟩ := foldWrite_keeps _ _ _ h1
    refine ⟨c, g, fun a ha =>
      (foldWrite_spec _ _ _ Std.ExtTreeMap.distinct_keys_toList h1).2 a (fun k hm => ?_)⟩
    have := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm
    rw [ha] at this
    cases this

/-- The invariant: regular non-empty code, and not created in the current transaction. -/
def RetiredInv (a : Address) (s : TransactionState) : Prop :=
  RegularNonemptyCode s a ∧ a ∉ s.createdAccounts

theorem commit_inv (s s' : TransactionState) (p : Pending) (a : Address)
    (hvalid : ∀ (b : Address) (k : Hash32), p[b]? = some k → ValidPendingHash s k)
    (hc : commitPending (fork := fork) s p = .ok (s', ∅)) (hcr : a ∉ s.createdAccounts)
    (hor : (∃ k, p[a]? = some k) ∨ RegularNonemptyCode s a) : RetiredInv a s' := by
  obtain ⟨c1, g1, u1⟩ := commitPending_keeps _ _ _ _ hc
  have hk : CodeStoreKept s s' := fun h c e => by rw [g1]; exact e
  refine ⟨?_, by rw [c1]; exact hcr⟩
  cases hpa : p[a]? with
  | some k =>
    obtain ⟨code, hcode, hpos, hreg⟩ := hvalid a k hpa
    have e := (commitPending_spec (fork := fork) s s' p ∅ hc).2 a k hpa
    exact ⟨code, by rw [e]; exact hk _ _ hcode, hpos, isValidDelegation_of_regular code hreg⟩
  | none =>
    rcases hor with ⟨k, hk'⟩ | hr
    · rw [hpa] at hk'; cases hk'
    · exact rnc_transfer s s' a (by rw [u1 a hpa]) hk hr

/-- Regular-code preservation by one legal step. -/
theorem legalStep_inv (s s' : TransactionState) (a : Address) (hs : LegalStep fork s s')
    (hi : RetiredInv a s) : RetiredInv a s' := by
  obtain ⟨hr, hcr⟩ := hi
  cases hs with
  | frame hcode hk hc => exact ⟨rnc_transfer s s' a (hcode a) hk hr, fun hm => hcr (hc a hm)⟩
  | create c hempty hacc hk hc =>
    have hne : a ≠ c := by
      rintro rfl; exact rnc_codeHash_ne s a hr hempty
    refine ⟨rnc_transfer s s' a (by rw [hacc a hne]) hk hr, fun hm => ?_⟩
    rcases hc a hm with h | h
    · exact hcr h
    · exact hne h
  | destroyCreated c hcin hacc hk hc =>
    have hne : a ≠ c := by
      rintro rfl; exact hcr hcin
    exact ⟨rnc_transfer s s' a (by rw [hacc a hne]) hk hr, fun hm => hcr (hc a hm)⟩
  | authorize a' auth r hacc hdel hk =>
    have hne : a ≠ a' := by
      rintro rfl; exact authorityAccepts_ne_true s a hr auth hacc
    obtain ⟨h1, h2⟩ := delegate_frame _ _ _ _ _ hdel
    exact ⟨rnc_transfer s s' a (by rw [h1 a hne]) hk hr, by rw [h2]; exact hcr⟩
  | setCodeFrom p hvalid hcommit =>
    exact commit_inv s s' p a hvalid hcommit hcr (Or.inr hr)

theorem reachable_inv (c f : TransactionState) (a : Address) (hr : Reachable fork c f)
    (hc : RetiredInv a c) : RetiredInv a f := by
  induction hr with
  | refl => exact hc
  | step _ hs ih => exact legalStep_inv _ _ a hs ih
  | revert _ _ ihsnap _ => exact ihsnap

/-! ## The target -/

/-- `EipAccountSpecs.ecdsa_retirement_irreversible`, with `CommittedMigration` and
`ReachableFuture` instantiated by the AS commit semantics and `LegalStep`/`Reachable`. -/
theorem ecdsa_retirement_irreversible (fork : Fork) :
    ecdsa_retirement_irreversible_statement (CommittedMigration fork) (ReachableFuture fork) := by
  intro a c f hm hf
  obtain ⟨s0, p, h, hpa, hvalid, hcommit, hcr, -⟩ := hm
  have hi := reachable_inv c f a hf (commit_inv s0 c p a hvalid hcommit hcr (Or.inl ⟨h, hpa⟩))
  exact ⟨hi.1, noIncluded_of_rnc f a hi.1, authorityAccepts_ne_true f a hi.1⟩

end EipAccountSpecs

/-! ## Checks -/

#check @EipAccountSpecs.ecdsa_retirement_irreversible
#check @EipAccountSpecs.legalStep_inv
#check @EipAccountSpecs.noIncluded_of_rnc
#check @EipAccountSpecs.authorityAccepts_ne_true
#print axioms EipAccountSpecs.ecdsa_retirement_irreversible_statement
#print axioms EipAccountSpecs.isValidDelegation_of_regular
#print axioms EipAccountSpecs.authorityAccepts_ne_true
#print axioms EipAccountSpecs.checkSender_rejects
#print axioms EipAccountSpecs.checkInclusion_checkSender
#print axioms EipAccountSpecs.noIncluded_of_rnc
#print axioms EipAccountSpecs.modifyState_frame
#print axioms EipAccountSpecs.delegate_frame
#print axioms EipAccountSpecs.commitPending_keeps
#print axioms EipAccountSpecs.commit_inv
#print axioms EipAccountSpecs.legalStep_inv
#print axioms EipAccountSpecs.reachable_inv
#print axioms EipAccountSpecs.ecdsa_retirement_irreversible
