import SetCodeFromSemantics

/-! Replay fixtures for AS (EIP-8298 `SETCODEFROM`), each derived from the proved theorem
`EipAccountSpecs.setCodeFrom_frame_invariants` or computed on a concrete frame. -/

open EipAccountSpecs EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State

namespace ASFixtures

/-- Nesting: a grandchild that reverts inside a child that succeeds hands the parent the child's
entry map; a child that halts hands the parent its own entry map. -/
theorem nesting (p0 p1 : Pending) (e e' : XError) :
    pendingAfterChild p0 (.ok (pendingAfterChild p1 (.error e))) = p1 ∧
    pendingAfterChild p0 (.error e') = p0 := by
  obtain ⟨-, -, -, -, -, h4, h4', -⟩ := setCodeFrom_frame_invariants.1 Fork.frontier Nat (fun _ => false)
  exact ⟨by rw [h4, h4'], h4 _ _⟩

/-- Equal hash: recording the hash already pending leaves the pending map's entry unchanged. -/
theorem equalHash (p : Pending) (a : Address) (h : Hash32) (hp : p[a]? = some h) :
    (p.insert a h)[a]? = p[a]? := by
  rw [Std.ExtTreeMap.getElem?_insert_self, hp]

/-- Invalid source: the step pushes 0 and leaves the pending hashes unchanged. -/
theorem invalidSource (fork : Fork) (isSystem : Address → Bool) (x y : XFrame fork Nat) (w : U256)
    (hstep : setCodeFromStep isSystem x = .ok y) (hw : x.evm.stack.pop.toOption.map Prod.fst = some w)
    (hv : validSource x.evm.state (toAddressMasked w) = false) :
    y.pending = x.pending ∧ y.evm.stack.pop.toOption.map Prod.fst = some 0 := by
  obtain ⟨-, -, -, -, h3, -⟩ := setCodeFrom_frame_invariants.1 fork Nat isSystem
  exact ((h3 x y hstep).2 w hw).2 hv

/-- Mismatched hash: a frame whose loaded code hash is not the account's own halts. -/
theorem mismatchedHash (fork : Fork) (isSystem : Address → Bool) (x : XFrame fork Nat)
    (hs : x.evm.message.isStatic = false) (hsys : isSystem x.evm.message.currentTarget = false)
    (h : executesOwnCode x = false) : setCodeFromStep isSystem x = .error .notOwnCode := by
  obtain ⟨-, -, h1c, -⟩ := setCodeFrom_frame_invariants.1 fork Nat isSystem
  exact h1c x hs hsys h

/-- DELEGATECALL same hash, concrete: account `toAddressMasked 5` under a frame shaped like
DELEGATECALL records a pending hash (EIP-8298 L61). -/
theorem delegatecallSameHash :
    ∃ x y : XFrame Fork.frontier Nat,
      x.evm.message.currentTarget = toAddressMasked 5 ∧ x.evm.message.isCallCode = false ∧
      x.evm.message.shouldTransferValue = false ∧
      setCodeFromStep (fun _ => false) x = .ok y ∧
      y.pending[toAddressMasked 5]? ≠ x.pending[toAddressMasked 5]? := by
  obtain ⟨x, y, h1, -, h3, h4, -, h6, h7⟩ :=
    setCodeFrom_frame_invariants.2 Fork.frontier (fun _ => false) (toAddressMasked 5) rfl
  exact ⟨x, y, h1, h3, h4, h6, h7⟩

/-- CREATE / CREATE2 return (both end in `finishCreation`): adopted hash and non-empty return
halts exceptionally; adopted hash and empty return installs the hash. -/
theorem createReturn (ir : TransactionState → ByteArray → Except XError TransactionState)
    (tx tx' : TransactionState) (p p' : Pending) (c : Address) (h : Hash32) (out : ByteArray)
    (hp : p[c]? = some h) :
    (out.size ≠ 0 → finishCreation (fork := Fork.frontier) ir tx p c out = .error .adoptedAndReturned) ∧
    (finishCreation (fork := Fork.frontier) ir tx p c ByteArray.empty = .ok (tx', p') →
      (tx'.getAccount c).codeHash = h ∧ p'[c]? = none) := by
  obtain ⟨-, -, -, -, -, -, -, -, h6a, h6b⟩ :=
    setCodeFrom_frame_invariants.1 Fork.frontier Nat (fun _ => false)
  exact ⟨fun ho => h6a ir tx p c out h hp ho, fun hf => h6b ir tx tx' p p' c h hp hf⟩

end ASFixtures

#check @EipAccountSpecs.setCodeFrom_frame_invariants
#check @EipAccountSpecs.setCodeFromStep_withCallKind
#check @EipAccountSpecs.setCodeFromStep_record
#check @EipAccountSpecs.delegatecall_sameHash_witness
#print axioms EipAccountSpecs.setCodeFrom_frame_invariants
#print axioms ASFixtures.nesting
#print axioms ASFixtures.equalHash
#print axioms ASFixtures.invalidSource
#print axioms ASFixtures.mismatchedHash
#print axioms ASFixtures.delegatecallSameHash
#print axioms ASFixtures.createReturn
