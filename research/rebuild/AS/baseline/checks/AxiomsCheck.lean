/-
Round-4 baseline fixture for lean/AS/SetCodeFromSemantics.lean at trunk
de429538e1683e38b16eb1fead32632aac32bc0d. It imports the UNCHANGED compiled file and only
inspects it: `#check` the type definitions and the statement, `#print axioms` every accepted
lemma (including those the file itself does not print), and report whether the board's target
theorem `EipAccountSpecs.setCodeFrom_frame_invariants` exists. It proves nothing new.
-/
import SetCodeFromSemantics

open Lean in
/-- Prints a marker for whether a declaration is present in the environment. -/
elab "#replay_presence " id:ident : command => do
  let env ← getEnv
  let n := id.getId
  if env.contains n then
    logInfo m!"AS_TARGET_THEOREM_PRESENT {n}"
  else
    logInfo m!"AS_TARGET_THEOREM_ABSENT {n}"

-- Type definitions (data, not proofs)
#check @EipAccountSpecs.Pending
#check @EipAccountSpecs.XFrame
#check @EipAccountSpecs.XError
-- Model definitions (the extension functions the statement is about)
#check @EipAccountSpecs.setCodeFromStep
#check @EipAccountSpecs.pendingAfterChild
#check @EipAccountSpecs.commitPending
#check @EipAccountSpecs.finishCreation
#check @EipAccountSpecs.withCallKind
-- The board statement as a Prop (a definition, not a proof)
#check (EipAccountSpecs.setCodeFrom_frame_invariants_statement : Prop)
#print axioms EipAccountSpecs.setCodeFrom_frame_invariants_statement

-- Guard lemmas (conjunct 1)
#print axioms EipAccountSpecs.setCodeFromStep_static
#print axioms EipAccountSpecs.setCodeFromStep_system
#print axioms EipAccountSpecs.setCodeFromStep_notOwnCode
-- Rollback lemmas (conjunct 4)
#print axioms EipAccountSpecs.pendingAfterChild_error
#print axioms EipAccountSpecs.pendingAfterChild_ok
-- Creation (conjuncts 6a, 6b)
#print axioms EipAccountSpecs.finishCreation_adoptedAndReturned
#print axioms EipAccountSpecs.finishCreation_empty
-- Commit (conjunct 5) and its state lemmas
#print axioms EipAccountSpecs.getAccount_setAccount
#print axioms EipAccountSpecs.getAccount_recordAccountRead
#print axioms EipAccountSpecs.getAccount_destroyAccount
#print axioms EipAccountSpecs.writeCodeHash_spec
#print axioms EipAccountSpecs.foldWrite_spec
#print axioms EipAccountSpecs.commitPending_spec

-- The board's target theorem (expected ABSENT at this trunk: status partial)
#replay_presence EipAccountSpecs.setCodeFrom_frame_invariants
