/- Inspect the selected theorem and its three conjuncts as elaborated by the kernel-checked module. -/
import SphincsVerifierConformance

-- The selected theorem has exactly the brief's statement.
example : VA.RoleSeparation ∧ VA.CodecAgreement ∧ VA.VerifyAgreement := VA.result
#check @VA.result
-- (a) role separation, its roles and their domains.
#print VA.RoleSeparation
#print VA.VerifyRole
#print VA.VerifyRole.HasInput
-- (b) codec agreement: inverse, 7,740 bytes, field boundaries.
#print VA.CodecAgreement
-- (c) verifier agreement: per-exit (calls, permutations).
#print VA.VerifyAgreement
#print VA.exitCost
#print VA.Exit
-- Each conjunct, separately.
#print axioms VA.roleSeparation
#print axioms VA.codecAgreement
#print axioms VA.verifyAgreement
-- Concrete values of the bounded outputs.
#eval VA.exitCost .bottomCodeword
#eval VA.exitCost .middleCodeword
#eval VA.exitCost .topCodeword
#eval VA.exitCost .complete
