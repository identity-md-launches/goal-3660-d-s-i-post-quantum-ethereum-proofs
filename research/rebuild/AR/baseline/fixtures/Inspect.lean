import IrreversibleEcdsaRetirement
open Lean Elab Command

/-! Replay fixture (not part of the accepted source): prints and classifies the
declarations of `lean/AR/IrreversibleEcdsaRetirement.lean` at de429538. -/

#print EipAccountSpecs.RegularNonemptyCode
#print EipAccountSpecs.NoIncludedTransactionFrom
#print EipAccountSpecs.NoAcceptedAuthorizationBy
#print EipAccountSpecs.ecdsa_retirement_irreversible_statement
#check @EipAccountSpecs.ecdsa_retirement_irreversible_statement

run_cmd do
  let env ← getEnv
  let names := [``EipAccountSpecs.RegularNonemptyCode, ``EipAccountSpecs.NoIncludedTransactionFrom,
    ``EipAccountSpecs.NoAcceptedAuthorizationBy, ``EipAccountSpecs.ecdsa_retirement_irreversible_statement,
    Name.mkStr `EipAccountSpecs "ecdsa_retirement_irreversible"]
  for n in names do
    let kind := match env.find? n with
      | some (.defnInfo _) => "def"
      | some (.thmInfo _) => "theorem"
      | some (.axiomInfo _) => "AXIOM"
      | some _ => "other"
      | none => "ABSENT"
    logInfo m!"CLASSIFY {n}: {kind}"
  -- every declaration of the module, to show there are no supporting lemmas
  let mut cnt : Nat := 0
  for (n, _) in env.constants.fold (fun acc n c => (n, c) :: acc) [] do
    if (`EipAccountSpecs).isPrefixOf n then
      cnt := cnt + 1
      logInfo m!"DECL {n}"
  logInfo m!"NUMDECLS {toString cnt}"

#print axioms EipAccountSpecs.ecdsa_retirement_irreversible_statement
