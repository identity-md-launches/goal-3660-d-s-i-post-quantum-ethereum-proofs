/- Second-holder axiom audit: every declaration of the module `SphincsVerifierConformance`,
   classified by kind, with `#print axioms` for every theorem. Fails on any axiom outside
   propext, Classical.choice, Quot.sound, on any `axiom`/`opaque` declaration, and on sorryAx. -/
import Lean
import SphincsVerifierConformance

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `SphincsVerifierConformance
    | throwError "module SphincsVerifierConformance not loaded"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx && !n.isInternal then names := names.push n
  names := names.qsort (fun a b => a.toString < b.toString)
  let mut counts : Std.HashMap String Nat := {}
  let mut bad : Array String := #[]
  for n in names do
    let some ci := env.find? n | continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .axiomInfo _ => "AXIOM"
      | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOT"
    counts := counts.insert kind (counts.getD kind 0 + 1)
    if kind == "AXIOM" || kind == "OPAQUE" || kind == "QUOT" then
      bad := bad.push s!"{n}: forbidden declaration kind {kind}"
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless allowed.contains a do bad := bad.push s!"{n}: axiom {a}"
    if kind == "theorem" then
      logInfo m!"theorem {n}"
      elabCommand (← `(#print axioms $(mkIdent n)))
  for (k, c) in counts.toList.toArray.qsort (fun a b => a.1 < b.1) do
    logInfo m!"declarations of kind {k}: {c}"
  unless bad.isEmpty do
    throwError m!"axiom audit failed:\n{String.intercalate "\n" bad.toList}"
  logInfo m!"axiom audit passed for {names.size} declarations"
