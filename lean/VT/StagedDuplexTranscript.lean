import Statement.Verifier.Lib

/-! A concrete staged interpreter for the transcript operations in a WHIR level. -/
namespace VT

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

inductive Op where
  | read
  | sample
  | grind (bits : ℕ)
  | commit (height width : ℕ)
  deriving Repr, DecidableEq

def stage (π : KeccakState → KeccakState) (op : Op) (s : VerifierProgramState) :
    Option VerifierProgramState :=
  match op with
  | .read =>
    match s.stream, s.sponge.ground with
    | x :: xs, none =>
      let sp := Id.run (absorb (m := Id) π s.sponge x dsObserve)
      some ⟨sp, xs, s.openings, s.roots⟩
    | _, _ => none
  | .sample =>
    let (_, sp) := Id.run (squeeze (m := Id) π s.sponge)
    some ⟨sp, s.stream, s.openings, s.roots⟩
  | .grind bits =>
    if bits = 0 then some s else
    match s.stream, s.sponge.ground with
    | nonce :: xs, none =>
      let (pow, sp) := Id.run (absorbNonce (m := Id) π s.sponge nonce)
      if powOk bits pow then some ⟨sp, xs, s.openings, s.roots⟩ else none
    | _, _ => none
  | .commit height width =>
    match s.stream, s.sponge.ground with
    | left :: right :: xs, none =>
      let sp₁ := Id.run (absorb (m := Id) π s.sponge left dsObserve)
      let sp₂ := Id.run (absorb (m := Id) π sp₁ right dsObserve)
      let root := digestFromHalves (left, right)
      some ⟨sp₂, xs, s.openings, s.roots ++ [(root, height, width)]⟩
    | _, _ => none

def staged (π : KeccakState → KeccakState) : List Op → VerifierProgramState →
    Option VerifierProgramState
  | [], s => some s
  | op :: ops, s => (stage π op s).bind (staged π ops)

def emptySponge : Sponge := ⟨default, [], none⟩
def stateWith (sp : Sponge) (stream : List E) : VerifierProgramState :=
  ⟨sp, stream, [], []⟩
def identityPerm (s : KeccakState) : KeccakState := s
def failingPowPerm (_ : KeccakState) : KeccakState :=
  Vector.ofFn fun i : Fin 25 => if i.val = 2 then 1 else 0

def fourPending : Sponge := ⟨default, List.replicate 4 (0, dsObserve), none⟩
def afterFourRead : Option VerifierProgramState :=
  staged identityPerm [.read] (stateWith fourPending [0])
def afterFourReadSample : Option VerifierProgramState :=
  staged identityPerm [.read, .sample] (stateWith fourPending [0])

def failedPowRejected : Bool :=
  match stage failingPowPerm (.grind 1) (stateWith emptySponge [0]) with
  | none => true
  | some _ => false

def cachedChallengeReturned : Bool :=
  match stage identityPerm .sample (stateWith ⟨default, [], some 0⟩ [0]) with
  | some s => s.sponge.ground = none ∧ s.stream = [0]
  | none => false

def truncatedReadRejected : Bool :=
  match stage identityPerm .read (stateWith emptySponge []) with
  | none => true
  | some _ => false

def truncatedGrindRejected : Bool :=
  match stage identityPerm (.grind 1) (stateWith emptySponge []) with
  | none => true
  | some _ => false

def truncatedCommitRejected : Bool :=
  match stage identityPerm (.commit 2 3) (stateWith emptySponge [0]) with
  | none => true
  | some _ => false

example : failedPowRejected = true := by decide
example : cachedChallengeReturned = true := by decide
example : truncatedReadRejected = true := by decide
example : truncatedGrindRejected = true := by decide
example : truncatedCommitRejected = true := by decide
example : afterFourRead.map (fun s => s.sponge.pending.length) = some 1 := by decide
example : afterFourReadSample.map (fun s => s.sponge.pending.length) = some 0 := by decide

theorem regressionVectors :
    failedPowRejected = true ∧ cachedChallengeReturned = true ∧
      truncatedReadRejected = true ∧ truncatedGrindRejected = true ∧
      truncatedCommitRejected = true ∧
      afterFourRead.map (fun s => s.sponge.pending.length) = some 1 ∧
      afterFourReadSample.map (fun s => s.sponge.pending.length) = some 0 := by
  decide

#print axioms regressionVectors

end VT
