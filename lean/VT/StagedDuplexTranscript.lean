import Statement.Verifier.Transcript
import Statement.LeanVmVerifier

/-!
# VT.refines (VE-4, first half) -- checked piece of a PARTIAL VT result

Against leanVM d3228718 (`Statement.Verifier.Transcript`): the logged `VerifierProgram.run` of the
non-final WHIR level through its out-of-domain read equals a staged interpreter. The qualified
splice half is `QualifiedSplice.lean` (Mathlib-only; it cannot share a file with the full leanVM
import because the artifacts' `simp [normalize]` needs the narrow Mathlib import set).
-/
/-! ## VT.refines: the logged `run` equals a staged interpreter for one non-final WHIR level

`run` of `LeanVM.Protocol.Compile` is monadic in the permutation `π`; here `m` is any lawful
monad, so the statement covers the pure run (`m = Id`) and every logged run (a writer monad that
records the permutation inputs).  The staged interpreter `oodLevelS` executes the level through its
out-of-domain read as five state-transformer stages, each the `run` clause of one operation,
with the real `absorb`, `absorbNonce`, `powOk` and the verifier's input failures. -/
namespace VT

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

section Staged

variable {m : Type → Type} [Monad m] [LawfulMonad m]

abbrev St := VerifierProgramState

/-- A staged step: a state transformer that may reject. -/
abbrev SM (m : Type → Type) (α : Type) : Type := St → m (Option (α × St))

def SM.ret (a : α) : SM m α := fun s => pure (some (a, s))

def SM.bind (f : SM m α) (g : α → SM m β) : SM m β := fun s => do
  match ← f s with
  | none => pure none
  | some (a, s') => g a s'

theorem SM.bind_assoc (f : SM m α) (g : α → SM m β) (h : β → SM m γ) :
    SM.bind (SM.bind f g) h = SM.bind f (fun a => SM.bind (g a) h) := by
  funext s
  simp only [SM.bind, LawfulMonad.bind_assoc]
  refine congrArg (fun F => f s >>= F) (funext fun r => ?_)
  cases r with
  | none => simp
  | some p => rfl

variable (π : KeccakState → m KeccakState)

/-- Read the next prover scalar: absorbed with `dsObserve`; rejects on an empty stream or while a
ground challenge waits. -/
def readS : SM m E := fun s =>
  match s.stream, s.sponge.ground with
  | x :: xs, none => do
    let sp ← absorb π s.sponge x dsObserve
    pure (some (x, { s with sponge := sp, stream := xs }))
  | _, _ => pure none

def sampleS : SM m E := fun s => do
  let (c, sp) ← squeeze π s.sponge
  pure (some (c, { s with sponge := sp }))

/-- A proof of work of `bits ≥ 1` bits: the nonce read unobserved, `absorbNonce`, `powOk`. -/
def grindS (bits : ℕ) : SM m Unit := fun s =>
  match s.stream, s.sponge.ground with
  | n :: xs, none => do
    let (pow, sp) ← absorbNonce π s.sponge n
    if powOk bits pow then pure (some ((), { s with sponge := sp, stream := xs })) else pure none
  | _, _ => pure none

/-- A grind of zero bits is no step at all. -/
def grindStage (bits : ℕ) : SM m Unit := if bits = 0 then SM.ret () else grindS π bits

def commitS (height width : ℕ) : SM m Unit := fun s =>
  match s.stream, s.sponge.ground with
  | x0 :: x1 :: xs, none => do
    let sp ← absorb π s.sponge x0 dsObserve
    let sp ← absorb π sp x1 dsObserve
    let root := digestFromHalves (x0, x1)
    pure (some ((), { s with sponge := sp, stream := xs, roots := s.roots ++ [(root, height, width)] }))
  | _, _ => pure none

def readsS : ℕ → SM m (List E)
  | 0 => SM.ret []
  | n + 1 => SM.bind (readS π) fun x => SM.bind (readsS n) fun xs => SM.ret (x :: xs)

def samplesS : ℕ → SM m (List E)
  | 0 => SM.ret []
  | n + 1 => SM.bind (sampleS π) fun x => SM.bind (samplesS n) fun xs => SM.ret (x :: xs)

/-- `p` is realized by the stage `st`: running `p` then any continuation is the stage then the
continuation's run. -/
def Realizes {α : Type} (p : VerifierProgram α) (st : SM m α) : Prop :=
  ∀ {β : Type} (k : α → VerifierProgram β) (s : St),
    run π (VerifierProgram.bind p k) s = SM.bind st (fun a => run π (k a)) s

theorem vp_bind_assoc {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (g : β → VerifierProgram γ) :
    VerifierProgram.bind (VerifierProgram.bind p f) g =
      VerifierProgram.bind p (fun a => VerifierProgram.bind (f a) g) := by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [VerifierProgram.bind, ih]
  | sample k ih => simp only [VerifierProgram.bind, ih]
  | grind b k ih => simp only [VerifierProgram.bind, ih]
  | commit h w k ih => simp only [VerifierProgram.bind, ih]
  | query i ps k ih => simp only [VerifierProgram.bind, ih]

theorem realizes_ret {α : Type} (a : α) : Realizes π (VerifierProgram.ret a) (SM.ret a) := by
  intro β k s
  simp [VerifierProgram.bind, SM.bind, SM.ret]

theorem realizes_bind {α β : Type} {p : VerifierProgram α} {st : SM m α}
    {f : α → VerifierProgram β} {g : α → SM m β}
    (hp : Realizes π p st) (hf : ∀ a, Realizes π (f a) (g a)) :
    Realizes π (VerifierProgram.bind p f) (SM.bind st g) := by
  intro γ k s
  rw [vp_bind_assoc, hp, SM.bind_assoc]
  have : (fun a => run π (VerifierProgram.bind (f a) k)) =
      fun a => SM.bind (g a) (fun b => run π (k b)) := by
    funext a s'
    exact hf a k s'
  rw [this]

theorem realizes_read : Realizes π VerifierProgram.readScalar (readS π) := by
  intro β k s
  unfold readS SM.bind
  simp only [VerifierProgram.readScalar, VerifierProgram.bind, run]
  rcases hs : s.stream with _ | ⟨x, xs⟩ <;> rcases hg : s.sponge.ground with _ | c <;>
    simp [hs, hg]

theorem realizes_sample : Realizes π VerifierProgram.sampleChallenge (sampleS π) := by
  intro β k s
  unfold sampleS SM.bind
  simp [VerifierProgram.sampleChallenge, VerifierProgram.bind, run]

/-- The `grind` program of `grindProofOfWork` for `bits ≠ 0`. -/
abbrev grind' (bits : ℕ) : VerifierProgram Unit := VerifierProgram.grind bits (VerifierProgram.ret ())

theorem realizes_grind_pos (bits : ℕ) :
    Realizes π (grind' bits) (grindS π bits) := by
  intro β k s
  unfold grindS SM.bind
  simp only [grind', VerifierProgram.bind, run]
  rcases hs : s.stream with _ | ⟨n, xs⟩ <;> rcases hg : s.sponge.ground with _ | c <;>
    simp [hs, hg]
  refine congrArg (fun F => absorbNonce π s.sponge n >>= F) (funext fun x => ?_)
  by_cases h : powOk bits x.1 = true <;> simp [h]

theorem realizes_grind (bits : ℕ) :
    Realizes π (VerifierProgram.grindProofOfWork bits) (grindStage π bits) := by
  by_cases hb : bits = 0
  · subst hb
    simpa [VerifierProgram.grindProofOfWork, grindStage] using realizes_ret π ()
  · simpa [VerifierProgram.grindProofOfWork, grindStage, hb, grind'] using
      realizes_grind_pos π bits

theorem realizes_commit (height width : ℕ) :
    Realizes π (VerifierProgram.readCommitment height width) (commitS π height width) := by
  intro β k s
  unfold commitS SM.bind
  simp only [VerifierProgram.readCommitment, VerifierProgram.bind, run]
  rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩ <;> rcases hg : s.sponge.ground with _ | c <;>
    simp [hs, hg]

theorem realizes_reads (n : ℕ) : Realizes π (VerifierProgram.readScalars n) (readsS π n) := by
  induction n with
  | zero => exact realizes_ret π []
  | succ n ih =>
    exact realizes_bind π (realizes_read π) fun x =>
      realizes_bind π ih fun xs => realizes_ret π (x :: xs)

theorem realizes_samples (n : ℕ) :
    Realizes π (VerifierProgram.sampleChallenges n) (samplesS π n) := by
  induction n with
  | zero => exact realizes_ret π []
  | succ n ih =>
    exact realizes_bind π (realizes_sample π) fun x =>
      realizes_bind π ih fun xs => realizes_ret π (x :: xs)

/-- The non-final level of `whirLevels` (`Whir.lean`, the `next :: _` branch) from its commitment
through its out-of-domain value; `gb` is `Whir.oodGrindingBits`. -/
def oodLevel (height width fold gb mu : ℕ) : VerifierProgram (List E × List E × E) := do
  VerifierProgram.readCommitment height width
  let high ← VerifierProgram.readScalars fold
  VerifierProgram.grindProofOfWork gb
  let oodPoint ← VerifierProgram.sampleChallenges mu
  let oodValue ← VerifierProgram.readScalar
  return (high, oodPoint, oodValue)

def oodLevelS (height width fold gb mu : ℕ) : SM m (List E × List E × E) :=
  SM.bind (commitS π height width) fun _ =>
  SM.bind (readsS π fold) fun high =>
  SM.bind (grindStage π gb) fun _ =>
  SM.bind (samplesS π mu) fun oodPoint =>
  SM.bind (readS π) fun oodValue =>
  SM.ret (high, oodPoint, oodValue)

/-- VT.refines: for every lawful monad `m` (the pure run, or a logged run recording permutation
inputs), every permutation `π`, every continuation and every state, the logged `run` of the level
followed by the rest of the verifier equals the staged interpreter followed by the rest. -/
theorem refines (height width fold gb mu : ℕ) {β : Type}
    (k : List E × List E × E → VerifierProgram β) (s : St) :
    run π (VerifierProgram.bind (oodLevel height width fold gb mu) k) s =
      SM.bind (oodLevelS π height width fold gb mu) (fun r => run π (k r)) s := by
  have h : Realizes π (oodLevel height width fold gb mu) (oodLevelS π height width fold gb mu) :=
    realizes_bind π (realizes_commit π height width) fun _ =>
    realizes_bind π (realizes_reads π fold) fun high =>
    realizes_bind π (realizes_grind π gb) fun _ =>
    realizes_bind π (realizes_samples π mu) fun oodPoint =>
    realizes_bind π (realizes_read π) fun oodValue =>
    realizes_ret π (high, oodPoint, oodValue)
  exact h k s

/-- The same with the real out-of-domain grinding width. -/
theorem refines_whir (height width fold mu : ℕ) {β : Type}
    (k : List E × List E × E → VerifierProgram β) (s : St) :
    run π (VerifierProgram.bind (oodLevel height width fold Whir.oodGrindingBits mu) k) s =
      SM.bind (oodLevelS π height width fold Whir.oodGrindingBits mu)
        (fun r => run π (k r)) s :=
  refines π height width fold _ mu k s

end Staged

/-! ## Regression vectors on the staged steps (pure run, `m = Id`) -/
section Vectors

def emptySponge : Sponge := ⟨default, [], none⟩
def stateWith (sp : Sponge) (stream : List E) : VerifierProgramState := ⟨sp, stream, [], []⟩
def identityPerm : KeccakState → Id KeccakState := fun s => s
def failingPowPerm : KeccakState → Id KeccakState := fun _ =>
  Vector.ofFn fun i : Fin 25 => if i.val = 2 then 1 else 0

/-- Four scalars pending: the four-pending boundary of V#44/V#76. -/
def fourPending : Sponge := ⟨default, List.replicate 4 (0, dsObserve), none⟩

def pendingAfter (r : Option (α × VerifierProgramState)) : Option ℕ :=
  r.map fun p => p.2.sponge.pending.length

theorem fourPending_read :
    pendingAfter (readS identityPerm (stateWith fourPending [0])) = some 1 := by decide
theorem fourPending_read_sample :
    pendingAfter ((SM.bind (readS identityPerm) fun _ => sampleS identityPerm)
      (stateWith fourPending [0])) = some 0 := by decide
theorem failedPow_rejects :
    (grindS failingPowPerm 1 (stateWith emptySponge [0])).isNone = true := by decide
theorem truncatedRead_rejects :
    (readS identityPerm (stateWith emptySponge [])).isNone = true := by decide
theorem truncatedGrind_rejects :
    (grindS identityPerm 1 (stateWith emptySponge [])).isNone = true := by decide
theorem truncatedCommit_rejects :
    (commitS identityPerm 2 3 (stateWith emptySponge [0])).isNone = true := by
  decide
theorem groundBlocksRead :
    (readS identityPerm (stateWith ⟨default, [], some 0⟩ [0])).isNone = true := by decide
theorem cachedChallenge_returned :
    ((sampleS identityPerm (stateWith ⟨default, [], some 0⟩ [0])).map
      fun p => (p.2.sponge.ground, p.2.stream)) = some (none, [0]) := by decide

theorem regressionVectors :
    pendingAfter (readS identityPerm (stateWith fourPending [0])) = some 1 ∧
    pendingAfter ((SM.bind (readS identityPerm) fun _ => sampleS identityPerm)
      (stateWith fourPending [0])) = some 0 ∧
    (grindS failingPowPerm 1 (stateWith emptySponge [0])).isNone = true ∧
    (readS identityPerm (stateWith emptySponge [])).isNone = true ∧
    (grindS identityPerm 1 (stateWith emptySponge [])).isNone = true ∧
    (commitS identityPerm 2 3 (stateWith emptySponge [0])).isNone = true ∧
    (readS identityPerm (stateWith ⟨default, [], some 0⟩ [0])).isNone = true :=
  ⟨fourPending_read, fourPending_read_sample, failedPow_rejects, truncatedRead_rejects,
    truncatedGrind_rejects, truncatedCommit_rejects, groundBlocksRead⟩

end Vectors
end VT

#check @VT.refines
#check @VT.refines_whir
#print axioms VT.refines
#print axioms VT.refines_whir
#print axioms VT.regressionVectors
