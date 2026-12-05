
/-! ## Replay checks (appended by research/rebuild/VT/baseline/replay.sh)

Everything above this line is the accepted file `lean/VT/StagedDuplexTranscript.lean`, taken
verbatim from `git archive de429538e1683e38b16eb1fead32632aac32bc0d`. Nothing above is changed.
The checks below restate each regression case as its own named theorem, compare the staged model
(`VT.stage`) with the pinned verifier's real `LeanVM.Protocol.Compile.run` on one-operation
programs, and record one disagreement between the two. -/

namespace VTReplay

open VT LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

/-- Pending-queue length, stream and ground challenge: the observable part of a state. -/
def obs (s : VerifierProgramState) : ℕ × List E × Option E :=
  (s.sponge.pending.length, s.stream, s.sponge.ground)

/-- Run a one-operation program with the pinned verifier's `run` in `Id`. -/
def runObs (π : KeccakState → KeccakState) (p : VerifierProgram Unit)
    (s : VerifierProgramState) : Option (ℕ × List E × Option E) :=
  (Id.run (run (m := Id) π p s)).map fun r => obs r.2

def stageObs (π : KeccakState → KeccakState) (op : Op) (s : VerifierProgramState) :
    Option (ℕ × List E × Option E) :=
  (stage π op s).map obs

-- The five cases the brief names, each as its own theorem about the accepted definitions.
theorem case_fourPending_read :
    afterFourRead.map (fun s => s.sponge.pending.length) = some 1 := by decide
theorem case_finalSample :
    afterFourReadSample.map (fun s => s.sponge.pending.length) = some 0 := by decide
theorem case_cached : cachedChallengeReturned = true := by decide
theorem case_failedPow : failedPowRejected = true := by decide
theorem case_truncated :
    truncatedReadRejected = true ∧ truncatedGrindRejected = true ∧
      truncatedCommitRejected = true := by decide

/-- The failed-PoW vector is a PoW failure, not a truncation or a waiting challenge: the stream
holds a nonce and no ground challenge waits, and with the identity permutation (third lane `0`)
the same grind is accepted. -/
theorem case_failedPow_is_pow :
    (stateWith emptySponge [0]).stream ≠ [] ∧ (stateWith emptySponge [0]).sponge.ground = none ∧
      (stage identityPerm (.grind 1) (stateWith emptySponge [0])).isSome = true := by decide

-- Agreement of the staged model with the real `run` on the same vectors.
theorem agree_fourPending_read :
    stageObs identityPerm .read (stateWith fourPending [0]) =
      runObs identityPerm (.read fun _ => .ret ()) (stateWith fourPending [0]) := by decide
theorem agree_finalSample :
    (afterFourRead.bind (stageObs identityPerm .sample)) =
      (afterFourRead.bind (runObs identityPerm (.sample fun _ => .ret ()))) := by decide
theorem agree_cached :
    stageObs identityPerm .sample (stateWith ⟨default, [], some 0⟩ [0]) =
      runObs identityPerm (.sample fun _ => .ret ()) (stateWith ⟨default, [], some 0⟩ [0]) := by
  decide
theorem agree_failedPow :
    stageObs failingPowPerm (.grind 1) (stateWith emptySponge [0]) = none ∧
      runObs failingPowPerm (.grind 1 (.ret ())) (stateWith emptySponge [0]) = none := by decide
theorem agree_truncated :
    runObs identityPerm (.read fun _ => .ret ()) (stateWith emptySponge []) = none ∧
      runObs identityPerm (.grind 1 (.ret ())) (stateWith emptySponge []) = none ∧
      runObs identityPerm (.commit 2 3 (.ret ())) (stateWith emptySponge [0]) = none := by decide

/-- Disagreement (a finding, not a failure of the accepted file): for `grind 0` the staged model
returns the state unchanged, while the pinned `run` still reads and absorbs the nonce. So `VT.stage`
is not a refinement of `run` for zero-bit grinds; `VT.refines` would have to handle this case. -/
theorem disagree_grindZero :
    stageObs identityPerm (.grind 0) (stateWith emptySponge [0]) = some (0, [0], none) ∧
      runObs identityPerm (.grind 0 (.ret ())) (stateWith emptySponge [0]) ≠
        stageObs identityPerm (.grind 0) (stateWith emptySponge [0]) := by decide

end VTReplay

#print axioms VT.regressionVectors
#print axioms VTReplay.case_fourPending_read
#print axioms VTReplay.case_finalSample
#print axioms VTReplay.case_cached
#print axioms VTReplay.case_failedPow
#print axioms VTReplay.case_truncated
#print axioms VTReplay.case_failedPow_is_pow
#print axioms VTReplay.agree_fourPending_read
#print axioms VTReplay.agree_finalSample
#print axioms VTReplay.agree_cached
#print axioms VTReplay.agree_failedPow
#print axioms VTReplay.agree_truncated
#print axioms VTReplay.disagree_grindZero
