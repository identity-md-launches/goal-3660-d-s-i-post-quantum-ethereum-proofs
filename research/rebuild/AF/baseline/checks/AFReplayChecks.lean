import PqAccountEipsSpec

/-!
# Round-4 replay checks for `EipAccountSpecs.frameIntrospection_well_formed` (target base-af)

Imports the accepted source `lean/AF/PqAccountEipsSpec.lean` at trunk
`de429538e1683e38b16eb1fead32632aac32bc0d` unchanged and adds only the facts below. They
answer the replay question "which relation reads the EthLib stack, charges gas and restores
the outer atomic batch": none of them does.

* `view_ignores_stack_gas` / `xstep_view_ignores_stack_gas`: the state `evmStep` hands to
  `xstep` does not depend on `Evm.stack` or `Evm.gas`, so no operand comes from the EthLib
  stack and no gas is read.
* `evmStep_preserves_stack_gas_state`: every non-failing `evmStep` leaves `stack`, `gas`,
  `state`, `substate`, `returnData` and `error` of the EthLib frame unchanged: nothing is
  pushed onto the EthLib stack (pushed words are returned beside it) and no gas is charged.
* `runFrame_restores_only_frame_start`: `runFrame` rolls back to the approval of the single
  frame start `s` it is given; it has no notion of an enclosing atomic batch.
-/

namespace AFReplay
open EipAccountSpecs EthLib.Execution.Evm

theorem view_ignores_stack_gas {fork Meter} (s : FrameEvm fork Meter) (st : Stack) (g : Meter) :
    (⟨{ s.evm with stack := st, gas := g }, s.x⟩ : FrameEvm fork Meter).view = s.view := rfl

theorem xstep_view_ignores_stack_gas {fork Meter} (s : FrameEvm fork Meter) (st : Stack)
    (g : Meter) (op : EipAccountSpecs.Op) :
    xstep (⟨{ s.evm with stack := st, gas := g }, s.x⟩ : FrameEvm fork Meter).view op =
      xstep s.view op := rfl

theorem evmStep_preserves_stack_gas_state {fork Meter} (s s' : FrameEvm fork Meter) (op : EipAccountSpecs.Op) :
    ((∃ w, evmStep s op = .next s' w) ∨ (∃ r, evmStep s op = .exit s' r)) →
      s'.evm.stack = s.evm.stack ∧ s'.evm.gas = s.evm.gas ∧ s'.evm.state = s.evm.state ∧
      s'.evm.substate = s.evm.substate ∧ s'.evm.returnData = s.evm.returnData ∧
      s'.evm.error = s.evm.error := by
  rintro (⟨w, h⟩ | ⟨r, h⟩)
  · obtain ⟨x', _, rfl⟩ := ((evmStep_spec s op).1 s' w).1 h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨x', _, rfl⟩ := ((evmStep_spec s op).2.1 s' r).1 h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem runFrame_restores_only_frame_start (s x : XCtx) (ops : List EipAccountSpecs.Op)
    (h : (runFrame s x ops).2 = false) : (runFrame s x ops).1.appr = s.appr :=
  runFrame_rollback s ops x h

end AFReplay

-- Accepted lemmas of the source, re-checked by the kernel through this import.
#print axioms EipAccountSpecs.frameIntrospection_well_formed
#print axioms EipAccountSpecs.runFrame_rollback
#print axioms EipAccountSpecs.xapprove_payment
#print axioms EipAccountSpecs.mode_translation
#print axioms EipAccountSpecs.evmStep_spec
#print axioms EipAccountSpecs.evm_frameDataCopy
#print axioms EipAccountSpecs.modeOfWire_code
#print axioms EipAccountSpecs.xstep_next_appr
#print axioms EipAccountSpecs.pad_size
#print axioms EipAccountSpecs.bufferBytes_size
#print axioms EipAccountSpecs.memoryWrite_size
#print axioms EipAccountSpecs.memoryWrite_readback
#print axioms EipAccountSpecs.expandFor_size
#print axioms EipAccountSpecs.decodeTriples_length
-- Replay facts added by this check.
#print axioms AFReplay.view_ignores_stack_gas
#print axioms AFReplay.xstep_view_ignores_stack_gas
#print axioms AFReplay.evmStep_preserves_stack_gas_state
#print axioms AFReplay.runFrame_restores_only_frame_start
