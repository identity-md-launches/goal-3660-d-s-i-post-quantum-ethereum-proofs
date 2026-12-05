import K32Exact

/-!
Fixtures for `K32Exact.check` / `K32Exact.lift`. Valid small witnesses (found by exhaustive search
in scratch), corrupted decoders and shape-invalid inputs. No `(32, 51)` witness exists here.
Build: `lake build K32` then `lake env lean --trust=0 checks/Fixtures.lean` from lean/K32.
-/
open K32Exact

-- valid small witnesses
theorem ok11 : check 1 1 [1] [1] = true := by decide +kernel
theorem ok23 : check 2 3 [1, 2] [1, 0, 2, 0, 0] = true := by decide +kernel
theorem ok35 : check 3 5 [1, 2, 8] [1, 0, 2, 0, 0, 0, 4, 0, 0] = true := by decide +kernel

theorem polyRMFE_1_1 : PolyRMFE 1 1 := lift 1 1 [1] [1] (by decide +kernel)
theorem polyRMFE_2_3 : PolyRMFE 2 3 := lift 2 3 [1, 2] [1, 0, 2, 0, 0] (by decide +kernel)
theorem polyRMFE_3_5 : PolyRMFE 3 5 :=
  lift 3 5 [1, 2, 8] [1, 0, 2, 0, 0, 0, 4, 0, 0] (by decide +kernel)

-- corrupted decoders (right shape, wrong values)
theorem bad_col_flip : check 3 5 [1, 2, 8] [1, 0, 3, 0, 0, 0, 4, 0, 0] = false := by decide +kernel
theorem bad_col_drop : check 3 5 [1, 2, 8] [1, 0, 2, 0, 0, 0, 0, 0, 0] = false := by decide +kernel
-- corrupted encoders: repeated mask (two squares/cross terms collide)
theorem bad_mask_dup : check 3 5 [1, 2, 2] [1, 0, 2, 0, 0, 0, 4, 0, 0] = false := by decide +kernel

-- shape-invalid: mask >= 2^d, column >= 2^k, too few columns / masks, wrong d
theorem shape_mask_big : check 3 5 [1, 2, 32] [1, 0, 2, 0, 0, 0, 4, 0, 0] = false := by
  decide +kernel
theorem shape_col_big : check 3 5 [1, 2, 8] [1, 0, 2, 0, 0, 0, 8, 0, 0] = false := by
  decide +kernel
theorem shape_short_cols : check 3 5 [1, 2, 8] [1, 0, 2] = false := by decide +kernel
theorem shape_short_masks : check 3 5 [1, 2] [1, 0, 2, 0, 0, 0, 4, 0, 0] = false := by
  decide +kernel
theorem shape_d_too_small : check 3 2 [1, 2, 8] [1, 0, 2] = false := by decide +kernel
-- (3, 4) is itself a valid witness: PolyRMFE 3 4
theorem ok34 : check 3 4 [1, 2, 8] [1, 0, 2, 0, 0, 0, 4] = true := by decide +kernel
theorem polyRMFE_3_4 : PolyRMFE 3 4 := lift 3 4 [1, 2, 8] [1, 0, 2, 0, 0, 0, 4] (by decide +kernel)

#print axioms polyRMFE_3_5
#print axioms K32Exact.result
