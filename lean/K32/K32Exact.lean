import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Defs

/-!
# K32: the bilinear lift for `PolyRMFE 32 51`

`PolyRMFE` below is transcribed verbatim from `Keccak.PolyRMFE` in the keccak-proving spec bundle
`research/artifacts/keccak-arithmetization-goals.json` at commit
94ab9246414ee1bac496652e349e676a35dfd01d (file sha256
8a00c8dfd27b18a1eb8d080ebb362bae321c16104fb26f43678faa2e6e214f53),
https://github.com/MuncleUscles/keccak-proving/blob/94ab9246414ee1bac496652e349e676a35dfd01d/research/artifacts/keccak-arithmetization-goals.json
The imports are exactly that bundle's imports.

`check k d masks cols` is a kernel-reducible Boolean test that uses only `Nat` bit operations:
`masks` are `k` encoder words below `2^d` (bit `s` = coefficient of `X^s` of the image of `e_i`),
`cols` are `2d-1` decoder words below `2^k` (bit `l` of `cols t` = the `l`-th output read from the
coefficient of `X^t`). All `k^2` ordered basis pairs `(i, j)` must decode the carry-less product of
`masks i` and `masks j` to `1 <<< i` when `i = j` and to `0` otherwise.

`result` (the selected theorem) is the lift at `(32, 51)`: any lists passing `check 32 51` give
`PolyRMFE 32 51`. No witness is known (status: partial). `lift` is the same statement for every
`k, d`.
-/

namespace K32Exact

open Polynomial

/-- Verbatim copy of `Keccak.PolyRMFE` (spec bundle, section 4, Cost Model B). -/
def PolyRMFE (k d : ℕ) : Prop :=
  ∃ (emb : (Fin k → ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2))
    (proj : Polynomial (ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)),
    (∀ u, (emb u).degree < (d : WithBot ℕ)) ∧ ∀ u v, proj (emb u * emb v) = u * v

/-! ## Kernel-reducible checker -/

/-- Carry-less product: XOR of `b <<< s` over the set bits `s < n` of `a`. -/
def clmul (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => clmul a b n ^^^ (if a.testBit n then b <<< n else 0)

/-- Apply the decoder: XOR of `col t` over the set bits `t < n` of `w`. -/
def decode (col : ℕ → ℕ) (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => decode col w n ^^^ (if w.testBit n then col n else 0)

/-- The finite check on all ordered basis pairs. -/
def check (k d : ℕ) (masks cols : List ℕ) : Bool :=
  ((List.range k).all fun i => decide (masks.getD i 0 < 2 ^ d)) &&
  ((List.range (2 * d - 1)).all fun t => decide (cols.getD t 0 < 2 ^ k)) &&
  ((List.range k).all fun i => (List.range k).all fun j =>
    decode (fun t => cols.getD t 0) (clmul (masks.getD i 0) (masks.getD j 0) d) (2 * d - 1) ==
      if i = j then 1 <<< i else 0)

/-! ## Bits as elements of `ZMod 2` -/

/-- Bit `i` of `n` in `ZMod 2`. -/
def bitZ (n i : ℕ) : ZMod 2 := if n.testBit i then 1 else 0

theorem bitZ_xor (x y i : ℕ) : bitZ (x ^^^ y) i = bitZ x i + bitZ y i := by
  unfold bitZ
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem bitZ_zero (i : ℕ) : bitZ 0 i = 0 := by
  simp [bitZ]

theorem bitZ_shift (b x t : ℕ) : bitZ (b <<< x) t = if x ≤ t then bitZ b (t - x) else 0 := by
  unfold bitZ
  rw [Nat.testBit_shiftLeft]
  by_cases h : x ≤ t
  · simp [h]
  · simp [h]

theorem bitZ_one_shift (i l : ℕ) : bitZ (1 <<< i) l = if i = l then 1 else 0 := by
  unfold bitZ
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : i = l
  · simp [h]
  · simp [h]

theorem bitZ_high {a d n : ℕ} (ha : a < 2 ^ d) (hn : d ≤ n) : bitZ a n = 0 := by
  have : a.testBit n = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hn))
  simp [bitZ, this]

theorem bitZ_clmul (a b n t : ℕ) :
    bitZ (clmul a b n) t =
      ∑ x ∈ Finset.range n, bitZ a x * (if x ≤ t then bitZ b (t - x) else 0) := by
  induction n with
  | zero => simp [clmul, bitZ_zero]
  | succ n ih =>
    rw [clmul, bitZ_xor, ih, Finset.sum_range_succ]
    congr 1
    by_cases h : a.testBit n = true
    · rw [if_pos h, bitZ_shift, show bitZ a n = 1 by simp [bitZ, h], one_mul]
    · rw [if_neg h, bitZ_zero, show bitZ a n = 0 by simp [bitZ, h], zero_mul]

theorem bitZ_decode (col : ℕ → ℕ) (w n l : ℕ) :
    bitZ (decode col w n) l = ∑ t ∈ Finset.range n, bitZ w t * bitZ (col t) l := by
  induction n with
  | zero => simp [decode, bitZ_zero]
  | succ n ih =>
    rw [decode, bitZ_xor, ih, Finset.sum_range_succ]
    congr 1
    by_cases h : w.testBit n = true
    · rw [if_pos h, show bitZ w n = 1 by simp [bitZ, h], one_mul]
    · rw [if_neg h, bitZ_zero, show bitZ w n = 0 by simp [bitZ, h], zero_mul]

/-! ## Encoder words as polynomials -/

/-- Coefficient of a finite sum (via `lcoeff`; `finset_sum_coeff` is gone in this Mathlib). -/
theorem coeff_fsum {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (lcoeff (ZMod 2) n) f s

/-- Coefficient of a scalar multiple (via `lcoeff`; `coeff_smul` is deprecated/removed). -/
theorem coeff_smul' (r : ZMod 2) (p : (ZMod 2)[X]) (n : ℕ) : (r • p).coeff n = r * p.coeff n :=
  (lcoeff (ZMod 2) n).map_smul r p


/-- The polynomial of degree `< d` whose coefficients are the low `d` bits of `a`. -/
noncomputable def P (d a : ℕ) : (ZMod 2)[X] := ∑ s ∈ Finset.range d, monomial s (bitZ a s)

theorem coeff_P {d a : ℕ} (ha : a < 2 ^ d) (n : ℕ) : (P d a).coeff n = bitZ a n := by
  rw [P, coeff_fsum]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [bitZ_high ha (show d ≤ n by omega)]

theorem coeff_PP {d a b : ℕ} (ha : a < 2 ^ d) (hb : b < 2 ^ d) (t : ℕ) :
    (P d a * P d b).coeff t = bitZ (clmul a b d) t := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, bitZ_clmul]
  simp only [coeff_P ha, coeff_P hb, Nat.succ_eq_add_one]
  have h1 : ∑ x ∈ Finset.range (t + 1), bitZ a x * bitZ b (t - x) =
      ∑ x ∈ Finset.range (t + 1), bitZ a x * (if x ≤ t then bitZ b (t - x) else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [if_pos (show x ≤ t by simp at hx; omega)]
  rw [h1]
  have h2 : ∑ x ∈ Finset.range (t + 1), bitZ a x * (if x ≤ t then bitZ b (t - x) else 0) =
      ∑ x ∈ Finset.range (t + 1 + d), bitZ a x * (if x ≤ t then bitZ b (t - x) else 0) := by
    refine Finset.sum_subset (fun x hx => by simp at hx ⊢; omega) fun x _ hx => ?_
    rw [if_neg (show ¬ x ≤ t by simp at hx; omega), mul_zero]
  have h3 : ∑ x ∈ Finset.range d, bitZ a x * (if x ≤ t then bitZ b (t - x) else 0) =
      ∑ x ∈ Finset.range (t + 1 + d), bitZ a x * (if x ≤ t then bitZ b (t - x) else 0) := by
    refine Finset.sum_subset (fun x hx => by simp at hx ⊢; omega) fun x _ hx => ?_
    rw [bitZ_high ha (show d ≤ x by simp at hx; omega), zero_mul]
  rw [h2, h3]

/-! ## The linear maps -/

/-- Encoder: `u ↦ ∑ i, u i • P d (m i)`. -/
noncomputable def emb (k d : ℕ) (m : ℕ → ℕ) : (Fin k → ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X] where
  toFun u := ∑ i : Fin k, u i • P d (m i)
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum, mul_smul]

/-- Decoder: output `l` is `∑_{t < N} coeff t * bit l of col t`. -/
noncomputable def proj (k N : ℕ) (col : ℕ → ℕ) : (ZMod 2)[X] →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun q := fun l => ∑ t ∈ Finset.range N, q.coeff t * bitZ (col t) l
  map_add' p q := by
    funext l
    simp [coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    funext l
    simp [coeff_smul', Finset.mul_sum, mul_assoc]

theorem emb_apply (k d : ℕ) (m : ℕ → ℕ) (u : Fin k → ZMod 2) :
    emb k d m u = ∑ i : Fin k, u i • P d (m i) := rfl

theorem proj_apply (k N : ℕ) (col : ℕ → ℕ) (q : (ZMod 2)[X]) (l : Fin k) :
    proj k N col q l = ∑ t ∈ Finset.range N, q.coeff t * bitZ (col t) l := rfl

/-! ## The lift -/

/-- Any `masks`, `cols` passing `check k d` give `PolyRMFE k d`. -/
theorem lift (k d : ℕ) (masks cols : List ℕ) (h : check k d masks cols = true) :
    PolyRMFE k d := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨hm, -⟩, hp⟩ := h
  let m : ℕ → ℕ := fun i => masks.getD i 0
  let col : ℕ → ℕ := fun t => cols.getD t 0
  have hm' : ∀ i : Fin k, m i < 2 ^ d := fun i => hm i i.2
  have hp' : ∀ i j : Fin k, decode col (clmul (m i) (m j) d) (2 * d - 1) =
      if (i : ℕ) = j then 1 <<< (i : ℕ) else 0 := fun i j => hp i i.2 j j.2
  refine ⟨emb k d m, proj k (2 * d - 1) col, ?_, ?_⟩
  · intro u
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    rw [emb_apply, coeff_fsum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_smul', coeff_P (hm' i), bitZ_high (hm' i) hn, mul_zero]
  · intro u v
    funext l
    have key : ∀ i j : Fin k,
        proj k (2 * d - 1) col (P d (m i) * P d (m j)) l = if i = j ∧ i = l then 1 else 0 := by
      intro i j
      rw [proj_apply]
      simp only [coeff_PP (hm' i) (hm' j)]
      rw [← bitZ_decode col, hp' i j]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, bitZ_one_shift]
        by_cases hil : i = l
        · subst hil; simp
        · rw [if_neg (show ¬ ((i : ℕ) = l) from fun h => hil (Fin.ext h)),
            if_neg (show ¬ (i = i ∧ i = l) from fun h => hil h.2)]
      · rw [if_neg (show ¬ ((i : ℕ) = j) from fun h => hij (Fin.ext h)), bitZ_zero,
          if_neg (show ¬ (i = j ∧ i = l) from fun h => hij h.1)]
    have hprod : emb k d m u * emb k d m v =
        ∑ i : Fin k, ∑ j : Fin k, (u i * v j) • (P d (m i) * P d (m j)) := by
      rw [emb_apply, emb_apply, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hprod, map_sum]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, key,
      Pi.mul_apply]
    rw [Finset.sum_eq_single l (fun b _ hb => Finset.sum_eq_zero fun j _ => by simp [hb])
      (by simp)]
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp

/-- K32 (W2-K1, `PolyRMFE 32 51`), round 1: the lift. 32 encoder masks below `2^51` and 101 decoder
columns below `2^32` that pass `check` on all 1,024 ordered basis pairs give `PolyRMFE 32 51`. -/
theorem result :
    ∀ masks cols : List ℕ, check 32 51 masks cols = true → PolyRMFE 32 51 :=
  fun masks cols h => lift 32 51 masks cols h

end K32Exact

#print axioms K32Exact.result
