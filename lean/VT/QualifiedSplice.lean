import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Basic

/-!
# VT.qualifiedSplice (VE-4, second half) -- checked piece of a PARTIAL VT result

Board statement (VE-4): `VT.qualifiedSplice`, barrier-separated splice injectivity under a common
reserved marker and no grind in either left interior, right-side marker reuse permitted, using the
credited V#7/V#9/V#44.

The byte-exact sources of V#7, V#9 and V#44 (`lean/VT/Deps/V*.json`, sha256 checked by
`checks/replay.sh`) are inlined below as ordinary scoped code in `B_<sha256>` namespaces. They are
stated over the artifacts' own leanVM-independent transcription of the sponge (`VE.Sponge`,
`VE.Op`); that this transcription is leanVM's `Sponge` is NOT proved here. The file imports only
specific Mathlib modules, as the artifacts do (a full `import Mathlib` makes `normalize` ambiguous).
-/

/- ===== begin V7 (artifact sha256 bde7b6f485dd2aa98d66e3e408f833145ec25c74a1b5bcd20c644e2ea0794a0e) ===== -/
namespace B_bde7b6f485dd2aa98d66e3e408f833145ec25c74a1b5bcd20c644e2ea0794a0e
namespace VE

abbrev KeccakState := Vector UInt64 25

namespace Keccak
def lane (a : KeccakState) (i : ℕ) : UInt64 := a.toArray.getD i 0
end Keccak

abbrev E := UInt64 × UInt64

def dsObserve : ℕ := 1
def dsPowNonce : ℕ := 4
def rateScalars : ℕ := 4

structure Sponge where
  state : KeccakState
  pending : List (E × ℕ)
  ground : Option E := none

def pendingLanes (pending : List (E × ℕ)) : List UInt64 :=
  pending.flatMap fun p ↦ [p.1.1, p.1.2, 0, p.2.toUInt64]

def duplexInput (sponge : Sponge) : KeccakState :=
  Vector.ofFn fun i ↦
    if i.val < 16 then (pendingLanes sponge.pending).getD i 0 else Keccak.lane sponge.state i

def challengeOf (state : KeccakState) : E := (Keccak.lane state 0, Keccak.lane state 1)

def duplexL (π : KeccakState → KeccakState) (sp : Sponge) (log : List KeccakState) :
    Sponge × List KeccakState :=
  let inp := duplexInput sp
  (⟨π inp, [], sp.ground⟩, log ++ [inp])

def absorbL (π : KeccakState → KeccakState) (sp : Sponge) (x : E) (tag : ℕ)
    (log : List KeccakState) : Sponge × List KeccakState :=
  let r := if sp.pending.length = rateScalars then duplexL π sp log else (sp, log)
  ({ r.1 with pending := r.1.pending ++ [(x, tag)] }, r.2)

def squeezeL (π : KeccakState → KeccakState) (sp : Sponge) (log : List KeccakState) :
    Sponge × List KeccakState :=
  match sp.ground with
  | some _ => ({ sp with ground := none }, log)
  | none => duplexL π sp log

def absorbNonceL (π : KeccakState → KeccakState) (sp : Sponge) (nonce : E)
    (log : List KeccakState) : Sponge × List KeccakState :=
  let r1 := absorbL π sp nonce dsPowNonce log
  let r2 := duplexL π r1.1 r1.2
  ({ r2.1 with ground := some (challengeOf r2.1.state) }, r2.2)

inductive Op where
  | observe (x : E)
  | grind (nonce : E)
  | sample

def stepL (π : KeccakState → KeccakState) (sp : Sponge) (op : Op) (log : List KeccakState) :
    Option Sponge × List KeccakState :=
  match op with
  | .observe x =>
    if sp.ground.isNone then let r := absorbL π sp x dsObserve log; (some r.1, r.2) else (none, log)
  | .grind n =>
    if sp.ground.isNone then let r := absorbNonceL π sp n log; (some r.1, r.2) else (none, log)
  | .sample =>
    let r := squeezeL π sp log
    (some r.1, r.2)

def runStep (π : KeccakState → KeccakState) (acc : Option Sponge × List KeccakState) (op : Op) :
    Option Sponge × List KeccakState :=
  match acc.1 with
  | some sp => stepL π sp op acc.2
  | none => acc

def trace (π : KeccakState → KeccakState) (sp : Sponge) (ops : List Op) :
    List KeccakState × Option Sponge :=
  let r := ops.foldl (runStep π) (some sp, [])
  (r.2, r.1)

def opEntry : Op → Option (E × ℕ)
  | .observe x => some (x, dsObserve)
  | .grind n => some (n, dsPowNonce)
  | .sample => none

def absorbed (ops : List Op) : List (E × ℕ) := ops.filterMap opEntry

def slotE (t : KeccakState) (i : ℕ) : E := (Keccak.lane t (4 * i), Keccak.lane t (4 * i + 1))
def slotTag (t : KeccakState) (i : ℕ) : UInt64 := Keccak.lane t (4 * i + 3)

def parsePending (t : KeccakState) : List (E × ℕ) :=
  ((List.range 4).takeWhile fun i ↦ slotTag t i ≠ 0).map fun i ↦ (slotE t i, (slotTag t i).toNat)

def GoalT1 : Prop :=
  ∀ (π : KeccakState → KeccakState) (s0 : KeccakState) (ops : List Op)
    (qs : List KeccakState) (sp : Sponge),
    trace π ⟨s0, [], none⟩ ops = (qs, some sp) →
    absorbed ops = qs.flatMap parsePending ++ sp.pending

def Op.absorbs : Op → Bool
  | .observe _ => true
  | .grind _ => true
  | .sample => false

def normalize : ℕ → Bool → List Op → List Op
  | _, _, [] => []
  | n, _, .observe x :: ops => .observe x :: normalize (if n = 4 then 1 else n + 1) false ops
  | _, _, .grind x :: ops => .grind x :: normalize 0 true ops
  | n, g, .sample :: ops =>
    if g = false ∧ n = 4 ∧ ops.head?.map Op.absorbs = some true then normalize 0 false ops
    else .sample :: normalize (if g then n else 0) false ops

def GoalT3 : Prop :=
  ∀ (π : KeccakState → KeccakState) (s0 : KeccakState) (ops ops' : List Op)
    (qs qs' : List KeccakState) (sp sp' : Sponge),
    trace π ⟨s0, [], none⟩ ops = (qs, some sp) →
    trace π ⟨s0, [], none⟩ ops' = (qs', some sp') →
    ((qs = qs' ∧ sp = sp') ↔ normalize 0 false ops = normalize 0 false ops')

abbrev Entry := E × Nat
abbrev Queue := List Entry
def ReadsTag (p : Entry) : Prop := p.2.toUInt64 ≠ 0 ∧ p.2.toUInt64.toNat = p.2

structure Valid (ps : Queue) : Prop where
  bound : ps.length ≤ 4
  tags : ∀ p ∈ ps, ReadsTag p

private theorem lane_small (s : Sponge) {i : Nat} (hi : i < 16) :
    Keccak.lane (duplexInput s) i = (pendingLanes s.pending).getD i 0 := by
  have h25 : i < 25 := by omega
  simp [Keccak.lane, duplexInput, Array.getD, h25, hi]

private theorem decode (s : KeccakState) (ps : Queue) (g : Option E) (hv : Valid ps) :
    parsePending (duplexInput ⟨s, ps, g⟩) = ps := by
  obtain ⟨hlen, htags⟩ := hv
  rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons => simp only [List.length_cons] at hlen; omega
  all_goals
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, ReadsTag] at htags
  case' cons.nil => obtain ⟨ha, ha'⟩ := htags
  case' cons.cons.nil => obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := htags
  case' cons.cons.cons.nil => obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hc, hc'⟩ := htags
  case' cons.cons.cons.cons.nil => obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩, hd, hd'⟩ := htags
  all_goals
    try simp only [Nat.toUInt64] at *
    simp (disch := decide) [parsePending, List.range_succ, List.takeWhile, slotTag,
      slotE, lane_small, pendingLanes, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.toUInt64, *]

private theorem emptyValid : Valid [] := ⟨by decide, by simp⟩

private theorem snocValid {ps : Queue} (hv : Valid ps) (short : ps.length ≠ rateScalars)
    {p : Entry} (hp : ReadsTag p) : Valid (ps ++ [p]) := by
  obtain ⟨hb, ht⟩ := hv
  constructor
  · simp only [List.length_append, List.length_cons, List.length_nil]
    unfold rateScalars at short
    omega
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact ht q h
    · simp only [List.mem_singleton] at h
      exact h ▸ hp

private def decoded (qs : List KeccakState) (sp : Sponge) :=
  qs.flatMap parsePending ++ sp.pending

private theorem step_balance (π : KeccakState → KeccakState) (sp : Sponge)
    (log : List KeccakState) (op : Op) (sp' : Sponge) (log' : List KeccakState)
    (hv : Valid sp.pending) (hr : stepL π sp op log = (some sp', log')) :
    Valid sp'.pending ∧ decoded log sp ++ absorbed [op] = decoded log' sp' := by
  obtain ⟨s, ps, g⟩ := sp
  have observeOK (x : E) : ReadsTag (x, dsObserve) := ⟨by exact (by decide : (1 : UInt64) ≠ 0), rfl⟩
  have nonceOK (x : E) : ReadsTag (x, dsPowNonce) := ⟨by exact (by decide : (4 : UInt64) ≠ 0), rfl⟩
  cases op with
  | observe x =>
    cases g with
    | some c => simp [stepL] at hr
    | none =>
      by_cases h : ps.length = rateScalars
      · simp only [stepL, Option.isNone, ite_true, absorbL, duplexL, h] at hr
        cases hr
        exact ⟨snocValid emptyValid (by decide) (observeOK x), by simp [decoded, absorbed, opEntry, decode _ _ _ hv]⟩
      · simp only [stepL, Option.isNone, ite_true, absorbL, h, ite_false] at hr
        cases hr
        exact ⟨snocValid hv h (observeOK x), by simp [decoded, absorbed, opEntry]⟩
  | grind x =>
    cases g with
    | some c => simp [stepL] at hr
    | none =>
      by_cases h : ps.length = rateScalars
      · simp only [stepL, Option.isNone, ite_true, absorbNonceL, absorbL, duplexL, h] at hr
        cases hr
        have hx : Valid [(x, dsPowNonce)] := snocValid emptyValid (by decide) (nonceOK x)
        exact ⟨emptyValid, by simp [decoded, absorbed, opEntry, decode _ _ _ hv, decode _ _ _ hx]⟩
      · simp only [stepL, Option.isNone, ite_true, absorbNonceL, absorbL, duplexL, h, ite_false] at hr
        cases hr
        exact ⟨emptyValid, by simp [decoded, absorbed, opEntry, decode _ _ _ (snocValid hv h (nonceOK x))]⟩
  | sample =>
    cases g with
    | some c =>
      simp only [stepL, squeezeL] at hr
      cases hr
      exact ⟨hv, by simp [decoded, absorbed, opEntry]⟩
    | none =>
      simp only [stepL, squeezeL, duplexL] at hr
      cases hr
      exact ⟨emptyValid, by simp [decoded, absorbed, opEntry, decode _ _ _ hv]⟩

private theorem absorbed_cons (o : Op) (os : List Op) :
    absorbed (o :: os) = absorbed [o] ++ absorbed os := by
  cases o <;> rfl

private theorem foldl_none (π : KeccakState → KeccakState) (ops : List Op) (log : List KeccakState) :
    ops.foldl (runStep π) (none, log) = (none, log) := by
  induction ops with
  | nil => rfl
  | cons _ os ih => exact ih

theorem run_balance (π : KeccakState → KeccakState) (ops : List Op)
    (sp : Sponge) (log : List KeccakState) (fin : Sponge) (out : List KeccakState)
    (hv : Valid sp.pending) (hr : ops.foldl (runStep π) (some sp, log) = (some fin, out)) :
    decoded log sp ++ absorbed ops = decoded out fin := by
  induction ops generalizing sp log with
  | nil =>
    cases hr
    simp [absorbed]
  | cons op os ih =>
    simp only [List.foldl_cons, runStep] at hr
    generalize he : stepL π sp op log = pair at hr
    obtain ⟨res, nextLog⟩ := pair
    cases res with
    | none => rw [foldl_none] at hr; cases hr
    | some mid =>
      obtain ⟨hm, hb⟩ := step_balance π sp log op mid nextLog hv he
      rw [absorbed_cons, ← List.append_assoc, hb]
      exact ih mid nextLog hm hr

theorem recover : GoalT1 := by
  intro π s ops qs sp ht
  have hr : ops.foldl (runStep π) (some ⟨s, [], none⟩, []) = (some sp, qs) := congrArg Prod.swap ht
  simpa [decoded] using run_balance π ops ⟨s, [], none⟩ [] sp qs emptyValid hr

private theorem export_closure : GoalT3 ↔ GoalT3 := Iff.rfl

theorem result : GoalT1 :=
  And.left ⟨recover, export_closure⟩

end VE

end B_bde7b6f485dd2aa98d66e3e408f833145ec25c74a1b5bcd20c644e2ea0794a0e
/- ===== end V7 ===== -/

/- ===== begin V9 (artifact sha256 9a7deca7d89fec364c3c0c394cfe7217f9c2bb60521ae6760d99d7c4915d5197) ===== -/
namespace B_9a7deca7d89fec364c3c0c394cfe7217f9c2bb60521ae6760d99d7c4915d5197
/-!
Closes `VE.GoalT3` of the credited bundle `pr-7-65b86820a05a-1d983952c5d2`: two accepted runs of the
restated leanVM duplex sponge from one seed have equal permutation-input logs and final sponges iff
their operations agree after `normalize 0 false`. Concerns the Lean definitions only.
-/

namespace Contribution

open B_bde7b6f485dd2aa98d66e3e408f833145ec25c74a1b5bcd20c644e2ea0794a0e.VE

/-- Reachable-queue invariant: at most four waiting scalars, each tagged 1 or 4. -/
def Inv (sp : Sponge) : Prop :=
  sp.pending.length ≤ 4 ∧ ∀ p ∈ sp.pending, p.2 = 1 ∨ p.2 = 4

theorem lane_dup (sp : Sponge) (j : ℕ) (hj : j < 16) :
    Keccak.lane (duplexInput sp) j = (pendingLanes sp.pending).getD j 0 := by
  unfold Keccak.lane duplexInput
  have : j < 25 := by omega
  simp [this, hj]

theorem parse_eq (sp : Sponge) : parsePending (duplexInput sp) =
    ((List.range 4).takeWhile fun i ↦ (pendingLanes sp.pending).getD (4 * i + 3) 0 ≠ 0).map
      fun i ↦ (((pendingLanes sp.pending).getD (4 * i) 0, (pendingLanes sp.pending).getD (4 * i + 1) 0),
        ((pendingLanes sp.pending).getD (4 * i + 3) 0).toNat) := by
  unfold parsePending
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append]
  simp only [slotTag, slotE, List.takeWhile_cons, List.takeWhile_nil]
  simp [lane_dup]
  intro a _ h2
  rcases h2 with rfl | ⟨_, rfl | ⟨_, rfl | ⟨_, rfl⟩⟩⟩ <;> simp [lane_dup]

/-- The 4-slot lane round trip on a valid queue. -/
theorem parse_dup (sp : Sponge) (h : Inv sp) : parsePending (duplexInput sp) = sp.pending := by
  obtain ⟨st, pend, g⟩ := sp
  obtain ⟨hl, ht⟩ := h
  simp only at hl ht ⊢
  rw [parse_eq]
  rcases pend with _ | ⟨⟨a, ta⟩, _ | ⟨⟨b, tb⟩, _ | ⟨⟨c, tc⟩, _ | ⟨⟨d, td⟩, _ | ⟨e, rest⟩⟩⟩⟩⟩
  · simp [pendingLanes, List.range_succ]
  · simp at ht
    rcases ht with rfl | rfl <;> simp [pendingLanes, List.range_succ]
  · simp at ht
    obtain ⟨ha | ha, hb | hb⟩ := ht <;> subst ha hb <;> simp [pendingLanes, List.range_succ]
  · simp at ht
    obtain ⟨ha | ha, hb | hb, hc | hc⟩ := ht <;> subst ha hb hc <;> simp [pendingLanes, List.range_succ]
  · simp at ht
    obtain ⟨ha | ha, hb | hb, hc | hc, hd | hd⟩ := ht <;> subst ha hb hc hd <;>
      simp [pendingLanes, List.range_succ]
  · simp at hl

/-- `normalize`'s `(n, g)` update for one operation. -/
def nxt (n : ℕ) (g : Bool) : Op → ℕ × Bool
  | .observe _ => (if n = 4 then 1 else n + 1, false)
  | .grind _ => (0, true)
  | .sample => (if g then n else 0, false)

/-- A strictly increasing potential of accepted steps. -/
def mu (sp : Sponge) (L : List KeccakState) : ℕ :=
  10 * L.length + sp.pending.length + (if sp.ground.isSome then 0 else 1)

theorem inv_one (x : E) (t : ℕ) (ht : t = 1 ∨ t = 4) (s : KeccakState) (g : Option E) :
    Inv ⟨s, [(x, t)], g⟩ := ⟨by simp, by simpa using ht⟩

theorem inv_nil (s : KeccakState) (g : Option E) : Inv ⟨s, [], g⟩ := ⟨by simp, by simp⟩

theorem inv_snoc (s : KeccakState) (ps : List (E × ℕ)) (g g' : Option E) (h : Inv ⟨s, ps, g⟩)
    (hn : ps.length ≠ 4) (x : E) (t : ℕ) (ht : t = 1 ∨ t = 4) (s' : KeccakState) :
    Inv ⟨s', ps ++ [(x, t)], g'⟩ := by
  obtain ⟨hl, hp⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega
  · intro p hp'
    simp only [List.mem_append, List.mem_singleton] at hp'
    rcases hp' with hp' | rfl
    · exact hp p hp'
    · exact ht

/-- Everything one accepted step does. -/
theorem step_facts (π : KeccakState → KeccakState) (sp sp1 : Sponge) (op : Op)
    (L L1 : List KeccakState) (h : Inv sp) (hs : stepL π sp op L = (some sp1, L1)) :
    Inv sp1 ∧ (sp1.pending.length, sp1.ground.isSome) = nxt sp.pending.length sp.ground.isSome op ∧
      mu sp L < mu sp1 L1 ∧
      L.flatMap parsePending ++ sp.pending ++ absorbed [op] = L1.flatMap parsePending ++ sp1.pending ∧
      ((L1 = L ∧ sp.pending <+: sp1.pending) ∨
        ∃ q r, L1 = L ++ q :: r ∧ sp.pending <+: parsePending q) := by
  obtain ⟨s, ps, g⟩ := sp
  have hl := h.1
  simp only at hl
  cases op with
  | observe x =>
    cases g with
    | some c => simp [stepL] at hs
    | none =>
      by_cases h4 : ps.length = 4
      · simp only [stepL, Option.isNone, ite_true, absorbL, duplexL, rateScalars, h4] at hs
        cases hs
        refine ⟨inv_one _ _ (Or.inl rfl) _ _, by simp [nxt, h4], by simp [mu, h4]; omega, ?_, ?_⟩
        · simp [absorbed, opEntry, parse_dup _ h]
        · exact Or.inr ⟨_, [], rfl, by simp [parse_dup _ h]⟩
      · simp only [stepL, Option.isNone, ite_true, absorbL, rateScalars, h4, ite_false] at hs
        cases hs
        refine ⟨inv_snoc s ps none none h h4 x _ (Or.inl rfl) s, by simp [nxt, h4], by simp [mu],
          by simp [absorbed, opEntry], Or.inl ⟨rfl, by simp⟩⟩
  | grind x =>
    cases g with
    | some c => simp [stepL] at hs
    | none =>
      by_cases h4 : ps.length = 4
      · simp only [stepL, Option.isNone, ite_true, absorbNonceL, absorbL, duplexL, rateScalars, h4] at hs
        cases hs
        refine ⟨inv_nil _ _, by simp [nxt], by simp [mu, h4]; omega, ?_, ?_⟩
        · simp [absorbed, opEntry, parse_dup _ h, parse_dup _ (inv_one x dsPowNonce (Or.inr rfl) _ none)]
        · exact Or.inr ⟨duplexInput ⟨s, ps, none⟩, _, List.append_assoc _ _ _, by rw [parse_dup _ h]; exact List.prefix_refl _⟩
      · simp only [stepL, Option.isNone, ite_true, absorbNonceL, absorbL, duplexL, rateScalars, h4,
          ite_false] at hs
        cases hs
        have hv := inv_snoc s ps none none h h4 x dsPowNonce (Or.inr rfl) s
        refine ⟨inv_nil _ _, by simp [nxt], by simp [mu]; omega, ?_, ?_⟩
        · simp [absorbed, opEntry, parse_dup _ hv]
        · exact Or.inr ⟨_, [], rfl, by simp [parse_dup _ hv]⟩
  | sample =>
    cases g with
    | some c =>
      simp only [stepL, squeezeL] at hs
      cases hs
      exact ⟨h, by simp [nxt], by simp [mu], by simp [absorbed, opEntry], Or.inl ⟨rfl, by simp⟩⟩
    | none =>
      simp only [stepL, squeezeL, duplexL] at hs
      cases hs
      refine ⟨inv_nil _ _, by simp [nxt], by simp [mu]; omega, by simp [absorbed, opEntry, parse_dup _ h],
        Or.inr ⟨_, [], rfl, by simp [parse_dup _ h]⟩⟩

theorem foldl_none' (π : KeccakState → KeccakState) (ops : List Op) (log : List KeccakState) :
    ops.foldl (runStep π) (none, log) = (none, log) := by
  induction ops with
  | nil => rfl
  | cons _ os ih => exact ih

theorem absorbed_cons' (o : Op) (os : List Op) : absorbed (o :: os) = absorbed [o] ++ absorbed os := by
  cases o <;> rfl

/-- Everything an accepted run does. -/
theorem run_facts (π : KeccakState → KeccakState) : ∀ (ops : List Op) (sp fin : Sponge)
    (L out : List KeccakState), Inv sp → ops.foldl (runStep π) (some sp, L) = (some fin, out) →
    Inv fin ∧ mu sp L ≤ mu fin out ∧ (ops ≠ [] → mu sp L < mu fin out) ∧
      L.flatMap parsePending ++ sp.pending ++ absorbed ops = out.flatMap parsePending ++ fin.pending ∧
      (∃ t, out = L ++ t) ∧
      ((out = L ∧ sp.pending <+: fin.pending) ∨
        ∃ q r, out = L ++ q :: r ∧ sp.pending <+: parsePending q)
  | [], sp, fin, L, out, h, hr => by
    cases hr
    exact ⟨h, Nat.le_refl _, fun h => absurd rfl h, by simp [absorbed], ⟨[], by simp⟩,
      Or.inl ⟨rfl, List.prefix_refl _⟩⟩
  | op :: os, sp, fin, L, out, h, hr => by
    simp only [List.foldl_cons, runStep] at hr
    generalize he : stepL π sp op L = pair at hr
    obtain ⟨res, L1⟩ := pair
    cases res with
    | none => rw [foldl_none'] at hr; cases hr
    | some sp1 =>
      obtain ⟨i1, -, m1, s1, p1⟩ := step_facts π sp sp1 op L L1 h he
      obtain ⟨i2, m2, -, s2, ⟨t2, rfl⟩, p2⟩ := run_facts π os sp1 fin L1 out i1 hr
      refine ⟨i2, by omega, fun _ => by omega, ?_, ?_, ?_⟩
      · rw [absorbed_cons', ← s2, ← s1]; simp
      · rcases p1 with ⟨rfl, -⟩ | ⟨q, r, rfl, -⟩
        · exact ⟨t2, rfl⟩
        · exact ⟨q :: r ++ t2, by simp⟩
      · rcases p1 with ⟨rfl, hp⟩ | ⟨q, r, rfl, hp⟩
        · rcases p2 with ⟨he2, hp2⟩ | ⟨q', r', he2, hp2⟩
          · exact Or.inl ⟨he2, hp.trans hp2⟩
          · exact Or.inr ⟨q', r', he2, hp.trans hp2⟩
        · exact Or.inr ⟨q, r ++ t2, by simp, hp⟩

theorem nS (n : ℕ) (g : Bool) (ops : List Op) : normalize n g (.sample :: ops) =
    if g = false ∧ n = 4 ∧ ops.head?.map Op.absorbs = some true then normalize 0 false ops
    else .sample :: normalize (if g then n else 0) false ops := by
  rw [normalize]

theorem nO (n : ℕ) (g : Bool) (x : E) (ops : List Op) : normalize n g (.observe x :: ops) =
    .observe x :: normalize (if n = 4 then 1 else n + 1) false ops := by
  rw [normalize]

theorem nG (n : ℕ) (g : Bool) (x : E) (ops : List Op) : normalize n g (.grind x :: ops) =
    .grind x :: normalize 0 true ops := by
  rw [normalize]

/-- Running the normal form gives the same trace, from any sponge, accepted or not. -/
theorem norm_trace (π : KeccakState → KeccakState) : ∀ (ops : List Op) (sp : Sponge)
    (L : List KeccakState), ops.foldl (runStep π) (some sp, L) =
      (normalize sp.pending.length sp.ground.isSome ops).foldl (runStep π) (some sp, L)
  | [], _, _ => rfl
  | .observe x :: ops, ⟨s, ps, g⟩, L => by
    rw [nO]
    cases g with
    | some c => simp [runStep, stepL, foldl_none']
    | none =>
      by_cases h4 : ps.length = 4
      · simp only [List.foldl_cons, runStep, stepL, Option.isNone, ite_true, absorbL, duplexL,
          rateScalars, h4]
        rw [norm_trace π ops]
        simp
      · simp only [List.foldl_cons, runStep, stepL, Option.isNone, ite_true, absorbL, rateScalars, h4,
          ite_false]
        rw [norm_trace π ops]
        simp
  | .grind x :: ops, ⟨s, ps, g⟩, L => by
    rw [nG]
    cases g with
    | some c => simp [runStep, stepL, foldl_none']
    | none =>
      simp only [List.foldl_cons, runStep, stepL, Option.isNone, ite_true]
      rw [norm_trace π ops]
      simp [absorbNonceL, duplexL]
  | .sample :: ops, ⟨s, ps, g⟩, L => by
    by_cases hc : (Option.isSome g = false ∧ ps.length = 4 ∧ ops.head?.map Op.absorbs = some true)
    · rw [nS, if_pos hc]
      obtain ⟨hg, h4, hh⟩ := hc
      cases g with
      | some c => simp at hg
      | none =>
        match ops, hh with
        | .observe x :: rest, _ =>
          rw [nO]
          simp only [List.foldl_cons, runStep, stepL, squeezeL, duplexL, Option.isNone, ite_true,
            absorbL, rateScalars, h4]
          rw [norm_trace π rest]
          simp
        | .grind x :: rest, _ =>
          rw [nG]
          simp only [List.foldl_cons, runStep, stepL, squeezeL, duplexL, Option.isNone, ite_true,
            absorbNonceL, absorbL, rateScalars, h4]
          rw [norm_trace π rest]
          simp
    · rw [nS, if_neg hc]
      cases g with
      | some c =>
        simp only [List.foldl_cons, runStep, stepL, squeezeL]
        rw [norm_trace π ops]
        simp
      | none =>
        simp only [List.foldl_cons, runStep, stepL, squeezeL, duplexL]
        rw [norm_trace π ops]
        simp

/-- The image of `normalize`: no `sample` with four waiting scalars, no waiting grind challenge
and an absorbing operation next. -/
def NF : ℕ → Bool → List Op → Prop
  | _, _, [] => True
  | n, g, o :: os => (o.absorbs = false → ¬(g = false ∧ n = 4 ∧ os.head?.map Op.absorbs = some true)) ∧
      NF (nxt n g o).1 (nxt n g o).2 os

theorem head_norm0 (ops : List Op) (h : (normalize 0 false ops).head?.map Op.absorbs = some true) :
    ops.head?.map Op.absorbs = some true := by
  rcases ops with _ | ⟨o, ops⟩
  · simp [normalize] at h
  · cases o with
    | observe x => rfl
    | grind x => rfl
    | sample => rw [nS] at h; simp [Op.absorbs] at h

theorem nf_normalize : ∀ (n : ℕ) (g : Bool) (ops : List Op), NF n g (normalize n g ops)
  | n, g, [] => by simp [normalize, NF]
  | n, g, .observe x :: ops => by
    rw [nO]; simp only [NF]; exact ⟨by simp [Op.absorbs], nf_normalize _ _ ops⟩
  | n, g, .grind x :: ops => by
    rw [nG]; simp only [NF]; exact ⟨by simp [Op.absorbs], nf_normalize _ _ ops⟩
  | n, g, .sample :: ops => by
    by_cases hc : (g = false ∧ n = 4 ∧ ops.head?.map Op.absorbs = some true)
    · rw [nS, if_pos hc]
      obtain ⟨rfl, rfl, hh⟩ := hc
      match ops, hh with
      | .observe x :: rest, _ =>
        rw [nO]; simp only [NF]
        refine ⟨by simp [Op.absorbs], ?_⟩
        simpa [nxt] using nf_normalize 1 false rest
      | .grind x :: rest, _ =>
        rw [nG]; simp only [NF]
        exact ⟨by simp [Op.absorbs], nf_normalize 0 true rest⟩
    · rw [nS, if_neg hc]
      simp only [NF, nxt]
      refine ⟨fun _ ⟨hg, h4, hh⟩ => hc ⟨hg, h4, ?_⟩, nf_normalize _ _ ops⟩
      subst hg
      exact head_norm0 ops (by simpa using hh)

theorem absorbs_false (a : Op) (h : a.absorbs = false) : a = .sample := by
  cases a <;> simp_all [Op.absorbs]

theorem entry_inj (a b : Op) (as bs : List Op) (ha : a.absorbs = true) (hb : b.absorbs = true)
    (h : absorbed (a :: as) = absorbed (b :: bs)) : a = b := by
  cases a <;> cases b <;> simp_all [Op.absorbs, absorbed, opEntry, dsObserve, dsPowNonce]

/-- A kept `sample` and an absorbing operation from the same sponge never produce the same
accepted result. -/
theorem mixed (π : KeccakState → KeccakState) (sp fin : Sponge) (L out : List KeccakState)
    (as bs : List Op) (b : Op) (h : Inv sp) (hb : b.absorbs = true)
    (hnf : ¬(sp.ground.isSome = false ∧ sp.pending.length = 4 ∧ as.head?.map Op.absorbs = some true))
    (ha : (Op.sample :: as).foldl (runStep π) (some sp, L) = (some fin, out))
    (hb' : (b :: bs).foldl (runStep π) (some sp, L) = (some fin, out)) : False := by
  obtain ⟨s, ps, g⟩ := sp
  have hl := h.1
  simp only at hl
  cases g with
  | some c =>
    cases b with
    | observe x => simp [runStep, stepL, foldl_none'] at hb'
    | grind x => simp [runStep, stepL, foldl_none'] at hb'
    | sample => simp [Op.absorbs] at hb
  | none =>
    have hpd : parsePending (duplexInput ⟨s, ps, none⟩) = ps := parse_dup _ h
    simp only [List.foldl_cons, runStep, stepL, squeezeL, duplexL] at ha
    obtain ⟨-, -, -, -, ⟨ta, hta⟩, -⟩ := run_facts π as _ _ _ _ (inv_nil _ _) ha
    by_cases h4 : ps.length = 4
    · have hA : (out = L ++ [duplexInput ⟨s, ps, none⟩] ∧ fin.pending = []) ∨
          ∃ e t, out = L ++ [duplexInput ⟨s, ps, none⟩] ++ e :: t ∧ parsePending e = [] := by
        rcases as with _ | ⟨o, as'⟩
        · simp only [List.foldl_nil, Prod.mk.injEq, Option.some.injEq] at ha
          obtain ⟨rfl, rfl⟩ := ha
          exact Or.inl ⟨rfl, rfl⟩
        · cases o with
          | observe x => exact absurd ⟨rfl, h4, rfl⟩ hnf
          | grind x => exact absurd ⟨rfl, h4, rfl⟩ hnf
          | sample =>
            simp only [List.foldl_cons, runStep, stepL, squeezeL, duplexL] at ha
            obtain ⟨-, -, -, -, ⟨t, ht⟩, -⟩ := run_facts π as' _ _ _ _ (inv_nil _ _) ha
            exact Or.inr ⟨duplexInput ⟨π (duplexInput ⟨s, ps, none⟩), [], none⟩, t, by rw [ht]; simp,
              parse_dup _ (inv_nil _ _)⟩
      cases b with
      | sample => simp [Op.absorbs] at hb
      | observe x =>
        simp only [List.foldl_cons, runStep, stepL, Option.isNone, ite_true, absorbL, duplexL,
          rateScalars, h4] at hb'
        obtain ⟨-, -, -, -, -, pb⟩ := run_facts π bs _ _ _ _ (inv_one _ _ (Or.inl rfl) _ _) hb'
        rcases hA with ⟨hout, hfin⟩ | ⟨e, t, hout, he⟩ <;>
          rcases pb with ⟨hb1, hb2⟩ | ⟨q, r, hb1, hb2⟩ <;> subst hout
        · rw [hfin] at hb2; simp at hb2
        · simp at hb1
        · simp at hb1
        · simp at hb1; obtain ⟨rfl, -⟩ := hb1; rw [he] at hb2; simp at hb2
      | grind x =>
        simp only [List.foldl_cons, runStep, stepL, Option.isNone, ite_true, absorbNonceL, absorbL,
          duplexL, rateScalars, h4] at hb'
        obtain ⟨-, -, -, -, ⟨tb, htb⟩, -⟩ := run_facts π bs _ _ _ _ (inv_nil _ _) hb'
        rcases hA with ⟨hout, -⟩ | ⟨e, t, hout, he⟩ <;> subst hout
        · simp at htb
        · simp at htb
          obtain ⟨rfl, -⟩ := htb
          rw [parse_dup _ (inv_one x dsPowNonce (Or.inr rfl) _ _)] at he
          simp at he
    · subst hta
      cases b with
      | sample => simp [Op.absorbs] at hb
      | observe x =>
        simp only [List.foldl_cons, runStep, stepL, Option.isNone, ite_true, absorbL, rateScalars, h4,
          ite_false] at hb'
        obtain ⟨-, -, -, -, -, pb⟩ :=
          run_facts π bs _ _ _ _ (inv_snoc s ps none none h h4 x _ (Or.inl rfl) s) hb'
        rcases pb with ⟨hb1, -⟩ | ⟨q, r, hb1, hb2⟩
        · simp at hb1
        · simp at hb1
          obtain ⟨rfl, -⟩ := hb1
          have := hb2.length_le
          rw [hpd] at this
          simp at this
          omega
      | grind x =>
        simp only [List.foldl_cons, runStep, stepL, Option.isNone, ite_true, absorbNonceL, absorbL,
          duplexL, rateScalars, h4, ite_false] at hb'
        obtain ⟨-, -, -, -, ⟨tb, htb⟩, -⟩ := run_facts π bs _ _ _ _ (inv_nil _ _) hb'
        simp at htb
        obtain ⟨hdf, -⟩ := htb
        have := congrArg parsePending hdf
        rw [hpd, parse_dup _ (inv_snoc s ps none none h h4 x dsPowNonce (Or.inr rfl) s)] at this
        simp at this

/-- Accepted runs of normal forms from the same sponge with the same result are equal. -/
theorem inj (π : KeccakState → KeccakState) : ∀ (as bs : List Op) (sp fin : Sponge)
    (L out : List KeccakState), Inv sp →
    NF sp.pending.length sp.ground.isSome as → NF sp.pending.length sp.ground.isSome bs →
    as.foldl (runStep π) (some sp, L) = (some fin, out) →
    bs.foldl (runStep π) (some sp, L) = (some fin, out) → as = bs
  | [], [], _, _, _, _, _, _, _, _, _ => rfl
  | [], b :: bs, sp, fin, L, out, h, _, _, ha, hb => by
    obtain ⟨-, -, hm, -⟩ := run_facts π (b :: bs) sp fin L out h hb
    simp only [List.foldl_nil, Prod.mk.injEq, Option.some.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact absurd (hm (List.cons_ne_nil _ _)) (Nat.lt_irrefl _)
  | a :: as, [], sp, fin, L, out, h, _, _, ha, hb => by
    obtain ⟨-, -, hm, -⟩ := run_facts π (a :: as) sp fin L out h ha
    simp only [List.foldl_nil, Prod.mk.injEq, Option.some.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact absurd (hm (List.cons_ne_nil _ _)) (Nat.lt_irrefl _)
  | a :: as, b :: bs, sp, fin, L, out, h, na, nb, ha, hb => by
    have sa := (run_facts π _ _ _ _ _ h ha).2.2.2.1
    have sb := (run_facts π _ _ _ _ _ h hb).2.2.2.1
    have habs : absorbed (a :: as) = absorbed (b :: bs) := by
      have := sa.trans sb.symm
      simpa using this
    simp only [NF] at na nb
    obtain ⟨ca, na⟩ := na
    obtain ⟨cb, nb⟩ := nb
    have hab : a = b := by
      cases hA : a.absorbs <;> cases hB : b.absorbs
      · exact (absorbs_false a hA).trans (absorbs_false b hB).symm
      · rw [absorbs_false a hA] at ha
        exact (mixed π sp fin L out as bs b h hB (ca hA) ha hb).elim
      · rw [absorbs_false b hB] at hb
        exact (mixed π sp fin L out bs as a h hA (cb hB) hb ha).elim
      · exact entry_inj a b as bs hA hB habs
    subst hab
    simp only [List.foldl_cons, runStep] at ha hb
    generalize he : stepL π sp a L = pair at ha hb
    obtain ⟨res, L1⟩ := pair
    cases res with
    | none => rw [foldl_none'] at ha; cases ha
    | some sp1 =>
      obtain ⟨i1, hp, -⟩ := step_facts π sp sp1 a L L1 h he
      rw [← hp] at na nb
      rw [inj π as bs sp1 fin L1 out i1 na nb ha hb]

theorem goalT3 : B_bde7b6f485dd2aa98d66e3e408f833145ec25c74a1b5bcd20c644e2ea0794a0e.VE.GoalT3 := by
  intro π s0 ops ops' qs qs' sp sp' h h'
  have hr : ops.foldl (runStep π) (some ⟨s0, [], none⟩, []) = (some sp, qs) := congrArg Prod.swap h
  have hr' : ops'.foldl (runStep π) (some ⟨s0, [], none⟩, []) = (some sp', qs') :=
    congrArg Prod.swap h'
  have e := norm_trace π ops ⟨s0, [], none⟩ []
  have e' := norm_trace π ops' ⟨s0, [], none⟩ []
  constructor
  · rintro ⟨rfl, rfl⟩
    exact inj π _ _ ⟨s0, [], none⟩ sp [] qs (inv_nil _ _) (nf_normalize 0 false ops)
      (nf_normalize 0 false ops') (e.symm.trans hr) (e'.symm.trans hr')
  · intro hn
    have : (some sp, qs) = (some sp', qs') := by
      rw [← hr, ← hr', e, e']
      exact congrArg (fun l ↦ l.foldl (runStep π) (some ⟨s0, [], none⟩, [])) hn
    simp only [Prod.mk.injEq, Option.some.injEq] at this
    exact ⟨this.2, this.1⟩

theorem result : _root_.B_bde7b6f485dd2aa98d66e3e408f833145ec25c74a1b5bcd20c644e2ea0794a0e.VE.GoalT3 :=
  And.left ⟨goalT3, _root_.B_bde7b6f485dd2aa98d66e3e408f833145ec25c74a1b5bcd20c644e2ea0794a0e.VE.result⟩

end Contribution

end B_9a7deca7d89fec364c3c0c394cfe7217f9c2bb60521ae6760d99d7c4915d5197
/- ===== end V9 ===== -/

/- ===== begin V44 (artifact sha256 2c99ddcdd542e3179faee12f6853386690aafa38ed94c95895b843fd934889f9) ===== -/
namespace B_2c99ddcdd542e3179faee12f6853386690aafa38ed94c95895b843fd934889f9
namespace Contribution

open _root_.B_bde7b6f485dd2aa98d66e3e408f833145ec25c74a1b5bcd20c644e2ea0794a0e.VE
open Classical

def barrier (n : E) : List Op := [.grind n, .sample]

/-- Normalizer state after a list, independent of whether a boundary sample is
kept or deleted: a deleted sample occurs only at `(4,false)` before an absorb,
and both the kept-sample transition and the deletion recursion continue from
`(0,false)`. -/
def endState : ℕ → Bool → List Op → ℕ × Bool
  | n, g, [] => (n, g)
  | n, g, .observe _ :: ops => endState (if n = 4 then 1 else n + 1) false ops
  | _, _, .grind _ :: ops => endState 0 true ops
  | n, g, .sample :: ops => endState (if g then n else 0) false ops

theorem endState_append (n : ℕ) (g : Bool) (xs ys : List Op) :
    endState n g (xs ++ ys) =
      endState (endState n g xs).1 (endState n g xs).2 ys := by
  induction xs generalizing n g with
  | nil => rfl
  | cons op xs ih =>
    cases op with
    | observe x => simpa [endState] using ih (if n = 4 then 1 else n + 1) false
    | grind x => simpa [endState] using ih 0 true
    | sample => simpa [endState] using ih (if g then n else 0) false

theorem endState_barrier (n : ℕ) (_g : Bool) (m : E) :
    endState n _g (barrier m) = (0, false) := rfl

/-- The only append-boundary failure: the left list ends in a sample, the state
before that sample is `(4,false)`, and the right list begins with an absorbing
operation. In `normalize n g xs` alone that final sample is kept; in
`normalize n g (xs ++ ys)` it is deleted. -/
def Splice (n : ℕ) (g : Bool) (xs ys : List Op) : Prop :=
  ∃ xs0 : List Op,
    xs = xs0 ++ [.sample] ∧
    endState n g xs0 = (4, false) ∧
    ys.head?.map Op.absorbs = some true

theorem dropLast_append_singleton (l : List Op) (a : Op) : (l ++ [a]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases l with
    | nil => rfl
    | cons c l => simp [List.dropLast]

theorem dropLast_cons_append_singleton (a : Op) (l : List Op) (b : Op) :
    (a :: (l ++ [b])).dropLast = a :: l :=
  dropLast_append_singleton (a :: l) b

theorem normalize_append_singleton_sample (n : ℕ) (g : Bool) (xs : List Op) :
    normalize n g (xs ++ [Op.sample]) = normalize n g xs ++ [Op.sample] := by
  induction xs generalizing n g with
  | nil => simp [normalize]
  | cons op xs ih =>
    cases op with
    | observe x => simp [normalize, ih]
    | grind x => simp [normalize, ih]
    | sample =>
      cases xs with
      | nil =>
        have habs : Op.absorbs Op.sample = false := rfl
        simp [normalize, habs]
      | cons y xs =>
        by_cases hc : g = false ∧ n = 4 ∧ (y :: xs).head?.map Op.absorbs = some true
        · have hy : y.absorbs = true := by simpa using hc.2.2
          simpa [normalize, hc, hy, List.cons_append] using ih 0 false
        · have hc' : ¬ (g = false ∧ n = 4 ∧ y.absorbs = true) := by
            intro h
            exact hc ⟨h.1, h.2.1, by simpa using h.2.2⟩
          simpa [normalize, hc', List.cons_append] using ih (if g then n else 0) false

theorem splice_cons_iff_of_ne {n : ℕ} {g : Bool} {op : Op} {xs ys : List Op}
    (h : xs ≠ [] ∨ op ≠ Op.sample) :
    Splice n g (op :: xs) ys ↔
      Splice (endState n g [op]).1 (endState n g [op]).2 xs ys := by
  have hstate : ∀ xs0 : List Op,
      endState n g (op :: xs0) =
        endState (endState n g [op]).1 (endState n g [op]).2 xs0 := by
    intro xs0
    cases op <;> rfl
  constructor
  · rintro ⟨xs0, hxs0, hst, hhead⟩
    cases xs0 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hxs0
      obtain ⟨hop, hxs⟩ := hxs0
      rcases h with h | h
      · exact absurd hxs h
      · exact absurd hop h
    | cons b xs0 =>
      simp only [List.cons_append, List.cons.injEq] at hxs0
      obtain ⟨rfl, hxs⟩ := hxs0
      exact ⟨xs0, hxs, by rw [← hstate]; exact hst, hhead⟩
  · rintro ⟨xs0, hxs, hst, hhead⟩
    exact ⟨op :: xs0, by simp [hxs], by rw [hstate]; exact hst, hhead⟩

theorem normalize_append_boundary (n : ℕ) (g : Bool) (xs ys : List Op) :
    normalize n g (xs ++ ys) =
      (if Splice n g xs ys then (normalize n g xs).dropLast else normalize n g xs) ++
        normalize (endState n g xs).1 (endState n g xs).2 ys := by
  induction xs generalizing n g with
  | nil =>
    have hnot : ¬ Splice n g [] ys := by
      rintro ⟨xs0, hxs, -, -⟩
      simp at hxs
    simp [normalize, endState, hnot]
  | cons op xs ih =>
    cases op with
    | observe x =>
      have hsplice : Splice n g (Op.observe x :: xs) ys ↔
          Splice (if n = 4 then 1 else n + 1) false xs ys := by
        simpa [endState] using
          splice_cons_iff_of_ne (n := n) (g := g) (op := Op.observe x) (xs := xs) (ys := ys)
            (Or.inr (by simp))
      have hih := ih (n := if n = 4 then 1 else n + 1) (g := false)
      by_cases hs : Splice (if n = 4 then 1 else n + 1) false xs ys
      · have hs0 : Splice n g (Op.observe x :: xs) ys := hsplice.mpr hs
        have hsc := hs
        obtain ⟨xs0, hxs, -, -⟩ := hs
        have hnorm : normalize (if n = 4 then 1 else n + 1) false xs =
            normalize (if n = 4 then 1 else n + 1) false xs0 ++ [Op.sample] := by
          rw [hxs]
          exact normalize_append_singleton_sample _ _ _
        have hdrop : (normalize (if n = 4 then 1 else n + 1) false xs).dropLast =
            normalize (if n = 4 then 1 else n + 1) false xs0 := by
          rw [hnorm, dropLast_append_singleton]
        have hdropc :
            (Op.observe x :: normalize (if n = 4 then 1 else n + 1) false xs).dropLast =
              Op.observe x :: normalize (if n = 4 then 1 else n + 1) false xs0 := by
          rw [hnorm]
          exact dropLast_cons_append_singleton _ _ _
        simp [normalize, endState, hs0, hsc, hih, hdrop, hdropc, List.cons_append]
      · have hs0 : ¬ Splice n g (Op.observe x :: xs) ys := fun h => hs (hsplice.mp h)
        simp [normalize, endState, hs0, hs, hih, List.cons_append]
    | grind x =>
      have hsplice : Splice n g (Op.grind x :: xs) ys ↔
          Splice 0 true xs ys := by
        simpa [endState] using
          splice_cons_iff_of_ne (n := n) (g := g) (op := Op.grind x) (xs := xs) (ys := ys)
            (Or.inr (by simp))
      have hih := ih (n := 0) (g := true)
      by_cases hs : Splice 0 true xs ys
      · have hs0 : Splice n g (Op.grind x :: xs) ys := hsplice.mpr hs
        have hsc := hs
        obtain ⟨xs0, hxs, -, -⟩ := hs
        have hnorm : normalize 0 true xs =
            normalize 0 true xs0 ++ [Op.sample] := by
          rw [hxs]
          exact normalize_append_singleton_sample _ _ _
        have hdrop : (normalize 0 true xs).dropLast =
            normalize 0 true xs0 := by
          rw [hnorm, dropLast_append_singleton]
        have hdropc :
            (Op.grind x :: normalize 0 true xs).dropLast =
              Op.grind x :: normalize 0 true xs0 := by
          rw [hnorm]
          exact dropLast_cons_append_singleton _ _ _
        simp [normalize, endState, hs0, hsc, hih, hdrop, hdropc, List.cons_append]
      · have hs0 : ¬ Splice n g (Op.grind x :: xs) ys := fun h => hs (hsplice.mp h)
        simp [normalize, endState, hs0, hs, hih, List.cons_append]
    | sample =>
      cases xs with
      | nil =>
        have hsplice : Splice n g [Op.sample] ys ↔
            g = false ∧ n = 4 ∧ ys.head?.map Op.absorbs = some true := by
          constructor
          · rintro ⟨xs0, hxs, hst, hhead⟩
            cases xs0 with
            | nil =>
              simp only [endState, Prod.mk.injEq] at hst
              exact ⟨hst.2, hst.1, hhead⟩
            | cons b xs0 => simp at hxs
          · rintro ⟨hg, hn, hhead⟩
            exact ⟨[], by simp, by simp [endState, hn, hg], hhead⟩
        by_cases hs : Splice n g [Op.sample] ys
        · obtain ⟨hg, hn, hhead⟩ := hsplice.mp hs
          subst hg
          subst hn
          simp [normalize, endState, hs, hhead]
        · have hc : ¬ (g = false ∧ n = 4 ∧ ys.head?.map Op.absorbs = some true) :=
            fun h => hs (hsplice.mpr h)
          have hleft : normalize n g (Op.sample :: ys) =
              Op.sample :: normalize (if g then n else 0) false ys := by
            rw [normalize]
            simp only [hc, ↓reduceIte]
          have hsingle : normalize n g [Op.sample] = [Op.sample] := by
            simp [normalize]
          simp only [hs, ↓reduceIte]
          show normalize n g (Op.sample :: ys) = _
          rw [hleft, hsingle]
          simp [endState]
      | cons y xs =>
        have hsplice : Splice n g (Op.sample :: y :: xs) ys ↔
            Splice (if g then n else 0) false (y :: xs) ys := by
          simpa [endState] using
            splice_cons_iff_of_ne (n := n) (g := g) (op := Op.sample) (xs := y :: xs) (ys := ys)
              (Or.inl (by simp))
        have hih := ih (n := if g then n else 0) (g := false)
        have hS : ∀ (n : ℕ) (g : Bool) (ops : List Op),
            normalize n g (Op.sample :: ops) =
              if g = false ∧ n = 4 ∧ ops.head?.map Op.absorbs = some true
              then normalize 0 false ops
              else Op.sample :: normalize (if g then n else 0) false ops := by
          intro n g ops
          rw [normalize]
        by_cases hc : g = false ∧ n = 4 ∧ (y :: xs).head?.map Op.absorbs = some true
        · obtain ⟨hg, hn, hhead⟩ := hc
          subst hg
          subst hn
          have hy : y.absorbs = true := by simpa using hhead
          have hnormS : normalize 4 false (Op.sample :: y :: xs) =
              normalize 0 false (y :: xs) := by
            rw [hS, if_pos ⟨rfl, rfl, hhead⟩]
          have hend : endState 4 false (Op.sample :: y :: xs) =
              endState 0 false (y :: xs) := rfl
          have hleft : normalize 4 false (Op.sample :: ((y :: xs) ++ ys)) =
              normalize 0 false ((y :: xs) ++ ys) := by
            rw [hS, if_pos ⟨rfl, rfl, by simp [hy]⟩]
          by_cases hs : Splice 0 false (y :: xs) ys
          · have hs0 : Splice 4 false (Op.sample :: y :: xs) ys := hsplice.mpr hs
            simp only [hs0, ↓reduceIte]
            show normalize 4 false (Op.sample :: ((y :: xs) ++ ys)) = _
            rw [hleft, hnormS, hend]
            simpa [hs] using hih
          · have hs0 : ¬ Splice 4 false (Op.sample :: y :: xs) ys :=
              fun h => hs (hsplice.mp h)
            simp only [hs0, ↓reduceIte]
            show normalize 4 false (Op.sample :: ((y :: xs) ++ ys)) = _
            rw [hleft, hnormS, hend]
            simpa [hs] using hih
        · have hnormS : normalize n g (Op.sample :: y :: xs) =
              Op.sample :: normalize (if g then n else 0) false (y :: xs) := by
            rw [hS]
            simp only [hc, ↓reduceIte]
          have hend : endState n g (Op.sample :: y :: xs) =
              endState (if g then n else 0) false (y :: xs) := rfl
          have hleft : normalize n g (Op.sample :: ((y :: xs) ++ ys)) =
              Op.sample :: normalize (if g then n else 0) false ((y :: xs) ++ ys) := by
            rw [hS]
            have hc2 : ¬ (g = false ∧ n = 4 ∧
                ((y :: xs) ++ ys).head?.map Op.absorbs = some true) := by
              intro h
              exact hc ⟨h.1, h.2.1, by simpa using h.2.2⟩
            simp only [hc2, ↓reduceIte]
          by_cases hs : Splice (if g then n else 0) false (y :: xs) ys
          · have hs0 : Splice n g (Op.sample :: y :: xs) ys := hsplice.mpr hs
            have hsc := hs
            obtain ⟨xs0, hxs, -, -⟩ := hs
            have hnorm : normalize (if g then n else 0) false (y :: xs) =
                normalize (if g then n else 0) false xs0 ++ [Op.sample] := by
              rw [hxs]
              exact normalize_append_singleton_sample _ _ _
            have hdrop : (normalize (if g then n else 0) false (y :: xs)).dropLast =
                normalize (if g then n else 0) false xs0 := by
              rw [hnorm, dropLast_append_singleton]
            have hdropc :
                (Op.sample :: normalize (if g then n else 0) false (y :: xs)).dropLast =
                  Op.sample :: normalize (if g then n else 0) false xs0 := by
              rw [hnorm]
              exact dropLast_cons_append_singleton _ _ _
            have hih' := hih
            simp only [hsc, ↓reduceIte, hdrop] at hih'
            simp only [hs0, ↓reduceIte]
            show normalize n g (Op.sample :: ((y :: xs) ++ ys)) = _
            rw [hleft, hnormS, hend, hdropc]
            simpa [List.cons_append] using congrArg (List.cons Op.sample) hih'
          · have hs0 : ¬ Splice n g (Op.sample :: y :: xs) ys :=
              fun h => hs (hsplice.mp h)
            have hih' := hih
            simp only [hs, ↓reduceIte] at hih'
            simp only [hs0, ↓reduceIte]
            show normalize n g (Op.sample :: ((y :: xs) ++ ys)) = _
            rw [hleft, hnormS, hend]
            simpa [List.cons_append] using congrArg (List.cons Op.sample) hih'

theorem normalize_barrier (n : ℕ) (g : Bool) (m : E) :
    normalize n g (barrier m) = barrier m := rfl

theorem not_splice_barrier (n : ℕ) (g : Bool) (xs : List Op) (m : E) (ys : List Op) :
    ¬ Splice n g (xs ++ barrier m) ys := by
  rintro ⟨xs0, hxs, hstate, -⟩
  have hlen : (xs ++ [Op.grind m]).length = xs0.length := by
    have hlen0 := congrArg List.length hxs
    simp [barrier] at hlen0
    have hlen1 : xs.length + 1 = xs0.length := hlen0
    simp [hlen1]
  have hcancel : xs ++ [Op.grind m] = xs0 := by
    have h2 : (xs ++ [Op.grind m]) ++ [Op.sample] = xs0 ++ [Op.sample] := by
      simpa [barrier, List.append_assoc] using hxs
    exact (List.append_inj h2 hlen).1
  have hend : endState n g xs0 = (0, true) := by
    rw [← hcancel, endState_append]
    rfl
  rw [hend] at hstate
  simp at hstate

theorem normalize_barrier_factor (n : ℕ) (g : Bool) (xs : List Op) (m : E)
    (ys : List Op) :
    normalize n g (xs ++ barrier m ++ ys) =
      normalize n g (xs ++ barrier m) ++ normalize 0 false ys := by
  have h := normalize_append_boundary n g (xs ++ barrier m) ys
  simp only [not_splice_barrier n g xs m ys, ↓reduceIte] at h
  have hend : endState n g (xs ++ barrier m) = (0, false) := by
    rw [endState_append, endState_barrier]
  simpa [hend] using h

/-- Left-stage normal form when the stage is terminated by the mandatory
separator. This is the correct stage invariant: it differs from
`normalize 0 false xs` exactly in the splice case. -/
def closedNF (m : E) (xs : List Op) : List Op :=
  normalize 0 false (xs ++ barrier m)

def NoSep (m : E) (xs : List Op) : Prop :=
  ∀ x : E, x = m → Op.grind x ∉ xs

theorem closedNF_factor (m : E) (xs : List Op) :
    closedNF m xs =
      (if Splice 0 false xs (barrier m)
        then (normalize 0 false xs).dropLast
        else normalize 0 false xs) ++ barrier m := by
  have h := normalize_append_boundary 0 false xs (barrier m)
  -- normalize at the end state of xs sends barrier m to barrier m.
  simpa [closedNF, normalize_barrier] using h

theorem normalize_no_grind {m : E} {xs : List Op} (h : Op.grind m ∉ xs)
    (n : ℕ) (g : Bool) :
    Op.grind m ∉ normalize n g xs := by
  induction xs generalizing n g with
  | nil => simp [normalize]
  | cons op xs ih =>
    cases op with
    | observe x =>
      have hxs : Op.grind m ∉ xs := fun hmem => h (List.mem_cons_of_mem _ hmem)
      simp [normalize, ih hxs]
    | grind x =>
      have hx : Op.grind m ≠ Op.grind x := by
        intro he
        apply h
        simp [he]
      have hxs : Op.grind m ∉ xs := fun hmem => h (List.mem_cons_of_mem _ hmem)
      simp [normalize, hx, ih hxs]
    | sample =>
      have hxs : Op.grind m ∉ xs := fun hmem => h (List.mem_cons_of_mem _ hmem)
      by_cases hc : g = false ∧ n = 4 ∧ xs.head?.map Op.absorbs = some true
      · rw [normalize]
        simp only [hc, ↓reduceIte]
        exact ih hxs 0 false
      · rw [normalize]
        simp only [hc, ↓reduceIte]
        simp [ih hxs]

theorem split_first_grind {m : E} {A A' R R' : List Op}
    (hA : Op.grind m ∉ A) (hA' : Op.grind m ∉ A')
    (h : A ++ (Op.grind m :: R) = A' ++ (Op.grind m :: R')) : A = A' ∧ R = R' := by
  induction A generalizing A' with
  | nil =>
    cases A' with
    | nil =>
      simp at h
      exact ⟨rfl, h⟩
    | cons b A' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at hA'
  | cons a A ih =>
    cases A' with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at hA
    | cons b A' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have hA1 : Op.grind m ∉ A := by
        simp at hA
        exact hA.2
      have hA'1 : Op.grind m ∉ A' := by
        simp at hA'
        exact hA'.2
      obtain ⟨hAA, hRR⟩ := ih hA1 hA'1 h
      exact ⟨by simp [hAA], hRR⟩

theorem split_closedNF {m : E} {xs xs' ys ys' : List Op}
    (hxs : NoSep m xs) (hxs' : NoSep m xs')
    (h : closedNF m xs ++ normalize 0 false ys =
      closedNF m xs' ++ normalize 0 false ys') :
    closedNF m xs = closedNF m xs' ∧
      normalize 0 false ys = normalize 0 false ys' := by
  have hleft : ∀ z : List Op, NoSep m z →
      Op.grind m ∉
        (if Splice 0 false z (barrier m)
          then (normalize 0 false z).dropLast
          else normalize 0 false z) := by
    intro z hz
    by_cases hs : Splice 0 false z (barrier m)
    · simp only [hs, ↓reduceIte]
      intro hmem
      exact normalize_no_grind (hz m rfl) 0 false ((List.dropLast_sublist _).subset hmem)
    · simp only [hs, ↓reduceIte]
      exact normalize_no_grind (hz m rfl) 0 false
  rw [closedNF_factor, closedNF_factor] at h
  have hsplit := split_first_grind (hleft xs hxs) (hleft xs' hxs')
    (A := if Splice 0 false xs (barrier m)
      then (normalize 0 false xs).dropLast
      else normalize 0 false xs)
    (A' := if Splice 0 false xs' (barrier m)
      then (normalize 0 false xs').dropLast
      else normalize 0 false xs')
    (R := Op.sample :: normalize 0 false ys)
    (R' := Op.sample :: normalize 0 false ys')
    (by simpa [barrier, List.append_assoc] using h)
  obtain ⟨hL, hR⟩ := hsplit
  constructor
  · rw [closedNF_factor, closedNF_factor, hL]
  · simpa using hR

/-- Reserved-separator compositional injectivity. The separator nonce `m` is
reserved for the stage boundary; stage interiors do not contain `.grind m`.
The trace determines the barrier-closed left normal form and the right-stage
normal form. It does not determine `normalize 0 false xs` in the splice case. -/
theorem result
    (π : KeccakState → KeccakState) (s0 : KeccakState)
    (m : E) (xs xs' ys ys' : List Op)
    (qs qs' : List KeccakState) (sp sp' : Sponge)
    (hxs : NoSep m xs) (hxs' : NoSep m xs')
    (h : trace π ⟨s0, [], none⟩ (xs ++ barrier m ++ ys) = (qs, some sp))
    (h' : trace π ⟨s0, [], none⟩ (xs' ++ barrier m ++ ys') = (qs', some sp'))
    (htrace : qs = qs' ∧ sp = sp') :
    closedNF m xs = closedNF m xs' ∧
      normalize 0 false ys = normalize 0 false ys' := by
  have hgoal :=
    (_root_.B_9a7deca7d89fec364c3c0c394cfe7217f9c2bb60521ae6760d99d7c4915d5197.Contribution.result
      π s0 (xs ++ barrier m ++ ys) (xs' ++ barrier m ++ ys') qs qs' sp sp' h h').mp htrace
  rw [normalize_barrier_factor, normalize_barrier_factor] at hgoal
  exact split_closedNF hxs hxs' hgoal

/-- The splice witness, stated to prevent overclaiming independent first-stage
recovery. This is the same mechanism already present in
`duplex-stage-boundary`; a checked submission should cite that prior result
rather than present this as new. -/
theorem splice_not_independent_stage_recovery (a b c d m : E) :
    normalize 0 false (([.observe a, .observe b, .observe c, .observe d, .sample]) ++ barrier m) =
      normalize 0 false ([.observe a, .observe b, .observe c, .observe d] ++ barrier m) ∧
    normalize 0 false [.observe a, .observe b, .observe c, .observe d, .sample] ≠
      normalize 0 false [.observe a, .observe b, .observe c, .observe d] := by
  constructor
  · simp [barrier, normalize, Op.absorbs]
  · intro hlen
    have := congrArg List.length hlen
    simp [normalize] at this

end Contribution

end B_2c99ddcdd542e3179faee12f6853386690aafa38ed94c95895b843fd934889f9
/- ===== end V44 ===== -/

/-! ## VT.qualifiedSplice (V#44, with V#7/V#9 inlined above) -/
namespace VT
section Splice
open B_2c99ddcdd542e3179faee12f6853386690aafa38ed94c95895b843fd934889f9.Contribution B_bde7b6f485dd2aa98d66e3e408f833145ec25c74a1b5bcd20c644e2ea0794a0e.VE

/-- VT.qualifiedSplice: one reserved marker `m`, common to both sides; `xs`, `xs'` (the left
interiors) contain no `grind m`; the right stages `ys`, `ys'` are unrestricted, so the marker may
be reused on the right. Equal logged permutation inputs and final sponge give equal barrier-closed
left normal forms and equal right normal forms. -/
theorem qualifiedSplice
    (π : KeccakState → KeccakState) (s0 : KeccakState)
    (m : E) (xs xs' ys ys' : List Op)
    (qs qs' : List KeccakState) (sp sp' : Sponge)
    (hxs : NoSep m xs) (hxs' : NoSep m xs')
    (h : trace π ⟨s0, [], none⟩ (xs ++ barrier m ++ ys) = (qs, some sp))
    (h' : trace π ⟨s0, [], none⟩ (xs' ++ barrier m ++ ys') = (qs', some sp'))
    (htrace : qs = qs' ∧ sp = sp') :
    closedNF m xs = closedNF m xs' ∧
      normalize 0 false ys = normalize 0 false ys' :=
  result π s0 m xs xs' ys ys' qs qs' sp sp' hxs hxs' h h' htrace

/-- Right-side marker reuse is permitted: the right stage may itself grind on `m`. -/
theorem qualifiedSplice_right_reuse
    (π : KeccakState → KeccakState) (s0 : KeccakState)
    (m : E) (xs xs' : List Op) (qs qs' : List KeccakState) (sp sp' : Sponge)
    (hxs : NoSep m xs) (hxs' : NoSep m xs')
    (h : trace π ⟨s0, [], none⟩ (xs ++ barrier m ++ [Op.grind m, Op.sample]) = (qs, some sp))
    (h' : trace π ⟨s0, [], none⟩ (xs' ++ barrier m ++ [Op.grind m, Op.sample]) = (qs', some sp'))
    (htrace : qs = qs' ∧ sp = sp') :
    closedNF m xs = closedNF m xs' :=
  (qualifiedSplice π s0 m xs xs' _ _ qs qs' sp sp' hxs hxs' h h' htrace).1

/-- The four-pending counterexample: without the barrier, a trailing sample after four pending
scalars is absorbed into the splice, so the first stage's normal form is not independently
recoverable (V#20, V#44). -/
theorem fourPendingCounterexample (a b c d m : E) :
    normalize 0 false ([.observe a, .observe b, .observe c, .observe d, .sample] ++ barrier m) =
      normalize 0 false ([.observe a, .observe b, .observe c, .observe d] ++ barrier m) ∧
    normalize 0 false [.observe a, .observe b, .observe c, .observe d, .sample] ≠
      normalize 0 false [.observe a, .observe b, .observe c, .observe d] :=
  splice_not_independent_stage_recovery a b c d m

end Splice
end VT

#check @VT.qualifiedSplice
#check @VT.qualifiedSplice_right_reuse
#check @VT.fourPendingCounterexample
#print axioms VT.qualifiedSplice
#print axioms VT.qualifiedSplice_right_reuse
#print axioms VT.fourPendingCounterexample
