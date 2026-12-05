import Mathlib.Data.List.Sort

/-!
# VW: proof wire format (VE-5), leanVM `crates/verifier/src/wire.rs` @ d3228718

A list-level transcription of `Proof::{to_bytes,from_bytes}`, `write_phase`, `read_phase` and `Reader`
(hashes `hash_leaf`/`hash_pair` are parameters), and universal proofs (no finite differential) that
* the reader inverts the writer on everything it accepts: `readProof b = some (p, rest) → b = toBytes p ++ rest`
  (prefix/strict reader agreement, canonicality / non-malleability);
* an accepted prefix is stable under appending bytes, hence the accepted encodings are prefix-free.
-/
namespace VW

abbrev Bytes := List UInt8

/-! ## little-endian numbers -/
def leNat : Nat → Nat → Bytes
  | 0, _ => []
  | k+1, v => UInt8.ofNat (v % 256) :: leNat k (v / 256)

def ofLE : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * ofLE bs

theorem leNat_length (k v : Nat) : (leNat k v).length = k := by
  induction k generalizing v <;> simp [leNat, *]

theorem leNat_ofLE (bs : Bytes) : leNat bs.length (ofLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := b.toNat_lt
    have h1 : (b.toNat + 256 * ofLE bs) % 256 = b.toNat := by omega
    have h2 : (b.toNat + 256 * ofLE bs) / 256 = ofLE bs := by omega
    simp [ofLE, leNat, h1, h2, ih]

theorem ofLE_lt (bs : Bytes) : ofLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [ofLE]
  | cons b bs ih =>
    have hb := b.toNat_lt
    simp only [ofLE, List.length_cons, Nat.pow_succ]
    generalize 256 ^ bs.length = P at *
    omega

theorem ofLE_leNat (k v : Nat) (h : v < 256 ^ k) : ofLE (leNat k v) = v := by
  induction k generalizing v with
  | zero => simp at h; simp [leNat, ofLE, h]
  | succ k ih =>
    have h' : v / 256 < 256 ^ k := by
      rw [Nat.pow_succ] at h; omega
    simp only [leNat, ofLE]
    rw [ih _ h']
    have : (UInt8.ofNat (v % 256)).toNat = v % 256 := by simp
    omega

def enc32 (v : Nat) : Bytes := leNat 4 v
def enc64 (v : Nat) : Bytes := leNat 8 v

/-- words of a byte string, 8 bytes each -/
def wordsOf : Nat → Bytes → List Nat
  | 0, _ => []
  | n+1, b => ofLE (b.take 8) :: wordsOf n (b.drop 8)

def encWords (ws : List Nat) : Bytes := ws.flatMap enc64

theorem encWords_wordsOf (n : Nat) (b : Bytes) (h : b.length = n * 8) :
    encWords (wordsOf n b) = b := by
  induction n generalizing b with
  | zero => simp at h; simp [wordsOf, encWords, h]
  | succ n ih =>
    have hl : (b.take 8).length = 8 := by simp; omega
    have h2 : (b.drop 8).length = n * 8 := by simp; omega
    have := ih (b.drop 8) h2
    simp only [wordsOf, encWords, List.flatMap_cons] at this ⊢
    rw [this, enc64]
    have := leNat_ofLE (b.take 8)
    rw [hl] at this
    rw [this, List.take_append_drop]

theorem wordsOf_length (n : Nat) (b : Bytes) : (wordsOf n b).length = n := by
  induction n generalizing b <;> simp [wordsOf, *]

theorem dw_length_le {α} (p : α → Bool) : ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => by simp
  | b :: t => by
    simp only [List.dropWhile_cons]
    split
    · have := dw_length_le p t; simp; omega
    · simp

theorem dw_mem {α} (p : α → Bool) {x : α} : ∀ {l : List α}, x ∈ l.dropWhile p → x ∈ l
  | [], h => by simp at h
  | b :: t, h => by
    simp only [List.dropWhile_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (dw_mem p h)
    · exact h

/-! ## adjacent de-duplication by key (`Vec::dedup_by_key`) -/
def dedupBy {α} (k : α → Nat) : List α → List α
  | [] => []
  | a :: l => a :: dedupBy k (l.dropWhile (fun x => k x == k a))
termination_by l => l.length
decreasing_by
  have := dw_length_le (p := fun x => k x == k a) l
  simp only [List.length_cons]; omega

theorem dedupBy_cons {α} (k : α → Nat) (a : α) (l : List α) :
    dedupBy k (a :: l) = a :: dedupBy k (l.dropWhile (fun x => k x == k a)) := by
  rw [dedupBy]

theorem mem_dropWhile_of {α} (p : α → Bool) {x : α} : ∀ {l : List α}, x ∈ l → p x = false →
    x ∈ l.dropWhile p
  | [], h, _ => by simp at h
  | b :: t, h, hp => by
    simp only [List.dropWhile_cons]
    split
    · rcases List.mem_cons.1 h with rfl | h
      · simp_all
      · exact mem_dropWhile_of p h hp
    · exact h

theorem dedupBy_sub {α} (k : α → Nat) : ∀ (l : List α) {y}, y ∈ dedupBy k l → y ∈ l
  | [], y, h => by simp [dedupBy] at h
  | a :: l, y, h => by
    rw [dedupBy_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := dedupBy_sub k _ h
      exact List.mem_cons_of_mem _ (dw_mem _ this)
termination_by l => l.length
decreasing_by
  have := dw_length_le (p := fun x => k x == k a) l
  simp only [List.length_cons]; omega

theorem dedupBy_cover {α} (k : α → Nat) : ∀ (l : List α) {x}, x ∈ l →
    ∃ y ∈ dedupBy k l, k y = k x
  | [], x, h => by simp at h
  | a :: l, x, h => by
    rw [dedupBy_cons]
    by_cases hk : k x = k a
    · exact ⟨a, by simp, hk.symm⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact absurd rfl hk
      · have hx : x ∈ l.dropWhile (fun x => k x == k a) :=
          mem_dropWhile_of _ h (by simpa using hk)
        obtain ⟨y, hy, hky⟩ := dedupBy_cover k _ hx
        exact ⟨y, List.mem_cons_of_mem _ hy, hky⟩
termination_by l => l.length
decreasing_by
  have := dw_length_le (p := fun x => k x == k a) l
  simp only [List.length_cons]; omega

theorem dropWhile_gt {α} (k : α → Nat) (a : α) : ∀ (l : List α),
    List.Pairwise (fun x y => k x ≤ k y) (a :: l) →
    ∀ y ∈ l.dropWhile (fun x => k x == k a), k a < k y
  | [], _, y, hy => by simp at hy
  | b :: t, hs, y, hy => by
    rw [List.pairwise_cons] at hs
    obtain ⟨ha, hs'⟩ := hs
    simp only [List.dropWhile_cons] at hy
    split at hy
    · rename_i hb
      have hb' : k b = k a := by simpa using hb
      refine dropWhile_gt k a t ?_ y hy
      rw [List.pairwise_cons] at hs' ⊢
      exact ⟨fun z hz => ha z (List.mem_cons_of_mem _ hz), hs'.2⟩
    · rename_i hb
      have hb' : k b ≠ k a := by simpa using hb
      have hab : k a < k b := lt_of_le_of_ne (ha b (by simp)) (Ne.symm hb')
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hab
      · exact lt_of_lt_of_le hab ((List.pairwise_cons.1 hs').1 y hy)

theorem dedupBy_sorted {α} (k : α → Nat) : ∀ (l : List α),
    List.Pairwise (fun x y => k x ≤ k y) l →
    List.Pairwise (fun x y => k x < k y) (dedupBy k l)
  | [], _ => by simp [dedupBy]
  | a :: l, hs => by
    rw [dedupBy_cons, List.pairwise_cons]
    refine ⟨fun y hy => ?_, ?_⟩
    · exact dropWhile_gt k a l hs y (dedupBy_sub k _ hy)
    · apply dedupBy_sorted
      exact (List.pairwise_cons.1 hs).2.sublist (List.dropWhile_suffix _).sublist
termination_by l => l.length
decreasing_by
  have := dw_length_le (p := fun x => k x == k a) l
  simp only [List.length_cons]; omega

/-! ## the data model -/
structure E where
  c0 : Nat
  c1 : Nat
deriving DecidableEq

structure Path where
  leafIndex : Nat
  leaf : List Nat
  siblings : List Bytes
deriving DecidableEq

structure Proof where
  stream : List E
  phases : List (List Path)
deriving DecidableEq

/-- `hash_leaf` and `hash_pair`, left abstract: neither decoding nor encoding depends on their values. -/
structure Hasher where
  leaf : List Nat → Bytes
  pair : Bytes → Bytes → Bytes

def MAX_PHASES := 8
def MAX_QUERIES := 256
def MAX_LEAF_WORDS := 64
def MAX_HEIGHT := 32

/-! ## `Reader`: every read is refused past the end -/
abbrev P := StateT Bytes Option

def takeN (n : Nat) : P Bytes := fun s => if n ≤ s.length then some (s.take n, s.drop n) else none
def check (c : Bool) : P Unit := fun s => if c then some ((), s) else none
def u32 : P Nat := do let b ← takeN 4; pure (ofLE b)
def hash32 : P Bytes := takeN 32
def words (n : Nat) : P (List Nat) := do let b ← takeN (n * 8); pure (wordsOf n b)

def repeatP {α} (m : P α) : Nat → P (List α)
  | 0 => pure []
  | n+1 => do let a ← m; let r ← repeatP m n; pure (a :: r)

/-! ## the writer -/
def encE (e : E) : Bytes := enc64 e.c0 ++ enc64 e.c1

def lead0 (l : List Nat) : Nat := (l.takeWhile (fun w => w == 0)).length

def distinct (ps : List Path) : List Path :=
  dedupBy Path.leafIndex (ps.mergeSort (fun a b => decide (a.leafIndex ≤ b.leafIndex)))

def zerosOf (d : List Path) : Nat := ((d.map (fun p => lead0 p.leaf)).min?).getD 0

/-- one level of `write_phase`: the siblings no other path's node gives, left to right -/
def writeLevel (d : List Path) (l : Nat) : Bytes :=
  let nodes := dedupBy Prod.fst (d.map fun p => (p.leafIndex >>> l, p.siblings.getD l []))
  nodes.flatMap fun x => if nodes.any (fun y => y.1 == (x.1 ^^^ 1)) then [] else x.2

def writePhase (ps : List Path) : Bytes :=
  let height := (ps.head?.map (fun p => p.siblings.length)).getD 0
  let leafWords := (ps.head?.map (fun p => p.leaf.length)).getD 0
  let d := distinct ps
  let z := zerosOf d
  enc32 ps.length ++ ps.flatMap (fun p => enc32 p.leafIndex) ++
    enc32 height ++ enc32 leafWords ++ enc32 (leafWords - z) ++
    d.flatMap (fun p => encWords (p.leaf.drop z)) ++
    (List.range height).flatMap (writeLevel d)

def toBytes (p : Proof) : Bytes :=
  enc32 p.stream.length ++ p.stream.flatMap encE ++
    enc32 p.phases.length ++ p.phases.flatMap writePhase

/-! ## the reader -/
def lookupK (nodes : List (Nat × Bytes)) (q : Nat) : Option Bytes :=
  (nodes.find? (fun x => x.1 == q)).map Prod.snd

/-- the sibling of node `p`: another path's node if there is one, else read from the input -/
def sibOf (nodes : List (Nat × Bytes)) (p : Nat) : P Bytes :=
  match lookupK nodes (p ^^^ 1) with
  | some s => pure s
  | none => hash32

def readSibs (nodes : List (Nat × Bytes)) : List (Nat × Bytes) → P (List (Nat × Bytes))
  | [] => pure []
  | x :: t => do let s ← sibOf nodes x.1; let r ← readSibs nodes t; pure ((x.1, s) :: r)

/-- the per-level maps `p ↦ sibling`; the parents are the BTreeMap of `p >> 1`, first insert wins -/
def readLevels (H : Hasher) : Nat → List (Nat × Bytes) → P (List (List (Nat × Bytes)))
  | 0, _ => pure []
  | h+1, nodes => do
    let assoc ← readSibs nodes nodes
    let parents := dedupBy Prod.fst ((nodes.zip assoc).map fun y =>
      (y.1.1 >>> 1, if y.1.1 % 2 == 0 then H.pair y.1.2 y.2.2 else H.pair y.2.2 y.1.2))
    let rest ← readLevels H h parents
    pure (assoc :: rest)

def getK (S : List (Nat × Bytes)) (p : Nat) : Bytes := (lookupK S p).getD []

def pick (idx : Nat) : Nat → List (List (Nat × Bytes)) → List Bytes
  | _, [] => []
  | l, S :: Ss => getK S (idx >>> l) :: pick idx (l + 1) Ss

def positions (qs : List Nat) : List Nat := dedupBy id (qs.mergeSort (fun a b => decide (a ≤ b)))

def mkDist (lw rw : Nat) (pos : List Nat) (rows : List (List Nat)) : List Path :=
  (pos.zip rows).map fun y => ⟨y.1, List.replicate (lw - rw) 0 ++ y.2, []⟩

def mkFull (Ss : List (List (Nat × Bytes))) (dist : List Path) : List Path :=
  dist.map fun p => { p with siblings := pick p.leafIndex 0 Ss }

def lookupPath (full : List Path) (q : Nat) : Path :=
  (full.find? fun p => p.leafIndex == q).getD ⟨0, [], []⟩

def readPhase (H : Hasher) : P (List Path) := do
  let count ← u32
  check (decide (count ≤ MAX_QUERIES))
  let queries ← repeatP u32 count
  let height ← u32
  let leafWords ← u32
  let rowWords ← u32
  check (decide (height ≤ MAX_HEIGHT) && decide (leafWords ≤ MAX_LEAF_WORDS) &&
    decide (rowWords ≤ leafWords) &&
    ((positions queries).getLast?.any fun last => last >>> height == 0))
  let rows ← repeatP (words rowWords) (positions queries).length
  let dist := mkDist leafWords rowWords (positions queries) rows
  check (!(decide (0 < rowWords) && dist.all fun p => p.leaf.getD (leafWords - rowWords) 0 == 0))
  let Ss ← readLevels H height (dist.map fun p => (p.leafIndex, H.leaf p.leaf))
  pure (queries.map (lookupPath (mkFull Ss dist)))

def pairs : List Nat → List E
  | a :: b :: t => ⟨a, b⟩ :: pairs t
  | _ => []

def readProof (H : Hasher) : P Proof := do
  let length ← u32
  let ws ← words (length * 2)
  let phases ← u32
  check (decide (phases ≤ MAX_PHASES))
  let ps ← repeatP (readPhase H) phases
  pure ⟨pairs ws, ps⟩

/-- `Proof::from_bytes`: exactly one proof's encoding, nothing left over -/
def fromBytes (H : Hasher) (b : Bytes) : Option Proof :=
  match readProof H b with
  | some (p, []) => some p
  | _ => none

/-! ## reader primitives: inversion by the writer, and stability under appended bytes -/
theorem bind_run {α β} (m : P α) (f : α → P β) (s : Bytes) :
    (m >>= f) s = (m s).bind (fun y => f y.1 y.2) := rfl
theorem pure_run {α} (a : α) (s : Bytes) : (pure a : P α) s = some (a, s) := rfl

def Stable {α} (m : P α) : Prop :=
  ∀ s a s' c, m s = some (a, s') → m (s ++ c) = some (a, s' ++ c)

theorem Stable.bind {α β} {m : P α} {f : α → P β} (hm : Stable m) (hf : ∀ a, Stable (f a)) :
    Stable (m >>= f) := by
  intro s b s'' c h
  rw [bind_run, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, s'⟩, h1, h2⟩ := h
  rw [bind_run, hm _ _ _ c h1]
  exact hf a _ _ _ c h2

theorem stable_pure {α} (a : α) : Stable (pure a : P α) := by
  intro s b s' c h
  simp only [pure_run, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem takeN_spec (n : Nat) {s b s'} (h : takeN n s = some (b, s')) :
    s = b ++ s' ∧ b.length = n := by
  unfold takeN at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [List.take_append_drop]; omega
  · simp at h

theorem stable_takeN (n : Nat) : Stable (takeN n) := by
  intro s b s' c h
  unfold takeN at h ⊢
  split at h
  · rename_i hn
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [if_pos (by simp; omega), List.take_append_of_le_length hn,
      List.drop_append_of_le_length hn]
  · simp at h

theorem check_spec (c : Bool) {s u s'} (h : check c s = some (u, s')) : c = true ∧ s' = s := by
  unfold check at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by assumption, h.2.symm⟩
  · simp at h

theorem stable_check (c : Bool) : Stable (check c) := by
  intro s b s' c' h
  obtain ⟨hc, rfl⟩ := check_spec c h
  simp [check, hc]

theorem u32_spec {s v s'} (h : u32 s = some (v, s')) : s = enc32 v ++ s' ∧ v < 2 ^ 32 := by
  unfold u32 at h
  rw [bind_run, Option.bind_eq_some_iff] at h
  obtain ⟨⟨b, r⟩, h1, h2⟩ := h
  obtain ⟨hs, hl⟩ := takeN_spec _ h1
  simp only [pure_run, Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  refine ⟨?_, ?_⟩
  · rw [enc32, ← hl, leNat_ofLE]; exact hs
  · have := ofLE_lt b; rw [hl] at this; simpa using this

theorem stable_u32 : Stable u32 := (stable_takeN 4).bind (fun _ => stable_pure _)
theorem stable_hash32 : Stable hash32 := stable_takeN 32
theorem stable_words (n : Nat) : Stable (words n) := (stable_takeN _).bind (fun _ => stable_pure _)

theorem hash32_spec {s b s'} (h : hash32 s = some (b, s')) : s = b ++ s' ∧ b.length = 32 :=
  takeN_spec 32 h

theorem words_spec (n : Nat) {s ws s'} (h : words n s = some (ws, s')) :
    s = encWords ws ++ s' ∧ ws.length = n := by
  unfold words at h
  rw [bind_run, Option.bind_eq_some_iff] at h
  obtain ⟨⟨b, r⟩, h1, h2⟩ := h
  obtain ⟨hs, hl⟩ := takeN_spec _ h1
  simp only [pure_run, Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨by rw [encWords_wordsOf _ _ hl]; exact hs, wordsOf_length _ _⟩

theorem repeatP_spec {α} (m : P α) (w : α → Bytes)
    (hm : ∀ {s a s'}, m s = some (a, s') → s = w a ++ s') :
    ∀ (n : Nat) {s xs s'}, repeatP m n s = some (xs, s') → s = xs.flatMap w ++ s' ∧ xs.length = n
  | 0, s, xs, s', h => by
    simp only [repeatP, pure_run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | n+1, s, xs, s', h => by
    simp only [repeatP, bind_run, Option.bind_eq_some_iff, pure_run, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨a, r⟩, h1, ⟨⟨ys, r2⟩, h2, h3⟩⟩ := h
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨e2, l2⟩ := repeatP_spec m w hm n h2
    refine ⟨?_, by simp [l2]⟩
    have e2' : r = List.flatMap w ys ++ r2 := e2
    simp [hm h1, e2']

theorem stable_repeatP {α} {m : P α} (hm : Stable m) : ∀ n, Stable (repeatP m n)
  | 0 => stable_pure _
  | n+1 => hm.bind fun _ => (stable_repeatP hm n).bind fun _ => stable_pure _

/-! ## the level loop -/
def emit (S : List (Nat × Bytes)) : Bytes :=
  S.flatMap fun x => if S.any (fun y => y.1 == (x.1 ^^^ 1)) then [] else x.2

theorem lookupK_isSome (nodes : List (Nat × Bytes)) (q : Nat) :
    (lookupK nodes q).isSome = nodes.any (fun y => y.1 == q) := by
  unfold lookupK
  rw [Option.isSome_map, Bool.eq_iff_iff]
  simp [List.find?_isSome]

theorem stable_sibOf (nodes : List (Nat × Bytes)) (p : Nat) : Stable (sibOf nodes p) := by
  unfold sibOf
  cases lookupK nodes (p ^^^ 1)
  · exact stable_hash32
  · exact stable_pure _

theorem stable_readSibs (nodes : List (Nat × Bytes)) : ∀ L, Stable (readSibs nodes L)
  | [] => stable_pure _
  | x :: t => (stable_sibOf nodes x.1).bind fun _ => (stable_readSibs nodes t).bind fun _ => stable_pure _

theorem sibOf_spec (nodes : List (Nat × Bytes)) (p : Nat) {s b s'}
    (h : sibOf nodes p s = some (b, s')) :
    s = (if (lookupK nodes (p ^^^ 1)).isSome then [] else b) ++ s' := by
  unfold sibOf at h
  cases hl : lookupK nodes (p ^^^ 1) with
  | none => rw [hl] at h; simp only [hl, Option.isSome_none]; simpa using (hash32_spec h).1
  | some v =>
    rw [hl] at h
    simp only [pure_run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [hl]

theorem readSibs_spec (nodes : List (Nat × Bytes)) : ∀ (L : List (Nat × Bytes)) {s S s'},
    readSibs nodes L s = some (S, s') →
    S.map Prod.fst = L.map Prod.fst ∧
    s = (S.flatMap fun x => if (lookupK nodes (x.1 ^^^ 1)).isSome then [] else x.2) ++ s'
  | [], s, S, s', h => by
    simp only [readSibs, pure_run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | x :: t, s, S, s', h => by
    simp only [readSibs, bind_run, Option.bind_eq_some_iff, pure_run, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨b, r⟩, h1, ⟨⟨R, r2⟩, h2, h3⟩⟩ := h
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨e1, e2⟩ := readSibs_spec nodes t h2
    have e3 := sibOf_spec nodes x.1 h1
    refine ⟨by simp [e1], ?_⟩
    have e2' : r = _ := e2
    simp only [List.flatMap_cons]
    rw [List.append_assoc, ← e2', ← e3]

theorem emit_eq (nodes S : List (Nat × Bytes)) (hk : S.map Prod.fst = nodes.map Prod.fst) :
    (S.flatMap fun x => if (lookupK nodes (x.1 ^^^ 1)).isSome then [] else x.2) = emit S := by
  unfold emit
  apply List.flatMap_congr
  intro x _
  have : (lookupK nodes (x.1 ^^^ 1)).isSome = S.any (fun y => y.1 == (x.1 ^^^ 1)) := by
    rw [lookupK_isSome, Bool.eq_iff_iff]
    simp only [List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨y, hy, e⟩
      have : y.1 ∈ S.map Prod.fst := by rw [hk]; exact List.mem_map_of_mem hy
      obtain ⟨z, hz, ez⟩ := List.mem_map.1 this
      exact ⟨z, hz, ez.trans e⟩
    · rintro ⟨y, hy, e⟩
      have : y.1 ∈ nodes.map Prod.fst := by rw [← hk]; exact List.mem_map_of_mem hy
      obtain ⟨z, hz, ez⟩ := List.mem_map.1 this
      exact ⟨z, hz, ez.trans e⟩
  rw [this]

theorem parent_keys (L S : List (Nat × Bytes)) (g : (Nat × Bytes) × (Nat × Bytes) → Bytes)
    (hk : S.map Prod.fst = L.map Prod.fst) :
    ((L.zip S).map fun y => (y.1.1 >>> 1, g y)).map Prod.fst = (L.map Prod.fst).map (· >>> 1) := by
  have hlen : L.length = S.length := by simpa using (congrArg List.length hk).symm
  have hz : (L.zip S).map Prod.fst = L := List.map_fst_zip (by omega)
  have : ((L.zip S).map fun y => (y.1.1 >>> 1, g y)).map Prod.fst =
      ((L.zip S).map Prod.fst).map (fun a => a.1 >>> 1) := by
    simp [List.map_map, Function.comp_def]
  rw [this, hz]
  simp [List.map_map, Function.comp_def]

def SortedK (nodes : List (Nat × Bytes)) : Prop := (nodes.map Prod.fst).Pairwise (· < ·)

theorem stable_readLevels (H : Hasher) : ∀ (h : Nat) (nodes : List (Nat × Bytes)),
    Stable (readLevels H h nodes)
  | 0, _ => stable_pure _
  | h+1, nodes => (stable_readSibs nodes nodes).bind fun _ =>
      (stable_readLevels H h _).bind fun _ => stable_pure _

theorem readLevels_spec (H : Hasher) : ∀ (h : Nat) (nodes : List (Nat × Bytes)) {s Ss s'},
    readLevels H h nodes s = some (Ss, s') → SortedK nodes →
    s = (Ss.flatMap emit) ++ s' ∧ Ss.length = h ∧
    ∀ j < h, ((Ss.getD j []).map Prod.fst).Pairwise (· < ·) ∧
      ∀ x, x ∈ (Ss.getD j []).map Prod.fst ↔ ∃ k ∈ nodes.map Prod.fst, k >>> j = x
  | 0, nodes, s, Ss, s', h, hs => by
    simp only [readLevels, pure_run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | h+1, nodes, s, Ss, s', hr, hs => by
    simp only [readLevels, bind_run, Option.bind_eq_some_iff, pure_run, Option.some.injEq,
      Prod.mk.injEq] at hr
    obtain ⟨⟨assoc, r⟩, h1, ⟨⟨rest, r2⟩, h2, h3⟩⟩ := hr
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨hk, e1⟩ := readSibs_spec nodes nodes h1
    rw [emit_eq nodes assoc hk] at e1
    set T := (nodes.zip assoc).map fun y =>
      (y.1.1 >>> 1, if y.1.1 % 2 == 0 then H.pair y.1.2 y.2.2 else H.pair y.2.2 y.1.2) with hT
    have hTk : T.map Prod.fst = (nodes.map Prod.fst).map (· >>> 1) :=
      parent_keys nodes assoc _ hk
    have hTs : T.Pairwise (fun x y => x.1 ≤ y.1) := by
      rw [← List.pairwise_map (f := Prod.fst) (R := fun a b => a ≤ b), hTk, List.pairwise_map]
      refine (hs.imp ?_)
      intro a b hab
      omega
    have hPs : SortedK (dedupBy Prod.fst T) := by
      unfold SortedK
      rw [List.pairwise_map]
      exact dedupBy_sorted _ _ hTs
    have hmem : ∀ x, x ∈ (dedupBy Prod.fst T).map Prod.fst ↔ x ∈ T.map Prod.fst := by
      intro x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact List.mem_map_of_mem (dedupBy_sub _ _ hy)
      · intro hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨z, hz, ez⟩ := dedupBy_cover Prod.fst _ hy
        exact List.mem_map.2 ⟨z, hz, ez⟩
    obtain ⟨e2, l2, c2⟩ := readLevels_spec H h _ h2 hPs
    refine ⟨?_, by simp [l2], ?_⟩
    · simp only [List.flatMap_cons]
      rw [List.append_assoc, ← e2, ← e1]
    · intro j hj
      cases j with
      | zero =>
        refine ⟨?_, ?_⟩
        · show List.Pairwise _ (assoc.map Prod.fst)
          unfold SortedK at hs; rw [hk]; exact hs
        · intro x
          show x ∈ assoc.map Prod.fst ↔ _
          rw [hk]; simp
      | succ j =>
        obtain ⟨c2a, c2b⟩ := c2 j (by omega)
        refine ⟨by simpa using c2a, ?_⟩
        intro x
        simp only [List.getD_cons_succ]
        rw [c2b x]
        constructor
        · rintro ⟨k, hk', rfl⟩
          rw [hmem, hTk] at hk'
          obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk'
          exact ⟨k0, hk0, by rw [← Nat.shiftRight_add, Nat.add_comm]⟩
        · rintro ⟨k0, hk0, rfl⟩
          refine ⟨k0 >>> 1, ?_, by rw [← Nat.shiftRight_add, Nat.add_comm]⟩
          rw [hmem, hTk]
          exact List.mem_map_of_mem hk0

/-! ## phase-level helpers -/
theorem repeatP_all {α} (m : P α) (Q : α → Prop)
    (hm : ∀ {s a s'}, m s = some (a, s') → Q a) :
    ∀ (n : Nat) {s xs s'}, repeatP m n s = some (xs, s') → ∀ x ∈ xs, Q x
  | 0, s, xs, s', h => by
    simp only [repeatP, pure_run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | n+1, s, xs, s', h => by
    simp only [repeatP, bind_run, Option.bind_eq_some_iff, pure_run, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨a, r⟩, h1, ⟨⟨ys, r2⟩, h2, h3⟩⟩ := h
    obtain ⟨rfl, rfl⟩ := h3
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hm h1
    · exact repeatP_all m Q hm n h2 x hx

theorem lists_eq {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  have nA : A.Nodup := hA.imp (fun h => Nat.ne_of_lt h)
  have nB : B.Nodup := hB.imp (fun h => Nat.ne_of_lt h)
  have hp : A.Perm B := (List.perm_ext_iff_of_nodup nA nB).2 h
  exact hp.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _))
    hA hB

theorem pick_length (idx : Nat) : ∀ (l : Nat) (Ss : List (List (Nat × Bytes))),
    (pick idx l Ss).length = Ss.length
  | _, [] => rfl
  | l, S :: Ss => by simp [pick, pick_length idx (l+1) Ss]

theorem pick_getD (idx : Nat) : ∀ (Ss : List (List (Nat × Bytes))) (l0 l : Nat),
    (pick idx l0 Ss).getD l [] = getK (Ss.getD l []) (idx >>> (l0 + l))
  | [], l0, l => by simp [pick, getK, lookupK]
  | S :: Ss, l0, 0 => by simp [pick]
  | S :: Ss, l0, l+1 => by
    simp only [pick, List.getD_cons_succ]
    rw [pick_getD idx Ss (l0+1) l]
    congr 2; omega

theorem lookupK_of_mem : ∀ (S : List (Nat × Bytes)), (S.map Prod.fst).Pairwise (· < ·) →
    ∀ y ∈ S, lookupK S y.1 = some y.2
  | [], _, y, hy => by simp at hy
  | x :: t, hs, y, hy => by
    rw [List.map_cons, List.pairwise_cons] at hs
    rcases List.mem_cons.1 hy with rfl | hy
    · simp [lookupK]
    · have hne : x.1 ≠ y.1 := Nat.ne_of_lt (hs.1 y.1 (List.mem_map_of_mem hy))
      have := lookupK_of_mem t hs.2 y hy
      unfold lookupK at this ⊢
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact this

theorem shr_mono {a b : Nat} (h : a ≤ b) (l : Nat) : a >>> l ≤ b >>> l := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right h

theorem writeLevel_eq (d : List Path) (Ss : List (List (Nat × Bytes))) (l : Nat)
    (hd : (d.map Path.leafIndex).Pairwise (· < ·))
    (hsib : ∀ p ∈ d, p.siblings = pick p.leafIndex 0 Ss)
    (hS : ((Ss.getD l []).map Prod.fst).Pairwise (· < ·))
    (hm : ∀ x, x ∈ (Ss.getD l []).map Prod.fst ↔ ∃ k ∈ d.map Path.leafIndex, k >>> l = x) :
    writeLevel d l = emit (Ss.getD l []) := by
  set S := Ss.getD l [] with hSdef
  set f : Path → Nat × Bytes := fun p => (p.leafIndex >>> l, p.siblings.getD l []) with hf
  set nodes := dedupBy Prod.fst (d.map f) with hn
  have hfp : ∀ p ∈ d, f p = (p.leafIndex >>> l, getK S (p.leafIndex >>> l)) := by
    intro p hp
    simp only [hf]
    rw [hsib p hp, pick_getD]; simp [hSdef]
  have hdf : (d.map f).Pairwise (fun a b => a.1 ≤ b.1) := by
    rw [List.pairwise_map]
    rw [List.pairwise_map] at hd
    exact hd.imp (fun hab => shr_mono hab.le l)
  have hnk : (nodes.map Prod.fst).Pairwise (· < ·) := by
    rw [List.pairwise_map]; exact dedupBy_sorted _ _ hdf
  have hnmem : ∀ x, x ∈ nodes.map Prod.fst ↔ x ∈ S.map Prod.fst := by
    intro x
    rw [hm x]
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (dedupBy_sub _ _ hy)
      exact ⟨p.leafIndex, List.mem_map_of_mem hp, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
      obtain ⟨z, hz, ez⟩ := dedupBy_cover Prod.fst (d.map f) (List.mem_map_of_mem hp)
      exact List.mem_map.2 ⟨z, hz, ez⟩
  have hkeys := lists_eq hnk hS hnmem
  have hA : nodes = (nodes.map Prod.fst).map (fun n => (n, getK S n)) := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id nodes]
    apply List.map_congr_left
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (dedupBy_sub _ _ hy)
    simp [hfp p hp]
  have hB : S = (S.map Prod.fst).map (fun n => (n, getK S n)) := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id S]
    apply List.map_congr_left
    intro y hy
    have := lookupK_of_mem S hS y hy
    simp [getK, this]
  have : nodes = S := by rw [hA, hkeys, ← hB]
  have key : ∀ N : List (Nat × Bytes), N = S →
      (N.flatMap fun x => if N.any (fun y => y.1 == (x.1 ^^^ 1)) then [] else x.2) = emit S := by
    rintro N rfl; rfl
  exact key nodes this

theorem lead0_replicate (k : Nat) (r : List Nat) : lead0 (List.replicate k 0 ++ r) = k + lead0 r := by
  induction k with
  | zero => simp
  | succ k ih => simp [lead0, List.replicate_succ] at ih ⊢; omega

theorem min_of (M : List Nat) (k : Nat) (h1 : ∀ x ∈ M, k ≤ x) (h2 : k ∈ M) : M.min? = some k := by
  rw [List.min?_eq_some_iff]
  exact ⟨h2, h1⟩

theorem range_flatMap {β} (f : List (Nat × Bytes) → List β) : ∀ (L : List (List (Nat × Bytes))),
    (List.range L.length).flatMap (fun l => f (L.getD l [])) = L.flatMap f
  | [] => by simp
  | S :: L => by
    have := range_flatMap f L
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Function.comp_def, List.getD_cons_zero, List.getD_cons_succ, this]
    rfl

/-! ## `distinct` of the decoded paths is the reader's list of distinct paths -/
theorem sortNat_pairwise (l : List Nat) :
    (l.mergeSort (fun a b => decide (a ≤ b))).Pairwise (fun x y => x ≤ y) := by
  have := List.pairwise_mergeSort (l := l) (le := fun a b => decide (a ≤ b))
    (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega)
  simpa using this

theorem positions_sorted (qs : List Nat) : (positions qs).Pairwise (· < ·) := by
  unfold positions
  exact dedupBy_sorted id _ (by simpa using sortNat_pairwise qs)

theorem positions_mem (qs : List Nat) (x : Nat) : x ∈ positions qs ↔ x ∈ qs := by
  unfold positions
  constructor
  · intro h
    exact (List.mergeSort_perm qs _).mem_iff.1 (dedupBy_sub _ _ h)
  · intro h
    obtain ⟨y, hy, e⟩ := dedupBy_cover id _ ((List.mergeSort_perm qs (fun a b => decide (a ≤ b))).mem_iff.2 h)
    have : y = x := e
    subst this; exact hy

theorem find_full (full : List Path) (q : Nat) (h : q ∈ full.map Path.leafIndex) :
    lookupPath full q ∈ full ∧ (lookupPath full q).leafIndex = q := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  have hs : (full.find? fun x => x.leafIndex == p.leafIndex).isSome := by
    rw [List.find?_isSome]; exact ⟨p, hp, by simp⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
  have h1 := List.mem_of_find?_eq_some hr
  have h2 := List.find?_some hr
  simp only [lookupPath, hr, Option.getD_some]
  exact ⟨h1, by simpa using h2⟩

theorem eq_of_keys (A B : List Path) (g : Nat → Path)
    (hk : A.map Path.leafIndex = B.map Path.leafIndex)
    (hA : ∀ y ∈ A, y = g y.leafIndex) (hB : ∀ y ∈ B, y = g y.leafIndex) : A = B := by
  have h1 : A = (A.map Path.leafIndex).map g := by
    rw [List.map_map]; conv_lhs => rw [← List.map_id A]
    exact List.map_congr_left hA
  have h2 : B = (B.map Path.leafIndex).map g := by
    rw [List.map_map]; conv_lhs => rw [← List.map_id B]
    exact List.map_congr_left hB
  rw [h1, h2, hk]

theorem distinct_eq (full : List Path) (qs : List Nat)
    (hF : (full.map Path.leafIndex).Pairwise (· < ·))
    (hmem : ∀ x, x ∈ full.map Path.leafIndex ↔ x ∈ qs) :
    distinct (qs.map (lookupPath full)) = full := by
  have hinj : ∀ p ∈ full, ∀ p' ∈ full, p.leafIndex = p'.leafIndex → p = p' :=
    fun p hp p' hp' h => List.inj_on_of_nodup_map (hF.imp Nat.ne_of_lt) hp hp' h
  have hfull : ∀ p ∈ full, p = lookupPath full p.leafIndex := by
    intro p hp
    obtain ⟨h1, h2⟩ := find_full full p.leafIndex (List.mem_map_of_mem hp)
    exact hinj _ hp _ h1 h2.symm
  set ps := qs.map (lookupPath full) with hps
  have hpsk : ∀ y ∈ ps, y = lookupPath full y.leafIndex := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := find_full full q ((hmem q).2 hq)
    rw [h2]
  have hsorted := List.pairwise_mergeSort (l := ps) (le := fun a b => decide (a.leafIndex ≤ b.leafIndex))
    (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega)
  have hperm := List.mergeSort_perm ps (fun a b => decide (a.leafIndex ≤ b.leafIndex))
  unfold distinct
  set D := dedupBy Path.leafIndex (ps.mergeSort fun a b => decide (a.leafIndex ≤ b.leafIndex)) with hD
  have hDs : (D.map Path.leafIndex).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact dedupBy_sorted _ _ (by simpa using hsorted)
  have hDmem : ∀ x, x ∈ D.map Path.leafIndex ↔ x ∈ full.map Path.leafIndex := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := hperm.mem_iff.1 (dedupBy_sub _ _ hy)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 this
      obtain ⟨h1, h2⟩ := find_full full q ((hmem q).2 hq)
      rw [h2]; exact (hmem q).2 hq
    · intro hx
      have hq := (hmem x).1 hx
      obtain ⟨h1, h2⟩ := find_full full x hx
      have : lookupPath full x ∈ ps.mergeSort (fun a b => decide (a.leafIndex ≤ b.leafIndex)) :=
        hperm.mem_iff.2 (List.mem_map_of_mem hq)
      obtain ⟨z, hz, ez⟩ := dedupBy_cover Path.leafIndex _ this
      exact List.mem_map.2 ⟨z, hz, by rw [ez, h2]⟩
  have hkeys := lists_eq hDs hF hDmem
  exact eq_of_keys D full (lookupPath full) hkeys
    (fun y hy => hpsk y (hperm.mem_iff.1 (dedupBy_sub _ _ hy))) hfull

/-! ## the zero words -/
theorem lead0_nonzero (a : Nat) (r : List Nat) (h : a ≠ 0) : lead0 (a :: r) = 0 := by
  simp [lead0, h]

theorem zeros_eq (lw rw : Nat) (rows : List (List Nat)) (hrows : ∀ r ∈ rows, r.length = rw)
    (hne : rows ≠ [])
    (hchk : 0 < rw → ∃ r ∈ rows, (List.replicate (lw - rw) 0 ++ r).getD (lw - rw) 0 ≠ 0) :
    (((rows.map fun r => List.replicate (lw - rw) 0 ++ r).map lead0).min?).getD 0 = lw - rw := by
  have hmin : ((rows.map fun r => List.replicate (lw - rw) 0 ++ r).map lead0).min? = some (lw - rw) := by
    apply min_of
    · intro x hx
      simp only [List.map_map, List.mem_map, Function.comp_def] at hx
      obtain ⟨r, _, rfl⟩ := hx
      rw [lead0_replicate]; omega
    · simp only [List.map_map, List.mem_map, Function.comp_def]
      by_cases hr : 0 < rw
      · obtain ⟨r, hr1, hr2⟩ := hchk hr
        refine ⟨r, hr1, ?_⟩
        rw [lead0_replicate]
        have hlen := hrows r hr1
        cases r with
        | nil => simp at hlen; omega
        | cons a t =>
          have : a ≠ 0 := by
            intro h0
            have e : (List.replicate (lw - rw) 0 ++ a :: t).getD (lw - rw) 0 = a := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
            exact hr2 (by rw [e, h0])
          rw [lead0_nonzero a t this]; simp
      · obtain ⟨r, hr1⟩ := List.exists_mem_of_ne_nil _ hne
        refine ⟨r, hr1, ?_⟩
        have hlen : r.length = 0 := by have := hrows r hr1; omega
        have : r = [] := List.eq_nil_of_length_eq_zero hlen
        subst this
        simp [lead0]
  rw [hmin]; rfl

theorem mkDist_index (lw rw : Nat) (pos : List Nat) (rows : List (List Nat))
    (h : rows.length = pos.length) : (mkDist lw rw pos rows).map Path.leafIndex = pos := by
  simp only [mkDist, List.map_map, Function.comp_def]
  exact List.map_fst_zip (by omega)

theorem mkDist_leaf (lw rw : Nat) (pos : List Nat) (rows : List (List Nat))
    (h : rows.length = pos.length) :
    (mkDist lw rw pos rows).map Path.leaf = rows.map (fun r => List.replicate (lw - rw) 0 ++ r) := by
  have : (pos.zip rows).map Prod.snd = rows := List.map_snd_zip (by omega)
  simp only [mkDist, List.map_map, Function.comp_def]
  conv_rhs => rw [← this]
  simp [List.map_map, Function.comp_def]

theorem mkFull_index (Ss) (D : List Path) : (mkFull Ss D).map Path.leafIndex = D.map Path.leafIndex := by
  simp [mkFull, List.map_map, Function.comp_def]

theorem mkFull_leaf (Ss) (D : List Path) : (mkFull Ss D).map Path.leaf = D.map Path.leaf := by
  simp [mkFull, List.map_map, Function.comp_def]

theorem mkFull_sib (Ss) (D : List Path) : ∀ p ∈ mkFull Ss D, p.siblings = pick p.leafIndex 0 Ss := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
  rfl

theorem stable_readPhase (H : Hasher) : Stable (readPhase H) := by
  unfold readPhase
  exact stable_u32.bind fun _ => (stable_check _).bind fun _ =>
    (stable_repeatP stable_u32 _).bind fun _ => stable_u32.bind fun _ => stable_u32.bind fun _ =>
    stable_u32.bind fun _ => (stable_check _).bind fun _ =>
    (stable_repeatP (stable_words _) _).bind fun _ => (stable_check _).bind fun _ =>
    (stable_readLevels H _ _).bind fun _ => stable_pure _

theorem readPhase_spec (H : Hasher) {s ps s'} (h : readPhase H s = some (ps, s')) :
    s = writePhase ps ++ s' := by
  unfold readPhase at h
  simp only [bind_run, Option.bind_eq_some_iff, pure_run, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨count, s1⟩, hc, ⟨⟨u1, s1'⟩, hck1, ⟨⟨qs, s2⟩, hq, ⟨⟨height, s3⟩, hh, ⟨⟨lw, s4⟩, hl,
    ⟨⟨rw, s5⟩, hr, ⟨⟨u2, s5'⟩, hck2, ⟨⟨rows, s6⟩, hrows, ⟨⟨u3, s6'⟩, hck3, ⟨⟨Ss, s7⟩, hlev, hfin⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := h
  obtain ⟨rfl, rfl⟩ := hfin
  obtain ⟨c1, rfl⟩ := check_spec _ hck1
  obtain ⟨c2, rfl⟩ := check_spec _ hck2
  obtain ⟨c3, rfl⟩ := check_spec _ hck3
  obtain ⟨e0, _⟩ := u32_spec hc
  obtain ⟨e1, l1⟩ := repeatP_spec u32 enc32 (fun h => (u32_spec h).1) count hq
  obtain ⟨e2, _⟩ := u32_spec hh
  obtain ⟨e3, _⟩ := u32_spec hl
  obtain ⟨e4, _⟩ := u32_spec hr
  obtain ⟨e5, l5⟩ := repeatP_spec (words rw) encWords (fun h => (words_spec rw h).1) _ hrows
  have hrl : ∀ r ∈ rows, r.length = rw :=
    repeatP_all (words rw) (fun r => r.length = rw) (fun h => (words_spec rw h).2) _ hrows
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
  obtain ⟨⟨⟨_, _⟩, hrle⟩, hlast⟩ := c2
  have hpne : positions qs ≠ [] := by
    intro h0; rw [h0] at hlast; simp at hlast
  set dist := mkDist lw rw (positions qs) rows with hdist
  have hDi : dist.map Path.leafIndex = positions qs := mkDist_index _ _ _ _ l5
  have hDl : dist.map Path.leaf = rows.map (fun r => List.replicate (lw - rw) 0 ++ r) :=
    mkDist_leaf _ _ _ _ l5
  have hsorted := positions_sorted qs
  have hnodes : SortedK (dist.map fun p => (p.leafIndex, H.leaf p.leaf)) := by
    unfold SortedK
    have : (dist.map fun p => (p.leafIndex, H.leaf p.leaf)).map Prod.fst = dist.map Path.leafIndex := by
      simp [List.map_map, Function.comp_def]
    rw [this, hDi]; exact hsorted
  obtain ⟨e6, l6, c6⟩ := readLevels_spec H height _ hlev hnodes
  set F := mkFull Ss dist with hF
  have hFi : F.map Path.leafIndex = positions qs := by rw [hF, mkFull_index, hDi]
  have hFs : (F.map Path.leafIndex).Pairwise (· < ·) := by rw [hFi]; exact hsorted
  have hFm : ∀ x, x ∈ F.map Path.leafIndex ↔ x ∈ qs := by
    intro x; rw [hFi]; exact positions_mem qs x
  have hdis := distinct_eq F qs hFs hFm
  -- qs is non-empty
  obtain ⟨q0, qt, hqs⟩ : ∃ q0 qt, qs = q0 :: qt := by
    cases qs with
    | nil => simp [positions, dedupBy] at hpne
    | cons a t => exact ⟨a, t, rfl⟩
  have hq0 : q0 ∈ F.map Path.leafIndex := (hFm q0).2 (by simp [hqs])
  obtain ⟨hq0m, hq0i⟩ := find_full F q0 hq0
  have hsl : (lookupPath F q0).siblings.length = height := by
    rw [mkFull_sib Ss dist _ hq0m, pick_length]; exact l6
  have hll : (lookupPath F q0).leaf.length = lw := by
    have : (lookupPath F q0).leaf ∈ F.map Path.leaf := List.mem_map_of_mem hq0m
    rw [hF, mkFull_leaf, hDl] at this
    obtain ⟨r, hr1, hr2⟩ := List.mem_map.1 this
    rw [← hr2]; simp [hrl r hr1]; omega
  have hz : zerosOf F = lw - rw := by
    unfold zerosOf
    have : F.map (fun p => lead0 p.leaf) = ((rows.map fun r => List.replicate (lw - rw) 0 ++ r).map lead0) := by
      rw [← hDl, ← mkFull_leaf Ss dist, List.map_map]; rfl
    rw [this]
    refine zeros_eq lw rw rows hrl ?_ ?_
    · have : rows.length = (positions qs).length := l5
      intro h0; rw [h0] at this; simp at this; exact hpne (List.length_eq_zero_iff.1 this.symm)
    · intro hr0
      by_contra hcon
      push Not at hcon
      apply (by simpa [hr0] using c3 : ¬ dist.all (fun p => p.leaf.getD (lw - rw) 0 == 0) = true)
      simp only [List.all_eq_true, hdist, mkDist, List.mem_map]
      rintro p ⟨y, hy, rfl⟩
      have := hcon y.2 (List.of_mem_zip hy).2
      show ((List.replicate (lw - rw) 0 ++ y.2).getD (lw - rw) 0 == 0) = true
      rw [this]; rfl
  have hrowsb : F.flatMap (fun p => encWords (p.leaf.drop (lw - rw))) = rows.flatMap encWords := by
    have : F.flatMap (fun p => encWords (p.leaf.drop (lw - rw))) =
        ((F.map Path.leaf).map (List.drop (lw - rw))).flatMap encWords := by
      simp [List.flatMap_map, List.map_map, Function.comp_def]
    rw [this, hF, mkFull_leaf, hDl, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id rows]
    apply List.map_congr_left
    intro r _
    simp [Function.comp_def, List.drop_left']
  have hlev : (List.range height).flatMap (writeLevel F) = Ss.flatMap emit := by
    rw [← l6, ← range_flatMap emit Ss]
    apply List.flatMap_congr
    intro l hl
    have hl' : l < height := by rw [← l6]; exact List.mem_range.1 hl
    obtain ⟨cs, cm⟩ := c6 l hl'
    apply writeLevel_eq F Ss l hFs (mkFull_sib Ss dist) cs
    intro x
    rw [cm x]
    simp only [List.map_map, Function.comp_def]
    rw [show (fun x : Path => x.leafIndex) = Path.leafIndex from rfl, hDi, ← hFi]
  have hidx : (qs.map (lookupPath F)).flatMap (fun p => enc32 p.leafIndex) = qs.flatMap enc32 := by
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro q hq
    rw [(find_full F q ((hFm q).2 hq)).2]
  unfold writePhase
  simp only [hqs, List.map_cons, List.head?_cons, Option.map_some, Option.getD_some, hsl, hll] at *
  rw [hdis, hz, hrowsb, hlev]
  have hlen : (lookupPath F q0 :: List.map (lookupPath F) qt).length = count := by
    simpa using l1
  have e1' : s1' = List.flatMap enc32 (q0 :: qt) ++ s2 := e1
  have e2' : s2 = enc32 height ++ s3 := e2
  have e3' : s3 = enc32 lw ++ s4 := e3
  have e4' : s4 = enc32 rw ++ s5' := e4
  have e5' : s5' = List.flatMap encWords rows ++ s6' := e5
  have e6' : s6' = List.flatMap emit Ss ++ s7 := e6
  rw [hidx, hlen, show lw - (lw - rw) = rw by omega, e0, e1', e2', e3', e4', e5', e6']
  simp only [List.append_assoc]

/-! ## the whole proof -/
theorem pairs_spec : ∀ (n : Nat) (ws : List Nat), ws.length = 2 * n →
    (pairs ws).length = n ∧ (pairs ws).flatMap encE = encWords ws
  | 0, ws, h => by
    have : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [pairs, encWords]
  | n+1, [], h => by simp at h
  | n+1, [a], h => by exfalso; simp at h; omega
  | n+1, a :: b :: t, h => by
    have := pairs_spec n t (by simp at h; omega)
    refine ⟨by simp [pairs, this.1], ?_⟩
    simp only [pairs, List.flatMap_cons, this.2, encWords, encE]
    simp

theorem stable_readProof (H : Hasher) : Stable (readProof H) := by
  unfold readProof
  exact stable_u32.bind fun _ => (stable_words _).bind fun _ => stable_u32.bind fun _ =>
    (stable_check _).bind fun _ => (stable_repeatP (stable_readPhase H) _).bind fun _ =>
    stable_pure _

/-- prefix reader agreement: whatever the reader accepts, the writer re-emits, up to the unread rest -/
theorem readProof_spec (H : Hasher) {s p s'} (h : readProof H s = some (p, s')) :
    s = toBytes p ++ s' := by
  unfold readProof at h
  simp only [bind_run, Option.bind_eq_some_iff, pure_run, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨len, s1⟩, h1, ⟨⟨ws, s2⟩, h2, ⟨⟨np, s3⟩, h3, ⟨⟨u, s3'⟩, h4, ⟨⟨ps, s4⟩, h5, hfin⟩⟩⟩⟩⟩ := h
  obtain ⟨rfl, rfl⟩ := hfin
  obtain ⟨c, rfl⟩ := check_spec _ h4
  obtain ⟨e1, _⟩ := u32_spec h1
  obtain ⟨e2, l2⟩ := words_spec _ h2
  obtain ⟨e3, _⟩ := u32_spec h3
  obtain ⟨e5, l5⟩ := repeatP_spec (readPhase H) writePhase (fun h => readPhase_spec H h) _ h5
  obtain ⟨pl, pe⟩ := pairs_spec len ws (by omega)
  have e2' : s1 = encWords ws ++ s2 := e2
  have e3' : s2 = enc32 np ++ s3' := e3
  have e5' : s3' = ps.flatMap writePhase ++ s4 := e5
  unfold toBytes
  simp only [pl, pe, l5]
  rw [e1, e2', e3', e5']
  simp only [List.append_assoc]

/-- `Proof::from_bytes` is the strict reading: the accepted proof's one encoding is the input. -/
theorem strict_refines (H : Hasher) {b p} (h : fromBytes H b = some p) : toBytes p = b := by
  unfold fromBytes at h
  split at h
  · rename_i q hq
    simp only [Option.some.injEq] at h
    subst h
    have := readProof_spec H hq
    simpa using this.symm
  · simp at h

/-- non-malleability / canonicality: at most one byte string decodes to a given proof -/
theorem canonical (H : Hasher) {b₁ b₂ p} (h₁ : fromBytes H b₁ = some p) (h₂ : fromBytes H b₂ = some p) :
    b₁ = b₂ := by
  rw [← strict_refines H h₁, ← strict_refines H h₂]

/-- a prefix reading is unaffected by what follows -/
theorem read_append (H : Hasher) {b p r} (c : Bytes) (h : readProof H b = some (p, r)) :
    readProof H (b ++ c) = some (p, r ++ c) := stable_readProof H _ _ _ _ h

theorem strict_iff_prefix (H : Hasher) (b : Bytes) (p : Proof) :
    fromBytes H b = some p ↔ readProof H b = some (p, []) := by
  unfold fromBytes
  constructor
  · intro h
    split at h
    · rename_i q hq; simp only [Option.some.injEq] at h; subst h; exact hq
    · simp at h
  · intro h; simp [h]

/-- prefix freedom: no accepted encoding is a proper prefix of another -/
theorem prefix_free (H : Hasher) {b₁ b₂ : Bytes} {p₁ p₂}
    (h₁ : fromBytes H b₁ = some p₁) (h₂ : fromBytes H b₂ = some p₂) (hp : b₁ <+: b₂) :
    b₁ = b₂ ∧ p₁ = p₂ := by
  obtain ⟨c, rfl⟩ := hp
  rw [strict_iff_prefix] at h₁ h₂
  have := read_append H c h₁
  rw [h₂] at this
  simp only [List.nil_append, Option.some.injEq, Prod.mk.injEq] at this
  obtain ⟨rfl, hc⟩ := this
  have : c = [] := hc.symm
  subst this
  simp

/-- writer agreement on decodable proofs: re-reading the writer's output returns the proof -/
theorem writer_refines (H : Hasher) {b p} (h : fromBytes H b = some p) :
    fromBytes H (toBytes p) = some p := by
  rw [strict_refines H h]; exact h

theorem writer_refines_iff (H : Hasher) (p : Proof) :
    fromBytes H (toBytes p) = some p ↔ ∃ b, fromBytes H b = some p :=
  ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => writer_refines H h⟩

/-- `VW.result`: the board's statement over the transcribed pinned `wire.rs` (hashes arbitrary) -/
theorem result (H : Hasher) :
    (∀ {b p}, fromBytes H b = some p → toBytes p = b) ∧
    (∀ {b₁ b₂ : Bytes} {p₁ p₂}, fromBytes H b₁ = some p₁ → fromBytes H b₂ = some p₂ →
      b₁ <+: b₂ → b₁ = b₂) :=
  ⟨fun h => strict_refines H h, fun h1 h2 hp => (prefix_free H h1 h2 hp).1⟩

end VW

