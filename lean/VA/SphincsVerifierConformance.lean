import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Positivity

namespace VA

abbrev Byte := Fin 256
abbrev Bytes (n : Nat) := Fin n → Byte
abbrev Digest := Bytes 16
abbrev Word := Fin (256 ^ 4)
abbrev TreeWord := Fin (256 ^ 8)

-- Typed concatenation and row-major flattening, with actual inverses.
def concat {n m : Nat} {α : Type} : ((Fin n → α) × (Fin m → α)) ≃ (Fin (n+m) → α) where
  toFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  invFun f := (fun i => f (finSumFinEquiv (.inl i)), fun i => f (finSumFinEquiv (.inr i)))
  left_inv p := by ext i <;> simp
  right_inv f := by
    funext i
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp

def flatten {n m : Nat} {α : Type} : (Fin n → Fin m → α) ≃ (Fin (n*m) → α) where
  toFun f i := f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun f i j := f (finProdFinEquiv (i,j))
  left_inv f := by funext i j; simp
  right_inv f := by
    funext i
    obtain ⟨⟨j,k⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp

infixr:65 " ++ᵇ " => fun a b => concat (a,b)

-- Types.lean:36–42. Split off the least significant byte after the prefix.
def be : (n : Nat) → Fin (256^n) ≃ Bytes n
  | 0 => {
      toFun := fun _ i => i.elim0
      invFun := fun _ => 0
      left_inv := fun x => Subsingleton.elim (α := Fin 1) _ x
      right_inv := fun _ => funext fun i => i.elim0 }
  | n+1 => (finProdFinEquiv.symm.trans ((be n).prodCongr (Equiv.funUnique (Fin 1) Byte).symm)).trans concat

def bytes {n : Nat} (b : Bytes n) : List Byte := List.ofFn b

def read {n m : Nat} (b : Bytes n) (offset : Nat) (h : offset + m ≤ n) : Bytes m :=
  fun i => b ⟨offset + i, by omega⟩

-- Verify.lean:24–52, Fors.lean:27–33, Types.lean:98–140.
inductive Layer | bottom | middle | top
  deriving DecidableEq

def Layer.number : Layer → Fin 3
  | .bottom => 0
  | .middle => 1
  | .top => 2

def Layer.height : Layer → Nat
  | .bottom | .middle => 8
  | .top => 10

def Layer.below : Layer → Nat
  | .bottom => 0
  | .middle => 8
  | .top => 16

structure PublicKey where
  seed : Digest
  root : Digest

structure Opening where
  secret : Digest
  path : Fin 10 → Digest

structure LayerSignature (h : Nat) where
  counter : Word
  chainValues : Fin 64 → Digest
  path : Fin h → Digest

structure Signature where
  randomizer : Digest
  fors : Fin 24 → Opening
  bottom : LayerSignature 8
  middle : LayerSignature 8
  top : LayerSignature 10

-- Serialization.lean:38–69, 85–144. The products follow the wire order.
def concatCodecs (a : α ≃ Bytes n) (b : β ≃ Bytes m) : (α × β) ≃ Bytes (n+m) :=
  (a.prodCongr b).trans concat

def openingCodec : Opening ≃ Bytes 176 :=
  (Equiv.mk (fun o => (o.secret,o.path)) (fun p => ⟨p.1,p.2⟩)
    (fun _ => rfl) (fun _ => rfl)).trans (concatCodecs (Equiv.refl Digest) flatten)

def forsCodec : (Fin 24 → Opening) ≃ Bytes 4224 :=
  (Equiv.piCongrRight fun _ => openingCodec).trans flatten

def layerCodec (h : Nat) : LayerSignature h ≃ Bytes (4 + (64*16 + h*16)) :=
  (Equiv.mk (fun s => (s.counter,s.chainValues,s.path)) (fun p => ⟨p.1,p.2.1,p.2.2⟩)
    (fun _ => rfl) (fun _ => rfl)).trans (concatCodecs (be 4) (concatCodecs flatten flatten))

def signatureCodec : Signature ≃ Bytes 7740 :=
  (Equiv.mk (fun s => (s.randomizer,s.fors,s.bottom,s.middle,s.top))
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)).trans
    (concatCodecs (Equiv.refl Digest) (concatCodecs forsCodec
      (concatCodecs (layerCodec 8) (concatCodecs (layerCodec 8) (layerCodec 10)))))

def encodeSignature (s : Signature) : List Byte := bytes (signatureCodec s)

def decodeSignature (bs : List Byte) : Option Signature :=
  if h : bs.length = 7740 then
    let a := bs.toArray
    some (signatureCodec.symm fun i => a[i.val]'(by simp [a, h]))
  else none

def CodecAgreement : Prop :=
  (∀ s, decodeSignature (encodeSignature s) = some s) ∧
  (∀ bs s, decodeSignature bs = some s ↔ bs.length = 7740 ∧ encodeSignature s = bs) ∧
  (∀ s,
    read (signatureCodec s) 0 (m := 16) (by decide) = s.randomizer ∧
    read (signatureCodec s) 16 (m := 4224) (by decide) = forsCodec s.fors ∧
    read (signatureCodec s) 4240 (m := 1156) (by decide) = layerCodec 8 s.bottom ∧
    read (signatureCodec s) 5396 (m := 1156) (by decide) = layerCodec 8 s.middle ∧
    read (signatureCodec s) 6552 (m := 1188) (by decide) = layerCodec 10 s.top)

-- Address.lean:38–52, 79–153. The high word of the 96-bit tree field is zero.
inductive Tag
  | chain | wotsPk | tree | forsTree | forsRoots | wotsPrf | forsPrf | encoding
  deriving DecidableEq

def Tag.code : Tag → Word
  | .chain => 0 | .wotsPk => 1 | .tree => 2 | .forsTree => 3
  | .forsRoots => 4 | .wotsPrf => 5 | .forsPrf => 6 | .encoding => 7

structure Address where
  layer : Fin 3
  tree : TreeWord
  tag : Tag
  keyPair : Word
  word2 : Word
  word3 : Word
  deriving DecidableEq

def Address.encode (a : Address) : Bytes 32 :=
  be 4 ⟨a.layer, by have := a.layer.isLt; omega⟩ ++ᵇ
  (be 4 0 ++ᵇ be 8 a.tree ++ᵇ be 4 a.tag.code ++ᵇ
    be 4 a.keyPair ++ᵇ be 4 a.word2 ++ᵇ be 4 a.word3)

def keyAddress (tag : Tag) (layer : Layer) (idx word2 word3 : Nat) : Address :=
  ⟨layer.number, Fin.ofNat _ (idx / 2^(layer.below + layer.height)), tag,
    Fin.ofNat _ (idx / 2^layer.below % 2^layer.height), Fin.ofNat _ word2, Fin.ofNat _ word3⟩

def nodeAddress (tag : Tag) (layer : Layer) (idx z j : Nat) : Address :=
  let a := keyAddress tag layer idx z j
  if tag = .tree then { a with keyPair := 0 } else a

-- Digest.lean:62–85, TweakableHash.lean:59–75.
def hMsgInput (r : Digest) (pk : PublicKey) (msg : Bytes 32) (i : Fin 2) : Bytes 84 :=
  r ++ᵇ pk.seed ++ᵇ pk.root ++ᵇ msg ++ᵇ be 4 ⟨i, by have := i.isLt; omega⟩

def tweakInput {n : Nat} (seed : Digest) (a : Address) (p : Bytes n) : Bytes (16 + (32+n)) :=
  seed ++ᵇ a.encode ++ᵇ p

-- Verify.lean:98–120. FORS leaves and nodes share type 3, but their
-- payload widths differ. The layer word separates the three hypertree folds.
inductive VerifyRole
  | message (block : Fin 2)
  | forsLeaf | forsNode | forsRoots
  | encoding (layer : Layer) | chain (layer : Layer)
  | wotsPk (layer : Layer) | fold (layer : Layer)

def VerifyRole.domain : VerifyRole → Fin 2 ⊕ (Nat × Tag × Fin 3)
  | .message i => .inl i
  | .forsLeaf => .inr (16, .forsTree, 0)
  | .forsNode => .inr (32, .forsTree, 0)
  | .forsRoots => .inr (384, .forsRoots, 0)
  | .encoding l => .inr (20, .encoding, l.number)
  | .chain l => .inr (16, .chain, l.number)
  | .wotsPk l => .inr (1024, .wotsPk, l.number)
  | .fold l => .inr (32, .tree, l.number)

def VerifyRole.HasInput (r : VerifyRole) (input : List Byte) : Prop :=
  match r.domain with
  | .inl i => ∃ rho pk msg, bytes (hMsgInput rho pk msg i) = input
  | .inr (n, tag, l) => ∃ (seed : Digest) (a : Address) (p : Bytes n),
      a.tag = tag ∧ a.layer = l ∧ bytes (tweakInput seed a p) = input

def RoleSeparation : Prop :=
  Function.Injective Address.encode ∧
  (∀ r r' input, VerifyRole.HasInput r input → VerifyRole.HasInput r' input → r = r') ∧
  (∀ {n m} seed seed' a a' (p : Bytes n) (p' : Bytes m),
    bytes (tweakInput seed a p) = bytes (tweakInput seed' a' p') → n = m ∧ a = a') ∧
  (∀ (k k' : Fin 24) z j j', j < 2^(10-z) → j' < 2^(10-z) →
    k.val * 2^(10-z) + j = k'.val * 2^(10-z) + j' → k = k' ∧ j = j')

-- Count the actual ordered inputs at the Keccak-256 rate of 136 bytes.
def traceCost (qs : List (List Byte)) : Nat × Nat :=
  (qs.length, (qs.map fun q => q.length / 136 + 1).sum)

structure Counted (α : Type) where
  value : α
  trace : List (List Byte)

def Counted.cost (r : Counted α) : Nat × Nat := traceCost r.trace

instance : Monad Counted where
  pure a := ⟨a, []⟩
  bind x f :=
    let y := f x.value
    ⟨y.value, x.trace ++ y.trace⟩

@[simp] theorem pure_value (x : α) : (pure x : Counted α).value = x := rfl
@[simp] theorem bind_value (x : Counted α) (f : α → Counted β) :
    (x >>= f).value = (f x.value).value := rfl

@[simp] theorem pure_trace (x : α) : (pure x : Counted α).trace = [] := rfl
@[simp] theorem traceCost_nil : traceCost [] = (0,0) := rfl

@[simp] theorem pure_cost (x : α) : (pure x : Counted α).cost = (0,0) := rfl
@[simp] theorem bind_cost (x : Counted α) (f : α → Counted β) :
    (x >>= f).cost = (x.cost.1 + (f x.value).cost.1, x.cost.2 + (f x.value).cost.2) := by
  change traceCost (x.trace ++ (f x.value).trace) = _
  simp [Counted.cost, traceCost]

abbrev Oracle := List Byte → Vector Byte 32

def query (H : Oracle) (input : Bytes n) : Counted (Bytes 32) :=
  let bs := bytes input
  let out := H bs
  ⟨fun i => out[i], [bs]⟩

@[simp] theorem query_cost (H : Oracle) (input : Bytes n) :
    (query H input).cost = (1, n / 136 + 1) := by simp [query, bytes, Counted.cost, traceCost]

def th (H : Oracle) (seed : Digest) (a : Address) (p : Bytes n) : Counted Digest := do
  let out ← query H (tweakInput seed a p)
  return read out 0 (by decide)

@[simp] theorem th_cost (H : Oracle) (seed : Digest) (a : Address) (p : Bytes n) :
    (th H seed a p).cost = (1, (48+n) / 136 + 1) := by
  simp [th, ← Nat.add_assoc]

-- Digest.lean:72–85, 89–147. Keep 32 bytes of block zero and two of block one.
def hMsg (H : Oracle) (r : Digest) (pk : PublicKey) (msg : Bytes 32) : Counted (Bytes 34) := do
  let x ← query H (hMsgInput r pk msg 0)
  let y ← query H (hMsgInput r pk msg 1)
  return x ++ᵇ read y 0 (m := 2) (by decide)

def msbBit (d : Bytes 34) (p : Nat) : Nat :=
  if h : p / 8 < 34 then
    (d ⟨p / 8, h⟩).val / 2^(7 - p % 8) % 2
  else 0

def forsLeaf (d : Bytes 34) (k : Fin 24) : Nat :=
  (List.range 10).foldl (fun acc j => 2 * acc + msbBit d (10*k.val+j)) 0

def digestIndex (d : Bytes 34) : Nat :=
  ((be 3).symm (read d 30 (by decide))).val % 2^18 * 256 + (d 33).val

-- Same order as ofFnInOrder in Digest.lean:72–76 and Fors.lean:159–163.
def gather {α : Type} : (n : Nat) → (Fin n → Counted α) → Counted (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n+1, f => do
    let x ← f 0
    let xs ← gather n (fun i => f i.succ)
    return fun (i : Fin (n+1)) =>
      if h : i.val = 0 then x else xs ⟨i.val - 1, by have := i.isLt; omega⟩

theorem gather_cost {α : Type} (n : Nat) (f : Fin n → Counted α) :
    (gather n f).cost = (∑ i, (f i).cost.1, ∑ i, (f i).cost.2) := by
  induction n with
  | zero => simp [gather]
  | succ n ih => simp [gather, ih, Fin.sum_univ_succ]

-- Fors.lean:149–163 and Tree.lean:89–94. Select left and right with
-- the current leaf/node parity, and address the parent at (z+1,j/2).
def climb (node : Nat → Nat → Bytes 32 → Counted Digest) :
    Nat → Nat → Digest → List Digest → Counted Digest
  | _, _, cur, [] => pure cur
  | z, j, cur, sibling :: rest => do
    let children : Bytes 32 :=
      if j % 2 = 0 then cur ++ᵇ sibling else sibling ++ᵇ cur
    let parent ← node (z+1) (j/2) children
    climb node (z+1) (j/2) parent rest

theorem climb_cost (node : Nat → Nat → Bytes 32 → Counted Digest)
    (h : ∀ z j p, (node z j p).cost = (1,1))
    (z j : Nat) (cur : Digest) (path : List Digest) :
    (climb node z j cur path).cost = (path.length, path.length) := by
  induction path generalizing z j cur with
  | nil => rfl
  | cons s rest ih => simp [climb, h, ih, Nat.add_comm]

def globalFors (k : Fin 24) (z j : Nat) : Nat := k.val * 2^(10-z) + j

def recoverOpening (H : Oracle) (pk : PublicKey) (idx : Nat) (k : Fin 24) (s : Nat)
    (o : Opening) : Counted Digest := do
  let leaf ← th H pk.seed (nodeAddress .forsTree .bottom idx 0 (globalFors k 0 s)) o.secret
  climb (fun z j p => th H pk.seed (nodeAddress .forsTree .bottom idx z (globalFors k z j)) p)
    0 s leaf (List.ofFn o.path)

@[simp] theorem recoverOpening_cost (H : Oracle) (pk : PublicKey) (idx : Nat) (k : Fin 24)
    (s : Nat) (o : Opening) : (recoverOpening H pk idx k s o).cost = (11,11) := by
  simp [recoverOpening, climb_cost _ (fun z j p => th_cost H pk.seed _ p)]

def recoverFors (H : Oracle) (pk : PublicKey) (d : Bytes 34) (openings : Fin 24 → Opening) :
    Counted Digest := do
  let idx := digestIndex d
  let roots ← gather 24 fun k => recoverOpening H pk idx k (forsLeaf d k) (openings k)
  th H pk.seed (keyAddress .forsRoots .bottom idx 0 0) (flatten roots)

@[simp] theorem recoverFors_cost (H : Oracle) (pk : PublicKey) (d : Bytes 34)
    (openings : Fin 24 → Opening) :
    (recoverFors H pk d openings).cost = (265,268) := by
  simp [recoverFors, gather_cost]

-- Encoding.lean:29–65. Ots.lean:49–66, 82–89, 131–143.
def digits (d : Digest) (i : Fin 64) : Fin 4 :=
  ⟨(d ⟨i.val / 4, by have := i.isLt; omega⟩).val / 2^(6-2*(i.val%4)) % 4, by omega⟩

def stepChain (H : Oracle) (pk : PublicKey) (layer : Layer) (idx : Nat) (i : Fin 64) :
    Nat → Nat → Digest → Counted Digest
  | 0, _, x => pure x
  | n+1, pos, x => do
    let y ← th H pk.seed (keyAddress .chain layer idx i.val pos) x
    stepChain H pk layer idx i n (pos+1) y

@[simp] theorem stepChain_cost (H : Oracle) (pk : PublicKey) (layer : Layer) (idx : Nat)
    (i : Fin 64) (n pos : Nat) (x : Digest) :
    (stepChain H pk layer idx i n pos x).cost = (n,n) := by
  induction n generalizing pos x with
  | zero => rfl
  | succ n ih => simp [stepChain, ih, Nat.add_comm]

def finishChains (H : Oracle) (pk : PublicKey) (layer : Layer) (idx : Nat)
    (digit : Fin 64 → Fin 4) (chains : Fin 64 → Digest) : Counted Digest := do
  let ends ← gather 64 fun i =>
    stepChain H pk layer idx i (3 - (digit i).val) (digit i).val (chains i)
  th H pk.seed (keyAddress .wotsPk layer idx 0 0) (flatten ends)

theorem finishChains_cost (H : Oracle) (pk : PublicKey) (layer : Layer) (idx : Nat)
    (digit : Fin 64 → Fin 4) (chains : Fin 64 → Digest) (good : ∑ i, (digit i).val = 128) :
    (finishChains H pk layer idx digit chains).cost = (65,72) := by
  have bound (i : Fin 64) : (digit i).val ≤ 3 := Nat.le_of_lt_succ (digit i).isLt
  have steps : ∑ i, (3 - (digit i).val) = 64 := by
    have h := Finset.sum_add_distrib (s := Finset.univ)
      (f := fun i : Fin 64 => 3 - (digit i).val) (g := fun i => (digit i).val)
    simp only [Nat.sub_add_cancel (bound _)] at h
    simp [good] at h
    omega
  simp [finishChains, gather_cost, steps]

-- Verify.lean:64–76. Check the encoding before walking any chain or path.
def layerRoot (H : Oracle) (pk : PublicKey) (layer : Layer) (idx : Nat)
    (msg : Digest) (sig : LayerSignature layer.height) : Counted (Option Digest) := do
  let hash ← th H pk.seed (keyAddress .encoding layer idx 0 0) (msg ++ᵇ be 4 sig.counter)
  let digit := digits hash
  if ∑ i, (digit i).val = 128 then
    let leaf ← finishChains H pk layer idx digit sig.chainValues
    let e := idx / 2^layer.below % 2^layer.height
    let root ← climb (fun z j p => th H pk.seed (nodeAddress .tree layer idx z j) p)
      0 e leaf (List.ofFn sig.path)
    return some root
  else return none

theorem layerRoot_cost (H : Oracle) (pk : PublicKey) (layer : Layer) (idx : Nat)
    (msg : Digest) (sig : LayerSignature layer.height) :
    (layerRoot H pk layer idx msg sig).cost =
      if (layerRoot H pk layer idx msg sig).value.isSome then
        (66 + layer.height, 73 + layer.height)
      else (1,1) := by
  unfold layerRoot
  simp only [bind_cost, bind_value, th_cost]
  split <;> rename_i h
  · have hc := finishChains_cost H pk layer idx _ sig.chainValues h
    simp [hc, climb_cost _ (fun z j p => th_cost H pk.seed _ p), ← Nat.add_assoc]
  · simp

inductive Exit | bottomCodeword | middleCodeword | topCodeword | complete
  deriving DecidableEq

-- Verify.lean:98–126. The observations distinguish failure stage from a
-- completed run whose computed root does not match.
def verifyWith (H : Oracle) (pk : PublicKey) (msg : Bytes 32) (s : Signature) :
    Counted (Exit × Bool) := do
  let d ← hMsg H s.randomizer pk msg
  let idx := digestIndex d
  let forsPk ← recoverFors H pk d s.fors
  let some bottom ← layerRoot H pk .bottom idx forsPk s.bottom
    | return (.bottomCodeword, false)
  let some middle ← layerRoot H pk .middle idx bottom s.middle
    | return (.middleCodeword, false)
  let some root ← layerRoot H pk .top idx middle s.top
    | return (.topCodeword, false)
  return (.complete, decide (root = pk.root))

def exitCost : Exit → Nat × Nat
  | .bottomCodeword => (268,271)
  | .middleCodeword => (342,352)
  | .topCodeword => (416,433)
  | .complete => (491,515)

def VerifyAgreement : Prop :=
  ∀ H pk msg sig, (verifyWith H pk msg sig).cost = exitCost (verifyWith H pk msg sig).value.1

@[simp] theorem read_concat_left (a : Bytes n) (b : Bytes m) (o k : Nat) (h : o + k ≤ n) :
    read (a ++ᵇ b) o (m := k) (by omega) = read a o h := by
  funext i
  change concat (a,b) (Fin.castAdd m ⟨o + i, by omega⟩) = _
  simp only [concat, Equiv.coe_fn_mk, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, read]

@[simp] theorem read_concat_right (a : Bytes n) (b : Bytes m) (o k : Nat) (h : o + k ≤ m) :
    read (a ++ᵇ b) (n+o) (m := k) (by omega) = read b o h := by
  funext i
  have he : (⟨n+o+i.val, by omega⟩ : Fin (n+m)) =
      Fin.natAdd n ⟨o+i.val, by omega⟩ := Fin.ext (Nat.add_assoc ..)
  change concat (a,b) ⟨n+o+i.val, by omega⟩ = _
  rw [he]
  simp only [concat, Equiv.coe_fn_mk, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, read]

@[simp] theorem read_full (a : Bytes n) : read a 0 (m := n) (by omega) = a := by
  funext i
  simp [read]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 600000 in
theorem codecAgreement : CodecAgreement := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    unfold decodeSignature encodeSignature bytes
    rw [dite_eq_left (List.length_ofFn)]
    simp only [List.getElem_toArray, List.getElem_ofFn]
    exact congrArg some (signatureCodec.symm_apply_apply s)
  · intro bs s
    by_cases h : bs.length = 7740
    · rw [decodeSignature, dite_eq_left h]
      simp only [Option.some.injEq, h, true_and]
      let b : Bytes 7740 := fun i => bs.get (Fin.cast h.symm i)
      simp only [List.getElem_toArray]
      change signatureCodec.symm b = s ↔ bytes (signatureCodec s) = bs
      have hb : bytes b = bs := by
        apply List.ext_get
        · simpa only [bytes, List.length_ofFn] using h.symm
        · intro i hi hj
          simp only [bytes, b, List.get_ofFn]
          rfl
      conv_rhs => rw [← hb]
      unfold bytes
      rw [List.ofFn_injective.eq_iff]
      exact ⟨fun hs => by rw [← hs]; simp, fun hs => by rw [← hs]; simp⟩
    · rw [decodeSignature, dite_eq_right h]
      simp only [reduceCtorEq, h, false_and]
  · intro s
    change
      read (s.randomizer ++ᵇ forsCodec s.fors ++ᵇ layerCodec 8 s.bottom ++ᵇ
        layerCodec 8 s.middle ++ᵇ layerCodec 10 s.top) 0 (m := 16) (by decide)
        = s.randomizer ∧ _
    constructor
    · exact (read_concat_left _ _ 0 16 (by decide)).trans (read_full _)
    · change
        let r := s.randomizer ++ᵇ forsCodec s.fors ++ᵇ layerCodec 8 s.bottom ++ᵇ
          layerCodec 8 s.middle ++ᵇ layerCodec 10 s.top
        read r 16 (m := 4224) (by decide) = forsCodec s.fors ∧
        read r 4240 (m := 1156) (by decide) = layerCodec 8 s.bottom ∧
        read r 5396 (m := 1156) (by decide) = layerCodec 8 s.middle ∧
        read r 6552 (m := 1188) (by decide) = layerCodec 10 s.top
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (read_concat_right _ _ 0 4224 (by decide)).trans
          ((read_concat_left _ _ 0 4224 (by decide)).trans (read_full _))
      · exact (read_concat_right _ _ (4224 + 0) 1156 (by decide)).trans
          ((read_concat_right _ _ 0 1156 (by decide)).trans
            ((read_concat_left _ _ 0 1156 (by decide)).trans (read_full _)))
      · exact (read_concat_right _ _ (4224 + (1156 + 0)) 1156 (by decide)).trans
          ((read_concat_right _ _ (1156 + 0) 1156 (by decide)).trans
            ((read_concat_right _ _ 0 1156 (by decide)).trans
              ((read_concat_left _ _ 0 1156 (by decide)).trans (read_full _))))
      · exact (read_concat_right _ _ (4224 + (1156 + (1156 + 0))) 1188 (by decide)).trans
          ((read_concat_right _ _ (1156 + (1156 + 0)) 1188 (by decide)).trans
            ((read_concat_right _ _ (1156 + 0) 1188 (by decide)).trans
              ((read_concat_right _ _ 0 1188 (by decide)).trans (read_full _))))

theorem tag_code_injective : Function.Injective Tag.code := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

@[simp] theorem concat_eq {a a' : Bytes n} {b b' : Bytes m} :
    concat (a,b) = concat (a',b') ↔ a = a' ∧ b = b' := by
  rw [concat.injective.eq_iff, Prod.mk.injEq]

@[simp] theorem be_eq {x y : Fin (256^n)} : be n x = be n y ↔ x = y :=
  (be n).injective.eq_iff

theorem address_injective : Function.Injective Address.encode := by
  intro a b h
  unfold Address.encode at h
  repeat rw [concat_eq] at h
  simp only [be_eq, true_and] at h
  obtain ⟨hl, ht, hc, hk, h₂, h₃⟩ := h
  have hl' : a.layer = b.layer := Fin.ext (congrArg (fun x : Word => x.val) hl)
  have hc' := tag_code_injective hc
  cases a
  cases b
  simp_all

theorem Layer.number_injective : Function.Injective Layer.number := by
  intro l l' h
  cases l <;> cases l' <;> first | rfl | contradiction

theorem verifyDomain_injective : Function.Injective VerifyRole.domain := by
  intro r r' h
  cases r <;> cases r' <;> simp only [VerifyRole.domain, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, Prod.mk.injEq, true_and, false_and, and_false] at h <;>
    first | contradiction | rfl | exact congrArg _ h | exact congrArg _ (Layer.number_injective h)

theorem verifyDomain_width (r : VerifyRole) {n tag l} (h : r.domain = .inr (n,tag,l)) :
    84 ≠ 16 + (32 + n) := by
  cases r <;> simp only [VerifyRole.domain, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq] at h
  all_goals rcases h with ⟨rfl, _, _⟩; decide

theorem addressed_injective {n m} (seed seed' : Digest) (a a' : Address)
    (p : Bytes n) (p' : Bytes m)
    (h : bytes (tweakInput seed a p) = bytes (tweakInput seed' a' p')) : n = m ∧ a = a' := by
  have hl := congrArg List.length h
  simp only [bytes, List.length_ofFn] at hl
  have hnm : n = m := by omega
  subst m
  have hh := List.ofFn_injective h
  unfold tweakInput at hh
  repeat rw [concat_eq] at hh
  exact ⟨rfl, address_injective hh.2.1⟩

theorem messageBlock_injective (r r' : Digest) (pk pk' : PublicKey) (msg msg' : Bytes 32)
    (i j : Fin 2) (h : bytes (hMsgInput r pk msg i) = bytes (hMsgInput r' pk' msg' j)) :
    i = j := by
  have he := List.ofFn_injective h
  unfold hMsgInput at he
  repeat rw [concat_eq] at he
  exact Fin.ext (congrArg (fun x : Word => x.val) ((be_eq).mp he.2.2.2.2))

theorem roleSeparation : RoleSeparation := by
  refine ⟨address_injective, ?_, addressed_injective, ?_⟩
  · intro r r' input h h'
    apply verifyDomain_injective
    unfold VerifyRole.HasInput at h h'
    cases hr : r.domain with
    | inl i =>
      rw [hr] at h
      obtain ⟨rho, pk, msg, hm⟩ := h
      cases hr' : r'.domain with
      | inl j =>
        rw [hr'] at h'
        obtain ⟨rho', pk', msg', hm'⟩ := h'
        exact congrArg Sum.inl (messageBlock_injective rho rho' pk pk' msg msg' i j (hm.trans hm'.symm))
      | inr d =>
        obtain ⟨n, tag, l⟩ := d
        rw [hr'] at h'
        obtain ⟨seed, a, p, _, _, ha⟩ := h'
        have he := congrArg List.length (hm.trans ha.symm)
        simp only [bytes, List.length_ofFn] at he
        exact (verifyDomain_width r' hr' he).elim
    | inr d =>
      obtain ⟨n, tag, l⟩ := d
      rw [hr] at h
      obtain ⟨seed, a, p, ha, hl, hh⟩ := h
      cases hr' : r'.domain with
      | inl j =>
        rw [hr'] at h'
        obtain ⟨rho, pk, msg, hm⟩ := h'
        have he := congrArg List.length (hm.trans hh.symm)
        simp only [bytes, List.length_ofFn] at he
        exact (verifyDomain_width r hr he).elim
      | inr d' =>
        obtain ⟨n', tag', l'⟩ := d'
        rw [hr'] at h'
        obtain ⟨seed', a', p', ha', hl', hh'⟩ := h'
        obtain ⟨rfl, rfl⟩ := addressed_injective seed seed' a a' p p' (hh.trans hh'.symm)
        rw [← ha, ← ha', ← hl, ← hl']
  · intro k k' z j j' hj hj' h
    let w := 2^(10-z)
    change k.val * w + j = k'.val * w + j' at h
    have he := congrArg (· % w) h
    rw [Nat.mul_comm k.val w, Nat.mul_comm k'.val w, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at he
    subst j'
    have hm := Nat.add_right_cancel h
    exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity) hm), rfl⟩

@[simp] theorem hMsg_cost (H : Oracle) (r : Digest) (pk : PublicKey) (msg : Bytes 32) :
    (hMsg H r pk msg).cost = (2,2) := by simp [hMsg]

theorem verifyAgreement : VerifyAgreement := by
  intro H pk msg sig
  unfold verifyWith
  simp only [bind_cost, bind_value, hMsg_cost, recoverFors_cost]
  generalize (hMsg H sig.randomizer pk msg).value = d
  generalize digestIndex d = idx
  generalize (recoverFors H pk d sig.fors).value = forsPk
  have hb := layerRoot_cost H pk .bottom idx forsPk sig.bottom
  generalize he : layerRoot H pk .bottom idx forsPk sig.bottom = b at hb ⊢
  rcases b with ⟨b, tb⟩
  cases b with
  | none => simp [exitCost, Counted.cost, show traceCost tb = (1,1) from hb]
  | some bottom =>
    simp only [bind_cost, bind_value]
    have hm := layerRoot_cost H pk .middle idx bottom sig.middle
    generalize he : layerRoot H pk .middle idx bottom sig.middle = m at hm ⊢
    rcases m with ⟨m, tm⟩
    cases m with
    | none => simp [exitCost, Counted.cost, show traceCost tb = (74,81) from hb, show traceCost tm = (1,1) from hm]
    | some middle =>
      simp only [bind_cost, bind_value]
      have ht := layerRoot_cost H pk .top idx middle sig.top
      generalize he : layerRoot H pk .top idx middle sig.top = t at ht ⊢
      rcases t with ⟨t, tt⟩
      cases t with
      | none =>
        simp [exitCost, Counted.cost, show traceCost tb = (74,81) from hb, show traceCost tm = (74,81) from hm,
          show traceCost tt = (1,1) from ht]
      | some root =>
        simp [exitCost, Counted.cost, show traceCost tb = (74,81) from hb, show traceCost tm = (74,81) from hm,
          show traceCost tt = (76,83) from ht]

theorem result : RoleSeparation ∧ CodecAgreement ∧ VerifyAgreement :=
  ⟨roleSeparation, codecAgreement, verifyAgreement⟩

end VA

#print axioms VA.result
