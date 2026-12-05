/-
Q02 — W3C.TweakableHashDomainSep: domain separation of the real tweak encodings of
EthLib (212d502f) leanXMSS and leanSPHINCS, `Wave3.Qrom.tweakEncoding_injective`.

Pins: Lean 4.36.0 (611c117b), Mathlib fc4f59e5, EthLib 212d502f4cdecf59985e427a7c31e5a623be5416.

Sections: `Xm` (XMSS call sites), `Sp` (SPHINCS call sites), `Extra` (unaddressed hashes,
truncation and cross-role certificates), then the top theorem.
-/
import EthLib.Cryptography.Proofs.Sphincs.Address
import EthLib.Cryptography.Proofs.Sphincs.TweakableHash
import EthLib.Cryptography.Proofs.Xmss.Address
import EthLib.Cryptography.Proofs.Xmss.TweakableHash
import EthLib.Cryptography.Sphincs.Digest
import EthLib.Cryptography.Sphincs.Fors
import EthLib.Cryptography.Sphincs.Ots
import EthLib.Cryptography.Sphincs.Tree
import EthLib.Cryptography.Xmss.Tree

namespace Wave3.Qrom.Xm

open EthLib.Cryptography.Xmss
open EthLib.Cryptography.Xmss.Constants

/-- Every Keccak-hashed call of leanXMSS that carries an address, with the data its call site consumes. -/
inductive XCall where
  | chain (layer : Layer) (e : Nat) (mu : Fin (CHAIN_LENGTH - 1)) (i : Fin V) (value : Digest)
  | leaf (layer : Layer) (e : Nat) (ends : Array UInt64)
  | node (layer : Layer) (level index : Nat) (left right : Digest)
  | prf (layer : Layer) (e : Nat) (j : Fin (V / 2)) (seed : Seed)
  | param (seed : Seed)
  | rnd (layer : Layer) (e : Nat) (seed : Seed) (m : Array UInt64)
  | msg (layer : Layer) (e : Nat) (m : Array UInt64) (rho : Randomizer)

/-- The address, with the truncations of the call sites made explicit. -/
def XCall.address : XCall → Address
  | .chain layer e mu _ _ => .chain layer (UInt32.ofNat e) mu
  | .leaf layer e _ => .leaf layer (UInt32.ofNat e)
  | .node layer level index _ _ => .node layer (Fin.ofNat _ level) (UInt32.ofNat index)
  | .prf layer e j _ => .prf layer (UInt32.ofNat e) j
  | .param _ => .param
  | .rnd layer e _ _ => .rnd layer (UInt32.ofNat e)
  | .msg layer e _ _ => .msg layer (UInt32.ofNat e)

/-- The lanes after the address, as `chainStep`, `otsLeafHash`, `nodeHash`, `seedPrf`,
`randomizerBase` and `messageDigest` build them. -/
def XCall.payload : XCall → Array UInt64
  | .chain _ _ _ i value => #[value.lo, value.hi, i.val.toUInt64, 0]
  | .leaf _ _ ends => ends
  | .node _ _ _ left right => #[left.lo, left.hi, right.lo, right.hi]
  | .prf _ _ _ seed => seed.toArray
  | .param seed => seed.toArray
  | .rnd _ _ seed m => seed.toArray ++ m
  | .msg _ _ m rho => m ++ rho.toArray

/-- Lanes of the message a layer signs: 32 bytes on the bottom layer, a 16-byte root on top. -/
def msgLanes : Layer → Nat
  | .bottom => 4
  | .top => 2

/-- A call as the scheme makes it: values in the ranges of the call sites. -/
def XCall.Legal : XCall → Prop
  | .chain _ e .. => e < 2 ^ 32
  | .leaf _ e ends => e < 2 ^ 32 ∧ ends.size = 2 * V
  | .node _ level index .. => level ≤ LAYER_HEIGHT ∧ index < 2 ^ 32
  | .prf _ e .. => e < 2 ^ 32
  | .param _ => True
  | .rnd layer e _ m => e < 2 ^ 32 ∧ m.size = msgLanes layer
  | .msg layer e m _ => e < 2 ^ 32 ∧ m.size = msgLanes layer

/-- The lanes hashed. -/
def XCall.input (P : PublicParam) (c : XCall) : Array UInt64 :=
  thInput P c.address c.payload

theorem lanes4_toArray_size (s : Seed) : s.toArray.size = 4 := rfl
theorem lanes2_toArray_size (s : Randomizer) : s.toArray.size = 2 := rfl

theorem nat_ofNat_inj {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h : UInt32.ofNat x = UInt32.ofNat y) : x = y := by
  have := congrArg UInt32.toNat h
  rwa [UInt32.toNat_ofNat_of_lt' hx, UInt32.toNat_ofNat_of_lt' hy] at this

theorem fin17_inj {x y : Nat} (hx : x ≤ 16) (hy : y ≤ 16)
    (h : (Fin.ofNat (LAYER_HEIGHT + 1) x) = Fin.ofNat (LAYER_HEIGHT + 1) y) : x = y := by
  have := congrArg Fin.val h
  change x % (LAYER_HEIGHT + 1) = y % (LAYER_HEIGHT + 1) at this
  unfold LAYER_HEIGHT at this
  omega

open EthLib.Cryptography.Hash.Keccak in
theorem lanes4_toArray_inj {a b : Lanes4} (h : a.toArray = b.toArray) : a = b := by
  cases a; cases b; simpa [Lanes4.toArray] using h

open EthLib.Cryptography.Hash.Keccak in
theorem lanes2_toArray_inj {a b : Lanes2} (h : a.toArray = b.toArray) : a = b := by
  cases a; cases b; simpa [Lanes2.toArray] using h

theorem toUInt64_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : x.toUInt64 = y.toUInt64) : x = y := by
  have := congrArg UInt64.toNat h
  simpa [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hx, UInt64.toNat_ofNat_of_lt' hy] using this

theorem V_lt (i : Fin V) : i.val < 2 ^ 64 := by
  have := i.isLt; unfold V at this; omega

theorem xmss_call_inj {P P' : PublicParam} {c c' : XCall} (hc : c.Legal) (hc' : c'.Legal)
    (h : c.input P = c'.input P') : P = P' ∧ c = c' := by
  obtain ⟨hP, hA, hM⟩ := thInput_inj h
  refine ⟨hP, ?_⟩
  rcases c with ⟨l1, e1, mu1, i1, v1⟩ | ⟨l2, e2, en2⟩ | ⟨l3, lv3, ix3, a3, b3⟩ | ⟨l4, e4, j4, s4⟩ |
      ⟨s5⟩ | ⟨l6, e6, s6, m6⟩ | ⟨l7, e7, m7, r7⟩ <;>
  rcases c' with ⟨l1', e1', mu1', i1', v1'⟩ | ⟨l2', e2', en2'⟩ | ⟨l3', lv3', ix3', a3', b3'⟩ |
      ⟨l4', e4', j4', s4'⟩ | ⟨s5'⟩ | ⟨l6', e6', s6', m6'⟩ | ⟨l7', e7', m7', r7'⟩ <;>
  simp only [XCall.address, XCall.payload, XCall.Legal] at hA hM hc hc' <;>
  first
  | (exfalso; revert hA; simp; done)
  | skip
  · -- chain
    simp only [Address.chain.injEq] at hA
    obtain ⟨rfl, he, rfl⟩ := hA
    have hv : v1 = v1' := by
      cases v1; cases v1'; simp_all
    have hi : i1 = i1' := Fin.ext (toUInt64_inj (V_lt _) (V_lt _) (by simp at hM; exact hM.2.2))
    simp [nat_ofNat_inj hc hc' he, hv, hi]
  · -- leaf
    simp only [Address.leaf.injEq] at hA
    obtain ⟨rfl, he⟩ := hA
    simp [nat_ofNat_inj hc.1 hc'.1 he, hM]
  · -- node
    simp only [Address.node.injEq] at hA
    obtain ⟨rfl, hl, hi⟩ := hA
    have hl' := fin17_inj hc.1 hc'.1 hl
    have hi' := nat_ofNat_inj hc.2 hc'.2 hi
    have hab : a3 = a3' ∧ b3 = b3' := by
      cases a3; cases a3'; cases b3; cases b3'; simp_all
    simp [hl', hi', hab]
  · -- prf
    simp only [Address.prf.injEq] at hA
    obtain ⟨rfl, he, rfl⟩ := hA
    simp [nat_ofNat_inj hc hc' he, lanes4_toArray_inj hM]
  · -- param
    simp [lanes4_toArray_inj hM]
  · -- rnd
    simp only [Address.rnd.injEq] at hA
    obtain ⟨rfl, he⟩ := hA
    obtain ⟨hs, hm⟩ := Array.append_inj hM (by rw [lanes4_toArray_size, lanes4_toArray_size])
    simp [nat_ofNat_inj hc.1 hc'.1 he, lanes4_toArray_inj hs, hm]
  · -- msg
    simp only [Address.msg.injEq] at hA
    obtain ⟨rfl, he⟩ := hA
    obtain ⟨hm, hr⟩ := Array.append_inj hM (by rw [hc.2, hc'.2])
    simp [nat_ofNat_inj hc.1 hc'.1 he, lanes2_toArray_inj hr, hm]

end Wave3.Qrom.Xm

namespace Wave3.Qrom.Sp

open EthLib.Cryptography.Sphincs
open EthLib.Cryptography.Sphincs.Constants

inductive SCall where
  | wotsChain (key : OtsKey) (i : Fin V) (mu : Fin (CHAIN_LENGTH - 1)) (value : Digest)
  | wotsPk (key : OtsKey) (ends : ByteArray)
  | node (layer : Layer) (tree z j : Nat) (left right : Digest)
  | wotsPrf (key : OtsKey) (i : Fin V) (skSeed : Seed)
  | wotsEnc (key : OtsKey) (msg : Message) (counter : Nat)
  | forsLeaf (idx : Nat) (kappa : Fin FORS_TREES) (s : Nat) (secret : Digest)
  | forsNode (idx : Nat) (kappa : Fin FORS_TREES) (z j : Nat) (left right : Digest)
  | forsRoots (idx : Nat) (roots : ByteArray)
  | forsPrf (idx : Nat) (kappa : Fin FORS_TREES) (s : Nat) (skSeed : Seed)

def SCall.address : SCall → Adrs
  | .wotsChain key i mu _ => adrsChain key i mu
  | .wotsPk key _ => adrsPk key
  | .node layer tree z j _ _ => adrsNode layer tree z j
  | .wotsPrf key i _ => adrsPrf key i
  | .wotsEnc key _ _ => adrsEnc key
  | .forsLeaf idx kappa s _ => adrsFors idx 0 (forsTreeIndex kappa 0 s)
  | .forsNode idx kappa z j _ _ => adrsFors idx z (forsTreeIndex kappa z j)
  | .forsRoots idx _ => adrsRoots idx
  | .forsPrf idx kappa s _ => adrsFprf idx (forsTreeIndex kappa 0 s)

def SCall.payload : SCall → ByteArray
  | .wotsChain _ _ _ value => packBytes value
  | .wotsPk _ ends => ends
  | .node _ _ _ _ l r => packBytes l ++ packBytes r
  | .wotsPrf _ _ sk => packBytes sk
  | .wotsEnc _ msg c => packBytes msg ++ packBytes (toByte COUNTER_LEN c)
  | .forsLeaf _ _ _ secret => packBytes secret
  | .forsNode _ _ _ _ l r => packBytes l ++ packBytes r
  | .forsRoots _ roots => roots
  | .forsPrf _ _ _ sk => packBytes sk

def SCall.Legal : SCall → Prop
  | .wotsChain key .. => key.Fits
  | .wotsPk key ends => key.Fits ∧ ends.size = V * N
  | .node _ tree z j .. => tree < 2 ^ 64 ∧ z ≤ TOP_HEIGHT ∧ j < 2 ^ TOP_HEIGHT
  | .wotsPrf key .. => key.Fits
  | .wotsEnc key _ c => key.Fits ∧ c < 2 ^ 32
  | .forsLeaf idx _ s _ => idx < 2 ^ 64 ∧ s < 2 ^ FORS_HEIGHT
  | .forsNode idx _ z j .. => idx < 2 ^ 64 ∧ 1 ≤ z ∧ z ≤ FORS_HEIGHT ∧ j < 2 ^ (FORS_HEIGHT - z)
  | .forsRoots idx roots => idx < 2 ^ 64 ∧ roots.size = FORS_TREES * N
  | .forsPrf idx _ s _ => idx < 2 ^ 64 ∧ s < 2 ^ FORS_HEIGHT

def SCall.input (pk : PkSeed) (c : SCall) : ByteArray := thInput pk c.address c.payload

theorem adrs_inj_lt {type type' : AdrsType} {layer layer' : Layer}
    {tree tree' kp kp' w2 w2' w3 w3' : Nat}
    (ht : tree < 2 ^ 64) (ht' : tree' < 2 ^ 64) (hk : kp < 2 ^ 32) (hk' : kp' < 2 ^ 32)
    (h2 : w2 < 2 ^ 32) (h2' : w2' < 2 ^ 32) (h3 : w3 < 2 ^ 32) (h3' : w3' < 2 ^ 32)
    (h : adrs type layer tree kp w2 w3 = adrs type' layer' tree' kp' w2' w3') :
    type = type' ∧ layer = layer' ∧ tree = tree' ∧ kp = kp' ∧ w2 = w2' ∧ w3 = w3' := by
  obtain ⟨a, b, c, d, e, f⟩ := adrs_inj h
  rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at c
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at d
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h2'] at e
  rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h3'] at f
  exact ⟨a, b, c, d, e, f⟩

theorem packed_inj {B k k' j j' : Nat} (hB : 0 < B) (hj : j < B) (hj' : j' < B)
    (h : k * B + j = k' * B + j') : k = k' ∧ j = j' := by
  have h1 : (k * B + j) / B = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hj, Nat.zero_add]
  have h2 : (k' * B + j') / B = k' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hj', Nat.zero_add]
  have : k = k' := by rw [← h1, ← h2, h]
  subst this
  omega

theorem ofIndex_bottom_inj {idx idx' : Nat} (h : OtsKey.ofIndex .bottom idx = OtsKey.ofIndex .bottom idx') :
    idx = idx' := by
  simp only [OtsKey.ofIndex, Layer.below, Layer.height, LOWER_HEIGHT, Nat.shiftRight_zero,
    Nat.zero_add, OtsKey.mk.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := h
  rw [Nat.shiftRight_eq_div_pow] at h1
  have a := Nat.div_add_mod idx (2 ^ 8)
  have b := Nat.div_add_mod idx' (2 ^ 8)
  omega

theorem forsKey_lt (idx : Nat) (h : idx < 2 ^ 64) :
    (OtsKey.ofIndex .bottom idx).tree < 2 ^ 64 ∧ (OtsKey.ofIndex .bottom idx).leaf < 2 ^ 32 :=
  OtsKey.fits_ofIndex .bottom h

theorem fors_word_lt {z j : Nat} (kappa : Fin FORS_TREES) (hz : z ≤ FORS_HEIGHT)
    (hj : j < 2 ^ (FORS_HEIGHT - z)) : forsTreeIndex kappa z j < 2 ^ 32 := by
  unfold forsTreeIndex
  have := kappa.isLt
  unfold FORS_TREES at this
  have h24 : (kappa.val + 1) * 2 ^ (FORS_HEIGHT - z) ≤ 24 * 2 ^ FORS_HEIGHT := by
    apply Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have : 24 * 2 ^ FORS_HEIGHT < 2 ^ 32 := by unfold FORS_HEIGHT; decide
  rw [Nat.add_mul] at h24
  omega

theorem V_lt32 (i : Fin V) : i.val < 2 ^ 32 := by
  have := i.isLt; unfold V at this; omega

theorem mu_lt32 (i : Fin (CHAIN_LENGTH - 1)) : i.val < 2 ^ 32 := by
  have := i.isLt; unfold CHAIN_LENGTH at this; omega

theorem key_ext {k k' : OtsKey} (h1 : k.layer = k'.layer) (h2 : k.tree = k'.tree)
    (h3 : k.leaf = k'.leaf) : k = k' := by
  cases k; cases k'; simp_all

theorem digests_append_inj {a b c d : Digest} (h : packBytes a ++ packBytes b = packBytes c ++ packBytes d) :
    a = c ∧ b = d := by
  obtain ⟨h1, h2⟩ := EthLib.Cryptography.HashSig.byteArray_append_inj h (by simp)
  exact ⟨EthLib.Base.packBytes_injective h1, EthLib.Base.packBytes_injective h2⟩

theorem fors_idx {idx idx' : Nat}
    (hl : (OtsKey.ofIndex .bottom idx).layer = (OtsKey.ofIndex .bottom idx').layer)
    (ht : (OtsKey.ofIndex .bottom idx).tree = (OtsKey.ofIndex .bottom idx').tree)
    (hk : (OtsKey.ofIndex .bottom idx).leaf = (OtsKey.ofIndex .bottom idx').leaf) : idx = idx' :=
  ofIndex_bottom_inj (key_ext hl ht hk)

theorem fors_packed {z j j' : Nat} {k k' : Fin FORS_TREES} (hj : j < 2 ^ (FORS_HEIGHT - z))
    (hj' : j' < 2 ^ (FORS_HEIGHT - z)) (h : forsTreeIndex k z j = forsTreeIndex k' z j') :
    k = k' ∧ j = j' := by
  obtain ⟨a, b⟩ := packed_inj (Nat.two_pow_pos _) hj hj' (by unfold forsTreeIndex at h; exact h)
  exact ⟨Fin.ext a, b⟩

theorem sphincs_call_inj {pk pk' : PkSeed} {c c' : SCall} (hc : c.Legal) (hc' : c'.Legal)
    (h : c.input pk = c'.input pk') : pk = pk' ∧ c = c' := by
  obtain ⟨hP, hA, hM⟩ := thInput_inj h
  refine ⟨hP, ?_⟩
  rcases c with ⟨k1, i1, m1, v1⟩ | ⟨k2, e2⟩ | ⟨l3, t3, z3, j3, a3, b3⟩ | ⟨k4, i4, s4⟩ |
      ⟨k5, m5, n5⟩ | ⟨x6, ka6, s6, sec6⟩ | ⟨x7, ka7, z7, j7, a7, b7⟩ | ⟨x8, r8⟩ | ⟨x9, ka9, s9, sk9⟩ <;>
  rcases c' with ⟨k1', i1', m1', v1'⟩ | ⟨k2', e2'⟩ | ⟨l3', t3', z3', j3', a3', b3'⟩ | ⟨k4', i4', s4'⟩ |
      ⟨k5', m5', n5'⟩ | ⟨x6', ka6', s6', sec6'⟩ | ⟨x7', ka7', z7', j7', a7', b7'⟩ | ⟨x8', r8'⟩ |
      ⟨x9', ka9', s9', sk9'⟩ <;>
  simp only [SCall.address, SCall.payload, SCall.Legal, adrsChain, adrsPk, adrsNode, adrsPrf, adrsEnc,
    adrsFors, adrsRoots, adrsFprf, keyAdrs] at hA hM hc hc' <;>
  first
  | (exfalso; have := (adrs_inj hA).1; simp at this; done)
  | skip
  · -- WOTS+C chain step: chain index, position and value
    obtain ⟨-, hl, ht, hk, hi, hmu⟩ := adrs_inj_lt hc.1 hc'.1 hc.2 hc'.2 (V_lt32 _) (V_lt32 _)
      (mu_lt32 _) (mu_lt32 _) hA
    have := EthLib.Base.packBytes_injective hM
    simp [key_ext hl ht hk, Fin.ext hi, Fin.ext hmu, this]
  · -- WOTS+C public key
    obtain ⟨-, hl, ht, hk, -, -⟩ := adrs_inj_lt hc.1.1 hc'.1.1 hc.1.2 hc'.1.2 (by omega) (by omega)
      (by omega) (by omega) hA
    simp [key_ext hl ht hk, hM]
  · -- hypertree node
    obtain ⟨-, hl, ht, -, hz, hj⟩ := adrs_inj_lt hc.1 hc'.1 (by omega) (by omega)
      (by unfold TOP_HEIGHT at hc; omega) (by unfold TOP_HEIGHT at hc'; omega)
      (by unfold TOP_HEIGHT at hc hc'; omega) (by unfold TOP_HEIGHT at hc hc'; omega) hA
    obtain ⟨ha, hb⟩ := digests_append_inj hM
    simp [hl, ht, hz, hj, ha, hb]
  · -- WOTS+C chain start
    obtain ⟨-, hl, ht, hk, hi, -⟩ := adrs_inj_lt hc.1 hc'.1 hc.2 hc'.2 (V_lt32 _) (V_lt32 _)
      (by omega) (by omega) hA
    simp [key_ext hl ht hk, Fin.ext hi, EthLib.Base.packBytes_injective hM]
  · -- WOTS+C digest: message and counter
    obtain ⟨-, hl, ht, hk, -, -⟩ := adrs_inj_lt hc.1.1 hc'.1.1 hc.1.2 hc'.1.2 (by omega) (by omega)
      (by omega) (by omega) hA
    obtain ⟨hm, hn⟩ := EthLib.Cryptography.HashSig.byteArray_append_inj hM (by simp)
    have hn' := EthLib.Base.packBytes_injective hn
    have := EthLib.Cryptography.Sphincs.toByte_inj
      (Nat.lt_of_lt_of_le hc.2 (by unfold COUNTER_LEN; decide))
      (Nat.lt_of_lt_of_le hc'.2 (by unfold COUNTER_LEN; decide)) hn'
    simp [key_ext hl ht hk, EthLib.Base.packBytes_injective hm, this]
  · -- FORS leaf: bounded packed index recovers the tree and the leaf
    have hz : 0 ≤ FORS_HEIGHT := Nat.zero_le _
    obtain ⟨-, hl, ht, hk, -, hw3⟩ := adrs_inj_lt (forsKey_lt _ hc.1).1 (forsKey_lt _ hc'.1).1
      (forsKey_lt _ hc.1).2 (forsKey_lt _ hc'.1).2 (by omega) (by omega)
      (fors_word_lt ka6 hz (by simpa using hc.2)) (fors_word_lt ka6' hz (by simpa using hc'.2)) hA
    obtain ⟨hka, hs⟩ := fors_packed (z := 0) (by simpa using hc.2) (by simpa using hc'.2) hw3
    simp [fors_idx hl ht hk, hka, hs, EthLib.Base.packBytes_injective hM]
  · -- FORS leaf against FORS node: the level word is 0 against at least 1
    obtain ⟨-, -, -, -, hw2, -⟩ := adrs_inj_lt (forsKey_lt _ hc.1).1 (forsKey_lt _ hc'.1).1
      (forsKey_lt _ hc.1).2 (forsKey_lt _ hc'.1).2 (by omega)
      (by unfold FORS_HEIGHT at hc'; omega)
      (fors_word_lt ka6 (Nat.zero_le _) (by simpa using hc.2))
      (fors_word_lt ka7' hc'.2.2.1 hc'.2.2.2) hA
    have := hc'.2.1
    omega
  · obtain ⟨-, -, -, -, hw2, -⟩ := adrs_inj_lt (forsKey_lt _ hc.1).1 (forsKey_lt _ hc'.1).1
      (forsKey_lt _ hc.1).2 (forsKey_lt _ hc'.1).2
      (by unfold FORS_HEIGHT at hc; omega) (by omega)
      (fors_word_lt ka7 hc.2.2.1 hc.2.2.2)
      (fors_word_lt ka6' (Nat.zero_le _) (by simpa using hc'.2)) hA
    have := hc.2.1
    omega
  · -- FORS node
    obtain ⟨-, hl, ht, hk, hz, hw3⟩ := adrs_inj_lt (forsKey_lt _ hc.1).1 (forsKey_lt _ hc'.1).1
      (forsKey_lt _ hc.1).2 (forsKey_lt _ hc'.1).2
      (by unfold FORS_HEIGHT at hc; omega) (by unfold FORS_HEIGHT at hc'; omega)
      (fors_word_lt ka7 hc.2.2.1 hc.2.2.2) (fors_word_lt ka7' hc'.2.2.1 hc'.2.2.2) hA
    subst hz
    obtain ⟨hka, hj⟩ := fors_packed hc.2.2.2 hc'.2.2.2 hw3
    obtain ⟨ha, hb⟩ := digests_append_inj hM
    simp [fors_idx hl ht hk, hka, hj, ha, hb]
  · -- FORS roots
    obtain ⟨-, hl, ht, hk, -, -⟩ := adrs_inj_lt (forsKey_lt _ hc.1).1 (forsKey_lt _ hc'.1).1
      (forsKey_lt _ hc.1).2 (forsKey_lt _ hc'.1).2 (by omega) (by omega) (by omega) (by omega) hA
    simp [fors_idx hl ht hk, hM]
  · -- FORS secret: PRF at the packed index
    have hz : 0 ≤ FORS_HEIGHT := Nat.zero_le _
    obtain ⟨-, hl, ht, hk, -, hw3⟩ := adrs_inj_lt (forsKey_lt _ hc.1).1 (forsKey_lt _ hc'.1).1
      (forsKey_lt _ hc.1).2 (forsKey_lt _ hc'.1).2 (by omega) (by omega)
      (fors_word_lt ka9 hz (by simpa using hc.2)) (fors_word_lt ka9' hz (by simpa using hc'.2)) hA
    obtain ⟨hka, hs⟩ := fors_packed (z := 0) (by simpa using hc.2) (by simpa using hc'.2) hw3
    simp [fors_idx hl ht hk, hka, hs, EthLib.Base.packBytes_injective hM]

end Wave3.Qrom.Sp

namespace Wave3.Qrom.Extra

open EthLib.Cryptography

/-! ## Unaddressed hashes: separated from the addressed ones by input length -/

theorem xmss_payload_size (c : Xm.XCall) (hc : c.Legal) : 4 ≤ c.payload.size := by
  cases c <;> simp [Xm.XCall.payload, Xm.XCall.Legal, Xm.msgLanes, Xm.lanes4_toArray_size,
    Xm.lanes2_toArray_size, Xmss.Constants.V] at hc ⊢ <;>
  first | omega | (split at hc <;> omega)

/-- `schemeSeed`'s hash input, `"leanXMSS" | S_0`: five lanes. -/
def xmssSchemeSeedInput (seed : Xmss.Seed) : Array UInt64 :=
  #[Xmss.Constants.SEED_TAG_LANE] ++ seed.toArray

/-- Every addressed leanXMSS input has at least eight lanes, so the scheme-seed derivation never
hashes an addressed input. -/
theorem xmss_schemeSeed_ne_addressed (seed : Xmss.Seed) (P : Xmss.PublicParam) (c : Xm.XCall)
    (hc : c.Legal) : xmssSchemeSeedInput seed ≠ c.input P := by
  intro h
  have h1 := congrArg Array.size h
  have h2 := xmss_payload_size c hc
  simp [xmssSchemeSeedInput, Xm.XCall.input, Xmss.thInput, Xm.lanes4_toArray_size] at h1
  omega

theorem sphincs_payload_size (c : Sp.SCall) (hc : c.Legal) :
    c.payload.size = 16 ∨ c.payload.size = 32 ∨ c.payload.size = 36 ∨ c.payload.size = 384 ∨
      c.payload.size = 1024 := by
  have hN : Sphincs.Constants.N = 16 := rfl
  have hS : Sphincs.Constants.SEED_LEN = 32 := rfl
  have hM : Sphincs.Constants.MESSAGE_LEN = 32 := rfl
  have hC : Sphincs.Constants.COUNTER_LEN = 4 := rfl
  have hF : Sphincs.Constants.FORS_TREES = 24 := rfl
  have hV : Sphincs.Constants.V = 64 := rfl
  have hR : Sphincs.Constants.RANDOMIZER_LEN = 16 := rfl
  cases c <;> simp only [Sp.SCall.payload, ByteArray.size_append, EthLib.Base.size_packBytes] <;>
    simp [Sp.SCall.Legal, Sphincs.Constants.N, Sphincs.Constants.V,
    Sphincs.Constants.SEED_LEN, Sphincs.Constants.MESSAGE_LEN, Sphincs.Constants.COUNTER_LEN,
    Sphincs.Constants.FORS_TREES] at hc ⊢ <;> omega

theorem sphincs_payload_size_ne_36 (c : Sp.SCall) (hc : c.Legal)
    (hne : ∀ k m n, c ≠ Sp.SCall.wotsEnc k m n) : c.payload.size ≠ 36 := by
  have hN : Sphincs.Constants.N = 16 := rfl
  have hS : Sphincs.Constants.SEED_LEN = 32 := rfl
  have hM : Sphincs.Constants.MESSAGE_LEN = 32 := rfl
  have hC : Sphincs.Constants.COUNTER_LEN = 4 := rfl
  have hF : Sphincs.Constants.FORS_TREES = 24 := rfl
  have hV : Sphincs.Constants.V = 64 := rfl
  have hR : Sphincs.Constants.RANDOMIZER_LEN = 16 := rfl
  cases c <;> simp only [Sp.SCall.payload, ByteArray.size_append, EthLib.Base.size_packBytes] <;>
    simp [Sp.SCall.Legal, Sphincs.Constants.N, Sphincs.Constants.V,
    Sphincs.Constants.SEED_LEN, Sphincs.Constants.FORS_TREES] at hc hne ⊢ <;> omega

theorem sphincs_input_size (pk : Sphincs.PkSeed) (c : Sp.SCall) :
    (c.input pk).size = 48 + c.payload.size := by
  rw [Sp.SCall.input, Sphincs.size_thInput]
  simp [Sphincs.Constants.PREFIX_LEN, Sphincs.Constants.N, Sphincs.Constants.ADRS_LEN]

/-- `PRF_msg` (93 bytes) never hashes an addressed input. -/
theorem sphincs_prfMsg_ne_addressed (skPrf : Sphincs.HashOutput) (opt : Sphincs.PkSeed)
    (msg : Sphincs.Message) (pk : Sphincs.PkSeed) (c : Sp.SCall) (hc : c.Legal) :
    Sphincs.packBytes skPrf ++ Sphincs.packBytes opt ++ Sphincs.framedMessage msg ≠ c.input pk := by
  intro h
  have h1 := congrArg ByteArray.size h
  have h2 := sphincs_input_size pk c
  have h3 : (Sphincs.framedMessage msg).size = 45 := by
    simp only [Sphincs.framedMessage, ByteArray.size_append, EthLib.Base.size_packBytes]
    simp [Sphincs.Constants.SEED_TAG, Sphincs.Constants.MESSAGE_LEN]
  simp only [ByteArray.size_append, EthLib.Base.size_packBytes, h3] at h1
  have hN : Sphincs.Constants.N = 16 := rfl
  have hS : Sphincs.Constants.HASH_LEN = 32 := rfl
  have := sphincs_payload_size c hc
  omega

/-- `H_msg` (84 bytes) never hashes an addressed input other than the `WOTS_ENC` digest. -/
theorem sphincs_hMsg_ne_addressed_of_not_enc (rho : Sphincs.Randomizer) (pkSeed : Sphincs.PkSeed)
    (root : Sphincs.Digest) (msg : Sphincs.Message) (i : Nat) (pk : Sphincs.PkSeed) (c : Sp.SCall)
    (hc : c.Legal) (hne : ∀ k m n, c ≠ Sp.SCall.wotsEnc k m n) :
    Sphincs.hMsgInput rho pkSeed root msg i ≠ c.input pk := by
  intro h
  have h1 := congrArg ByteArray.size h
  have h2 := sphincs_input_size pk c
  have h3 := sphincs_payload_size_ne_36 c hc hne
  simp only [Sphincs.hMsgInput, ByteArray.size_append, EthLib.Base.size_packBytes] at h1
  have hN : Sphincs.Constants.N = 16 := rfl
  have hM : Sphincs.Constants.MESSAGE_LEN = 32 := rfl
  have hR : Sphincs.Constants.RANDOMIZER_LEN = 16 := rfl
  omega

/-! ## Truncations, made explicit -/

/-- An address word keeps its value modulo `2^32`: a leaf `2^32` is leaf 0. -/
theorem sphincs_truncation_collision :
    Sphincs.adrsPk ⟨.bottom, 0, 0⟩ = Sphincs.adrsPk ⟨.bottom, 0, 2 ^ 32⟩ := by decide

theorem xmss_truncation_collision_index :
    (Xm.XCall.leaf .bottom 0 #[]).address = (Xm.XCall.leaf .bottom (2 ^ 32) #[]).address := by decide

theorem xmss_truncation_collision_level :
    (Xm.XCall.node .bottom 0 0 ⟨0, 0⟩ ⟨0, 0⟩).address = (Xm.XCall.node .bottom 17 0 ⟨0, 0⟩ ⟨0, 0⟩).address := by decide

/-! ## Two legal roles that coincide: `WOTS_ENC` and the first `H_msg` call -/

def zeros16 : Sphincs.Digest := Vector.replicate 16 0

def zeros32 : Sphincs.Message := Vector.replicate 32 0

def encKey : Sphincs.OtsKey := ⟨.bottom, 0, 0⟩

/-- Bytes 16 to 31 of the `WOTS_ENC` address of `encKey`. -/
def encRoot : Sphincs.Digest := Vector.ofFn fun i => (Sphincs.adrsEnc encKey)[16 + i.val]'(by
    have := i.isLt; unfold Sphincs.Constants.N at this; unfold Sphincs.Constants.ADRS_LEN; omega)

theorem enc_legal : (Sp.SCall.wotsEnc encKey zeros32 0).Legal := by
  simp [Sp.SCall.Legal, Sphincs.OtsKey.Fits, encKey]

/-- With `PK.seed = 0^16` (so `rho = PK.seed`, and `PK.seed | PK.root` the 32 bytes of the address),
the `WOTS_ENC` digest hash of a key and call 0 of `H_msg` hash the same 84 bytes. The positive
lemma `sphincs_call_inj` is therefore about addressed calls only, and `H_msg` is a separate role. -/
theorem hMsg_wotsEnc_coincide :
    Sphincs.hMsgInput zeros16 zeros16 encRoot zeros32 0
      = (Sp.SCall.wotsEnc encKey zeros32 0).input zeros16 := by decide

end Wave3.Qrom.Extra

/-! ## The theorem -/

namespace Wave3.Qrom

open EthLib.Cryptography

theorem tweakEncoding_injective :
    -- XMSS: the hashed lanes determine the public parameter, the call site and every consumed value
    (∀ {P P' : Xmss.PublicParam} {c c' : Xm.XCall}, c.Legal → c'.Legal →
      c.input P = c'.input P' → P = P' ∧ c = c') ∧
    -- SPHINCS+: the hashed bytes determine `PK.seed`, the call site and every consumed value
    (∀ {pk pk' : Sphincs.PkSeed} {c c' : Sp.SCall}, c.Legal → c'.Legal →
      c.input pk = c'.input pk' → pk = pk' ∧ c = c') ∧
    -- the unaddressed hashes are separated from every addressed call
    (∀ (seed : Xmss.Seed) (P : Xmss.PublicParam) (c : Xm.XCall), c.Legal →
      Extra.xmssSchemeSeedInput seed ≠ c.input P) ∧
    (∀ (skPrf : Sphincs.HashOutput) (opt : Sphincs.PkSeed) (msg : Sphincs.Message)
      (pk : Sphincs.PkSeed) (c : Sp.SCall), c.Legal →
      Sphincs.packBytes skPrf ++ Sphincs.packBytes opt ++ Sphincs.framedMessage msg ≠ c.input pk) :=
  ⟨fun hc hc' h => Xm.xmss_call_inj hc hc' h, fun hc hc' h => Sp.sphincs_call_inj hc hc' h,
   Extra.xmss_schemeSeed_ne_addressed, Extra.sphincs_prfMsg_ne_addressed⟩

end Wave3.Qrom

open Wave3.Qrom in
#check @tweakEncoding_injective
#print axioms Wave3.Qrom.tweakEncoding_injective
#print axioms Wave3.Qrom.Extra.hMsg_wotsEnc_coincide
#print axioms Wave3.Qrom.Extra.sphincs_truncation_collision
#print axioms Wave3.Qrom.Extra.sphincs_hMsg_ne_addressed_of_not_enc
