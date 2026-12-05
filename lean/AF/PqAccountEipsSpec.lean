import EthLib.Execution.Evm

/-!
# EIP-8141 frame introspection, executable over `EthLib.Execution.Evm`

Blueprint node `EIPAA.FrameIntrospectionSpec` of
https://github.com/MuncleUscles/pq-evm-blueprints (`blueprints/pq-account-eips.blueprint.json`),
extending `baselines/eip-account-and-peerdas-specs/lean/PqAccountEipsSpec.lean` at
commit 9c20dbed771fe8d9e5be9d6df8f0515a1dbc0141.

Named revision.
* EIP-8141 at ethereum/EIPs@7188434ff8a816c192663fb8b150ae344ad52fa3
  (`EIPS/eip-8141.md`): DEFAULT/VERIFY/SENDER frames, flags, `APPROVE` (0xaa),
  `FRAMEDATACOPY` (0xb2) with its `frame_data` source, `FRAMEPARAM` (0xb3).
* Proof frames are the mode-4 frames of EIP-8504 (ethereum/EIPs#12672) / EIP-8288
  (`PROOF_FRAME_MODE = DEP_VERIFY_FRAME_MODE = 4`) whose data is `96*k` bytes of
  `(0^31 || scheme, data_hash, pk)` triples, as the node statement fixes. At the pinned
  8141 revision the proof mode is numbered 3; this file uses the node's number 4.

Memory effects use `EthLib.Execution.Evm.memoryExtend`, `memoryWrite`, `bufferBytes`
and `ceil32`, the functions EthLib's own `CALLDATACOPY` is built from.
-/

namespace EipAccountSpecs

open EthLib.Execution.Evm

set_option maxHeartbeats 100000

/-! ## Baseline declarations (unchanged from the blueprint baseline) -/

/-- EIP-8141 + EIP-8504/8288 frame execution modes (`PROOF_FRAME_MODE = 4`). -/
inductive FrameMode where
  | defaultMode : FrameMode -- 0
  | verifyMode  : FrameMode -- 1
  | senderMode  : FrameMode -- 2
  | proofMode   : FrameMode -- 4
  deriving DecidableEq, Repr

def LEANSPHINCS_SCHEME : UInt8 := 0x10
def LEANSTARK_SCHEME   : UInt8 := 0x11

/-- 96-byte dependency triple `(0^31 || scheme, data_hash, verification_key_hash)`. -/
structure RawDependencyTriple where
  zeroPad             : Vector UInt8 31
  scheme              : UInt8
  dataHash            : Vector UInt8 32
  verificationKeyHash : Vector UInt8 32
  deriving DecidableEq

def zeroHash32 : Vector UInt8 32 := Vector.replicate 32 0

/-- `data_hash == bytes(32)` stands for `compute_sig_hash(tx)`. -/
def resolveDependency (sigHash : Vector UInt8 32) (t : RawDependencyTriple) :
    UInt8 × Vector UInt8 32 × Vector UInt8 32 :=
  let msg := if t.dataHash = zeroHash32 then sigHash else t.dataHash
  (t.scheme, msg, t.verificationKeyHash)

/-! ## Frames and frame transactions -/

/-- The wire number of a mode. -/
def FrameMode.code : FrameMode → Nat
  | .defaultMode => 0
  | .verifyMode  => 1
  | .senderMode  => 2
  | .proofMode   => 4

def APPROVE_PAYMENT : Nat := 1
def APPROVE_EXECUTION : Nat := 2
def APPROVE_EXECUTION_AND_PAYMENT : Nat := 3
def APPROVE_SCOPE_MASK : Nat := 3
def ATOMIC_BATCH_FLAG : Nat := 4

/-- One frame `[mode, flags, target, limits, value, data]`, with `target` already resolved. -/
structure Frame where
  mode       : FrameMode
  flags      : Nat
  target     : ByteArray
  execLimit  : Nat
  stateLimit : Nat
  value      : Nat
  data       : ByteArray

structure FrameTx where
  sender  : ByteArray
  frames  : List Frame
  sigHash : Vector UInt8 32

/-- Byte `i` of a buffer, zero past its end. -/
def byteAt (d : ByteArray) (i : Nat) : UInt8 := d.data.getD i 0

/-- The `k`-th 96-byte triple of a mode-4 frame's data. -/
def tripleAt (d : ByteArray) (k : Nat) : RawDependencyTriple where
  zeroPad := Vector.ofFn fun i : Fin 31 => byteAt d (96 * k + i)
  scheme := byteAt d (96 * k + 31)
  dataHash := Vector.ofFn fun i : Fin 32 => byteAt d (96 * k + 32 + i)
  verificationKeyHash := Vector.ofFn fun i : Fin 32 => byteAt d (96 * k + 64 + i)

/-- All triples of a mode-4 frame's data. -/
def decodeTriples (d : ByteArray) : List RawDependencyTriple :=
  (List.range (d.size / 96)).map (tripleAt d)

/-- The resolved claims `dependencies(tx)` of one proof frame. -/
def frameClaims (sigHash : Vector UInt8 32) (f : Frame) : List (UInt8 × Vector UInt8 32 × Vector UInt8 32) :=
  (decodeTriples f.data).map (resolveDependency sigHash)

/-- A well-formed mode-4 data field: `96*k` bytes, `k ≥ 1`, every pad zero. -/
def proofDataOk (d : ByteArray) : Prop :=
  0 < d.size ∧ d.size % 96 = 0 ∧ ∀ t ∈ decodeTriples d, t.zeroPad = Vector.replicate 31 0

/-- Static validity of a frame (the per-frame asserts of the pinned draft). -/
def frameOk (tx : FrameTx) (f : Frame) : Prop :=
  f.target.size = 20 ∧
  (f.mode = .senderMode ∨ f.value = 0) ∧
  (if f.mode = .proofMode then f.flags = 0 ∧ f.stateLimit = 0 ∧ proofDataOk f.data
   else f.flags < 8) ∧
  (f.flags % 4 / 2 = 1 → f.target = tx.sender) ∧
  (f.flags / 4 % 2 = 1 → f.mode ≠ .verifyMode)

/-- Static validity of a frame transaction: every frame valid, proof frames lead. -/
def txValid (tx : FrameTx) : Prop :=
  (∀ f ∈ tx.frames, frameOk tx f) ∧
  ∀ i j (hi : i < tx.frames.length) (hj : j < tx.frames.length), i < j →
    tx.frames[j].mode = .proofMode → tx.frames[i].mode = .proofMode

/-! ## Execution state of one frame and the three instructions -/

/-- The part of an EVM frame these instructions read and write. -/
structure Ctx where
  tx             : FrameTx
  cur            : Nat          -- index of the executing transaction frame
  address        : ByteArray    -- `ADDRESS` of the executing call
  memory         : ByteArray
  senderApproved : Bool
  payer          : Option ByteArray
  balanceOk      : Bool         -- `resolved_target` can pay `max_cost`
  status         : List Nat     -- receipts of frames `0 .. cur-1`
  gasUsed        : List (Nat × Nat)

inductive Outcome where
  | halt                                -- exceptional halt
  | revert                              -- revert of the current call
  | next (c : Ctx) (push : List Nat)    -- continue, with the words pushed
  | exit (c : Ctx) (ret : ByteArray)    -- `APPROVE` success: frame returns `ret`

inductive Op where
  | frameParam (param frameIndex : Nat)
  | frameDataCopy (memOffset dataOffset length frameIndex : Nat)
  | approve (offset length scope : Nat)

/-- A big-endian address word. -/
def addrWord (a : ByteArray) : Nat := a.data.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- `frame_data(tx, current_frame, frame_index)` of the pinned draft. -/
def frameData (c : Ctx) (idx : Nat) : Option ByteArray :=
  match c.tx.frames[c.cur]? with
  | none => none
  | some cf =>
    if cf.mode = .proofMode then none else
    match c.tx.frames[idx]? with
    | none => none
    | some f => if f.mode = .proofMode then none else some f.data

/-- `FRAMEPARAM(param, frameIndex)`; `none` is an exceptional halt. -/
def frameParam (c : Ctx) (param idx : Nat) : Option Nat :=
  match c.tx.frames[idx]? with
  | none => none
  | some f =>
    match param with
    | 0x00 => some (addrWord f.target)
    | 0x01 => some f.execLimit
    | 0x02 => some f.mode.code
    | 0x03 => some f.flags
    | 0x04 => some f.data.size
    | 0x05 => if idx < c.cur then c.status[idx]? else none
    | 0x06 => some (f.flags % 4)
    | 0x07 => some (f.flags / 4 % 2)
    | 0x08 => some f.value
    | 0x09 => some f.stateLimit
    | 0x0A => if idx < c.cur then (c.gasUsed[idx]?).map Prod.fst else none
    | 0x0B => if idx < c.cur then (c.gasUsed[idx]?).map Prod.snd else none
    | _ => none

/-- Memory after growing it to hold `[start, start + len)`, in whole words. -/
def expandFor (m : ByteArray) (start len : Nat) : ByteArray :=
  if len = 0 then m else memoryExtend m (ceil32 (start + len) - m.size)

/-- One instruction step. -/
def step (c : Ctx) : Op → Outcome
  | .frameParam p i =>
    match frameParam c p i with
    | none => .halt
    | some v => .next c [v]
  | .frameDataCopy mo dof len i =>
    match frameData c i with
    | none => .halt
    | some d =>
      .next { c with memory := memoryWrite (expandFor c.memory mo len) mo (bufferBytes d dof len) } []
  | .approve off len scope =>
    match c.tx.frames[c.cur]? with
    | none => .halt
    | some f =>
      if f.mode = .proofMode then .halt
      else if c.address ≠ f.target then .revert
      else if scope = 0 ∨ scope > 3 ∨ scope &&& (f.flags % 4) ≠ scope then .revert
      else
        let ret := bufferBytes c.memory off len
        if scope = APPROVE_EXECUTION then
          if c.senderApproved ∨ f.target ≠ c.tx.sender then .revert
          else .exit { c with senderApproved := true } ret
        else if scope = APPROVE_PAYMENT then
          if c.payer.isSome ∨ !c.balanceOk ∨ !c.senderApproved then .revert
          else .exit { c with payer := some f.target } ret
        else
          if c.senderApproved ∨ c.payer.isSome ∨ f.target ≠ c.tx.sender ∨ !c.balanceOk then .revert
          else .exit { c with senderApproved := true, payer := some f.target } ret

/-! ## Lemmas -/

theorem pad_size (x : ByteArray) (n : Nat) (h : x.size ≤ n) :
    (if x.size = n then x else x ++ ByteArray.mk (Array.replicate (n - x.size) 0)).size = n := by
  by_cases e : x.size = n
  · rw [if_pos e]; exact e
  · rw [if_neg e, ByteArray.size_append]
    show x.size + (Array.replicate (n - x.size) (0 : UInt8)).size = n
    rw [Array.size_replicate]; omega

theorem bufferBytes_size (d : ByteArray) (s n : Nat) : (bufferBytes d s n).size = n := by
  unfold bufferBytes
  dsimp only
  split
  · apply pad_size; rw [ByteArray.size_extract]; omega
  · apply pad_size; simp

theorem memoryWrite_size (m v : ByteArray) (s : Nat) (h : s + v.size ≤ m.size) :
    (memoryWrite m s v).size = m.size := by
  unfold memoryWrite
  split
  · rfl
  · rw [ByteArray.copySlice_eq_append]
    simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_data]
    omega

theorem memoryWrite_readback (m v : ByteArray) (s : Nat) (hs : s ≤ m.size) :
    memoryReadBytes (memoryWrite m s v) s v.size = v := by
  unfold memoryReadBytes memoryWrite
  by_cases hv : v.size = 0
  · simp only [hv, if_true]
    apply ByteArray.ext
    rw [← ByteArray.size_data] at hv
    exact (Array.eq_empty_of_size_eq_zero hv).symm
  · simp only [hv, if_false]
    rw [ByteArray.copySlice_eq_append]
    have hA : (m.extract 0 s).size = s := by simp; omega
    have h1 : v.extract 0 (0 + v.size) = v := by simp
    rw [h1, ByteArray.append_assoc]
    have := ByteArray.extract_append_size_add' (a := m.extract 0 s)
      (b := v ++ m.extract (s + min v.size (v.data.size - 0)) m.data.size) (i := 0) (j := v.size) hA.symm
    simp only [Nat.add_zero] at this
    rw [this, ByteArray.extract_append_eq_left rfl]

theorem expandFor_size (m : ByteArray) (s n : Nat) (hn : n ≠ 0) :
    s + n ≤ (expandFor m s n).size := by
  unfold expandFor memoryExtend
  rw [if_neg hn]
  have hc : s + n ≤ ceil32 (s + n) := by
    unfold ceil32 WORD_BYTES; split <;> omega
  by_cases e : ceil32 (s + n) - m.size = 0
  · rw [if_pos e]; omega
  · rw [if_neg e, ByteArray.size_append]
    show s + n ≤ m.size + (Array.replicate _ (0 : UInt8)).size
    rw [Array.size_replicate]; omega

theorem decodeTriples_length (d : ByteArray) : (decodeTriples d).length = d.size / 96 := by
  simp [decodeTriples]

/-! ## The selected theorem -/

/-- Well-formedness of frame-introspection execution under a statically valid frame
transaction: what `FRAMEPARAM`, `FRAMEDATACOPY` and `APPROVE` can return, which data they
can read, and which approval effects they can cause.

1. `FRAMEDATACOPY` succeeds only from a non-proof frame on an existing non-proof frame; it
   writes exactly `bufferBytes data dataOffset length` (zero-padded `CALLDATACOPY` reading) at
   `memOffset`, the memory then holds the range, and nothing but memory changes.
2. A proof frame's data is never readable, from any frame.
3. `FRAMEPARAM` halts on an out-of-range index and on `status` of the current or a later
   frame; `MODE` is in `{0,1,2,4}`, `ALLOWED_SCOPE < 4`, `ATOMIC_BATCH < 2`, and a proof
   frame's `DATA_LENGTH` is a positive multiple of 96. It changes no state.
4. A mode-4 frame decodes into exactly `DATA_LENGTH / 96` triples, all with zero pad, whose
   resolved claims substitute `compute_sig_hash(tx)` exactly for a zero `data_hash`.
5. `APPROVE` never succeeds in a proof frame; on success `ADDRESS = resolved_target`, the
   scope is a non-empty subset of the frame's allowed scope, sender approval is only ever set
   by `tx.sender`'s own frame, `payer` is only set (once) to `resolved_target` and only after
   sender approval, and the transaction, frame index and memory are unchanged. -/
theorem frameIntrospection_well_formed (c : Ctx) (hv : txValid c.tx) :
    -- 1
    (∀ mo dof len i c' w, step c (.frameDataCopy mo dof len i) = .next c' w →
      ∃ cf f, c.tx.frames[c.cur]? = some cf ∧ cf.mode ≠ .proofMode ∧
        c.tx.frames[i]? = some f ∧ f.mode ≠ .proofMode ∧ w = [] ∧
        c' = { c with memory := c'.memory } ∧
        (len ≠ 0 → mo + len ≤ c'.memory.size ∧
          memoryReadBytes c'.memory mo len = bufferBytes f.data dof len)) ∧
    -- 2
    (∀ mo dof len i f, c.tx.frames[i]? = some f → f.mode = .proofMode →
      step c (.frameDataCopy mo dof len i) = .halt) ∧
    -- 3
    (∀ p i, c.tx.frames.length ≤ i → step c (.frameParam p i) = .halt) ∧
    (∀ i, c.cur ≤ i → step c (.frameParam 5 i) = .halt) ∧
    (∀ p i c' w, step c (.frameParam p i) = .next c' w → c' = c ∧ ∃ v, w = [v] ∧
      (p = 2 → v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 4) ∧ (p = 6 → v < 4) ∧ (p = 7 → v < 2) ∧
      (∀ f, c.tx.frames[i]? = some f → f.mode = .proofMode → p = 4 → 0 < v ∧ v % 96 = 0)) ∧
    -- 4
    (∀ f ∈ c.tx.frames, f.mode = .proofMode →
      96 * (decodeTriples f.data).length = f.data.size ∧
      (∀ t ∈ decodeTriples f.data, t.zeroPad = Vector.replicate 31 0) ∧
      (frameClaims c.tx.sigHash f).length = f.data.size / 96 ∧
      ∀ t ∈ decodeTriples f.data,
        resolveDependency c.tx.sigHash t =
          (t.scheme, (if t.dataHash = zeroHash32 then c.tx.sigHash else t.dataHash),
            t.verificationKeyHash)) ∧
    -- 5
    (∀ off len scope c' r, step c (.approve off len scope) = .exit c' r →
      ∃ f, c.tx.frames[c.cur]? = some f ∧ f.mode ≠ .proofMode ∧ c.address = f.target ∧
        0 < scope ∧ scope ≤ 3 ∧ scope &&& (f.flags % 4) = scope ∧
        c'.tx = c.tx ∧ c'.cur = c.cur ∧ c'.memory = c.memory ∧ r.size = len ∧
        (c'.senderApproved = true) ∧
        (c'.senderApproved ≠ c.senderApproved → f.target = c.tx.sender) ∧
        (c'.payer ≠ c.payer → c.payer = none ∧ c'.payer = some f.target ∧ c.balanceOk = true)) := by
  obtain ⟨hframes, _⟩ := hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro mo dof len i c' w h
    unfold step frameData at h
    rcases hcf : c.tx.frames[c.cur]? with _ | cf <;> simp only [hcf] at h
    · cases h
    by_cases hcm : cf.mode = .proofMode <;> simp only [hcm, if_true, if_false] at h
    · cases h
    rcases hf : c.tx.frames[i]? with _ | f <;> simp only [hf] at h
    · cases h
    by_cases hfm : f.mode = .proofMode <;> simp only [hfm, if_true, if_false] at h
    · cases h
    simp only [Outcome.next.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨cf, f, rfl, hcm, rfl, hfm, rfl, rfl, fun hl => ?_⟩
    have hsz := expandFor_size c.memory mo len hl
    constructor
    · rw [memoryWrite_size _ _ _ (by rw [bufferBytes_size]; exact hsz)]
      exact hsz
    · have := memoryWrite_readback (expandFor c.memory mo len) (bufferBytes f.data dof len) mo
        (by omega)
      rwa [bufferBytes_size] at this
  · intro mo dof len i f hf hm
    have hn : frameData c i = none := by
      unfold frameData
      rcases hcf : c.tx.frames[c.cur]? with _ | cf
      · rfl
      · simp [hf, hm]
    simp only [step, hn]
  · intro p i hi
    have hn : frameParam c p i = none := by
      unfold frameParam; simp [List.getElem?_eq_none hi]
    simp only [step, hn]
  · intro i hi
    have hn : frameParam c 5 i = none := by
      unfold frameParam
      rcases hf : c.tx.frames[i]? with _ | f
      · rfl
      · simp [show ¬ i < c.cur by omega]
    simp only [step, hn]
  · intro p i c' w h
    unfold step at h
    rcases hp : frameParam c p i with _ | v <;> simp only [hp] at h
    · cases h
    simp only [Outcome.next.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, v, rfl, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      unfold frameParam at hp
      rcases hf : c.tx.frames[i]? with _ | f <;> simp only [hf] at hp
      · cases hp
      simp only [Option.some.injEq] at hp
      subst hp
      cases f.mode <;> simp [FrameMode.code]
    · rintro rfl
      unfold frameParam at hp
      rcases hf : c.tx.frames[i]? with _ | f <;> simp only [hf] at hp
      · cases hp
      simp only [Option.some.injEq] at hp
      omega
    · rintro rfl
      unfold frameParam at hp
      rcases hf : c.tx.frames[i]? with _ | f <;> simp only [hf] at hp
      · cases hp
      simp only [Option.some.injEq] at hp
      omega
    · intro f hf hm hp4
      subst hp4
      unfold frameParam at hp
      simp only [hf, Option.some.injEq] at hp
      subst hp
      have hok := (hframes f (List.mem_of_getElem? hf)).2.2.1
      simp only [hm, if_true] at hok
      exact ⟨hok.2.2.1, hok.2.2.2.1⟩
  · intro f hmem hm
    have hok := (hframes f hmem).2.2.1
    simp only [hm, if_true] at hok
    obtain ⟨_, _, hpos, hmod, hpad⟩ := hok
    refine ⟨?_, hpad, ?_, fun t _ => rfl⟩
    · rw [decodeTriples_length]; omega
    · simp [frameClaims, decodeTriples_length]
  · intro off len scope c' r h
    unfold step at h
    rcases hcf : c.tx.frames[c.cur]? with _ | f <;> simp only [hcf] at h
    · cases h
    by_cases hm : f.mode = .proofMode
    · simp [hm] at h
    by_cases ha : c.address ≠ f.target
    · simp [hm, ha] at h
    simp only [ne_eq, Classical.not_not] at ha
    by_cases hs : scope = 0 ∨ scope > 3 ∨ scope &&& (f.flags % 4) ≠ scope
    · simp only [hm, ha, hs, if_true, if_false, ne_eq, not_true_eq_false] at h
      cases h
    rw [if_neg hm, if_neg (fun h' => h' ha), if_neg hs] at h
    simp only [not_or, Nat.not_lt, gt_iff_lt, Classical.not_not, ne_eq] at hs
    obtain ⟨hs0, hs3, hsub⟩ := hs
    refine ⟨f, rfl, hm, ha, Nat.pos_of_ne_zero hs0, hs3, hsub, ?_⟩
    split at h
    · split at h
      · cases h
      · cases h
        refine ⟨rfl, rfl, rfl, bufferBytes_size _ _ _, ?_, ?_, ?_⟩ <;> simp_all
    · split at h
      · split at h
        · cases h
        · cases h
          refine ⟨rfl, rfl, rfl, bufferBytes_size _ _ _, ?_, ?_, ?_⟩ <;> simp_all
      · split at h
        · cases h
        · cases h
          refine ⟨rfl, rfl, rfl, bufferBytes_size _ _ _, ?_, ?_, ?_⟩ <;> simp_all

/-! ## Checked examples -/

def addrA : ByteArray := ⟨Array.replicate 20 0xaa⟩
def addrB : ByteArray := ⟨Array.replicate 20 0xbb⟩
def sigH : Vector UInt8 32 := Vector.replicate 32 7

/-- One mode-4 triple `(0^31 || 0x10, 0^32, pk)` with a raw zero `data_hash`. -/
def proofData : ByteArray :=
  ⟨Array.replicate 31 0 ++ #[0x10] ++ Array.replicate 32 0 ++ Array.replicate 32 9⟩

def proofFrame : Frame := ⟨.proofMode, 0, addrB, 0, 0, 0, proofData⟩
def verifyFrame : Frame := ⟨.verifyMode, 3, addrA, 0, 0, 0, ⟨#[1, 2, 3]⟩⟩
def defaultFrame : Frame := ⟨.defaultMode, 0, addrB, 0, 0, 0, .empty⟩
def tx0 : FrameTx := ⟨addrA, [proofFrame, verifyFrame, defaultFrame], sigH⟩

def ctxAt (i : Nat) (addr : ByteArray) : Ctx :=
  ⟨tx0, i, addr, .empty, false, none, true, [1], [(0, 0)]⟩

/-- Raw zero `data_hash` against the resolved hash: the wire holds `bytes(32)`, the claim
holds `compute_sig_hash(tx)`. -/
example : (decodeTriples proofData).map (·.dataHash) = [zeroHash32] ∧
    frameClaims sigH proofFrame = [(0x10, sigH, Vector.replicate 32 9)] := by
  decide

/-- A malformed row: a nonzero pad byte, and a 95-byte field, both fail `proofDataOk`. -/
example : ¬ proofDataOk ⟨#[1] ++ Array.replicate 30 0 ++ #[0x10] ++ Array.replicate 64 0⟩ := by
  intro ⟨_, _, h⟩
  have := h _ (by simp [decodeTriples]; exact ⟨0, by decide, rfl⟩)
  revert this; decide

example : ¬ proofDataOk ⟨Array.replicate 95 0⟩ := by
  intro ⟨_, h, _⟩; revert h; decide

/-- A DEFAULT-frame spoof: code at `addrB` running a DEFAULT frame cannot approve
execution, and nor can any frame whose `ADDRESS` is not its resolved target. -/
example : step (ctxAt 2 addrB) (.approve 0 0 APPROVE_EXECUTION) = .revert := rfl
example : step (ctxAt 1 addrB) (.approve 0 0 APPROVE_EXECUTION) = .revert := rfl

/-- The VERIFY frame of the sender does approve execution. -/
example : ∃ c', step (ctxAt 1 addrA) (.approve 0 0 APPROVE_EXECUTION) = .exit c' .empty ∧
    c'.senderApproved = true := ⟨_, rfl, rfl⟩

/-- An out-of-bounds copy: reading past a frame's 3 data bytes zero-pads; reading a
missing frame or the proof frame halts. -/
def Outcome.memory? : Outcome → Option ByteArray
  | .next c _ => some c.memory
  | _ => none

example : (step (ctxAt 2 addrB) (.frameDataCopy 0 1 4 1)).memory?.map (memoryReadBytes · 0 4) =
    some ⟨#[2, 3, 0, 0]⟩ := by decide
example : step (ctxAt 2 addrB) (.frameDataCopy 0 0 1 3) = .halt := rfl
example : step (ctxAt 2 addrB) (.frameDataCopy 0 0 0 0) = .halt := rfl
example : step (ctxAt 0 addrB) (.frameDataCopy 0 0 0 1) = .halt := rfl


/-! ## Round 2: state-derived guards, payer rollback, mode revisions, and an `Evm` extension

Round 1's `Ctx.balanceOk` was an assumed Boolean. Here it is *derived*: `XCtx` carries
account balances and nonces, the transaction's fee fields, and `payOk` computes the guard
`max_cost ≤ balance(resolved_target) ∧ nonce(sender) = tx.nonce` from that state. A successful
payment approval debits `max_cost` from the payer and bumps the sender nonce (`collect`).
`runFrame` executes an instruction list and restores the approval/payer/account state on
halt or revert. `FrameEvm` embeds an explicit `EthLib.Execution.Evm.Evm fork Meter` whose
`memory`, `pc`, `output`, `running` and `message.currentTarget` (as `ADDRESS`) the three
instructions read and write. -/

/-- The account view the guards read. -/
structure Accounts where
  balance : ByteArray → Nat
  nonce   : ByteArray → Nat

/-- Frame transaction with its fee fields. -/
structure FeeTx where
  tx           : FrameTx
  nonce        : Nat
  maxFeePerGas : Nat

/-- Total gas the frames may use: the sum of their execution and state limits. -/
def totalGasLimit (tx : FrameTx) : Nat :=
  (tx.frames.map fun f => f.execLimit + f.stateLimit).foldl (· + ·) 0

/-- `max_cost` collected from the payer (blob and intrinsic gas not modeled). -/
def maxCost (t : FeeTx) : Nat := totalGasLimit t.tx * t.maxFeePerGas

structure Approval where
  senderApproved : Bool
  payer          : Option ByteArray
  accts          : Accounts

structure XCtx where
  ft      : FeeTx
  cur     : Nat
  address : ByteArray
  memory  : ByteArray
  appr    : Approval
  status  : List Nat
  gasUsed : List (Nat × Nat)

/-- The payment guard, computed from state (round 1 assumed it). -/
def payOk (x : XCtx) : Bool :=
  match x.ft.tx.frames[x.cur]? with
  | none => false
  | some f => decide (maxCost x.ft ≤ x.appr.accts.balance f.target ∧
      x.appr.accts.nonce x.ft.tx.sender = x.ft.nonce)

/-- The round-1 context a state projects to; its `balanceOk` is `payOk`. -/
def XCtx.toCtx (x : XCtx) : Ctx :=
  ⟨x.ft.tx, x.cur, x.address, x.memory, x.appr.senderApproved, x.appr.payer, payOk x,
    x.status, x.gasUsed⟩

/-- Charge `max_cost` to `p` and increment the sender nonce. -/
def collect (x : XCtx) (p : ByteArray) : Accounts where
  balance a := if a = p then x.appr.accts.balance a - maxCost x.ft else x.appr.accts.balance a
  nonce a := if a = x.ft.tx.sender then x.appr.accts.nonce a + 1 else x.appr.accts.nonce a

inductive XOutcome where
  | halt
  | revert
  | next (x : XCtx) (push : List Nat)
  | exit (x : XCtx) (ret : ByteArray)

/-- One step over the extended state: the round-1 `step` on the projection, then the
account effects of a new payer. -/
def xstep (x : XCtx) (op : Op) : XOutcome :=
  match step x.toCtx op with
  | .halt => .halt
  | .revert => .revert
  | .next c w => .next { x with memory := c.memory } w
  | .exit c r =>
    let accts := match c.payer, x.appr.payer with
      | some p, none => collect x p
      | _, _ => x.appr.accts
    .exit { x with appr := ⟨c.senderApproved, c.payer, accts⟩ } r

/-- Run a frame's instructions from `s`; on halt or revert the approval, payer and accounts
roll back to `s`'s. Returns the state after the frame and whether it succeeded. -/
def runFrame (s : XCtx) : XCtx → List Op → XCtx × Bool
  | x, [] => (x, true)
  | x, op :: ops =>
    match xstep x op with
    | .halt | .revert => ({ x with appr := s.appr }, false)
    | .next x' _ => runFrame s x' ops
    | .exit x' _ => (x', true)

theorem runFrame_rollback (s : XCtx) :
    ∀ (ops : List Op) (x : XCtx), (runFrame s x ops).2 = false → (runFrame s x ops).1.appr = s.appr
  | [], _, h => by simp [runFrame] at h
  | op :: ops, x, h => by
    unfold runFrame at h ⊢
    cases hx : xstep x op with
    | halt => simp only [hx]
    | revert => simp only [hx]
    | next x' w => simp only [hx] at h ⊢; exact runFrame_rollback s ops x' h
    | exit x' r => simp only [hx] at h; cases h

theorem xstep_next_appr (x x' : XCtx) (op : Op) (w : List Nat) (h : xstep x op = .next x' w) :
    x'.appr = x.appr ∧ x'.ft = x.ft ∧ x'.cur = x.cur := by
  unfold xstep at h
  split at h <;> cases h; exact ⟨rfl, rfl, rfl⟩

/-- The extended `APPROVE` takes the payment guard from state: a new payer had
`max_cost` and the expected sender nonce, and is debited exactly `max_cost` while the
sender nonce goes up by one. -/
theorem xapprove_payment (x x' : XCtx) (off len scope : Nat) (r : ByteArray)
    (h : xstep x (.approve off len scope) = .exit x' r) (hp : x'.appr.payer ≠ x.appr.payer) :
    ∃ f p, x.ft.tx.frames[x.cur]? = some f ∧ x'.appr.payer = some p ∧ p = f.target ∧
      x.appr.payer = none ∧ maxCost x.ft ≤ x.appr.accts.balance p ∧
      x.appr.accts.nonce x.ft.tx.sender = x.ft.nonce ∧
      x'.appr.accts.balance p = x.appr.accts.balance p - maxCost x.ft ∧
      x'.appr.accts.nonce x.ft.tx.sender = x.ft.nonce + 1 := by
  unfold xstep at h
  split at h
  · cases h
  · cases h
  · cases h
  · rename_i c r' hs
    cases h
    unfold step at hs
    rcases hcf : x.toCtx.tx.frames[x.toCtx.cur]? with _ | f <;> simp only [hcf] at hs
    · cases hs
    have hcf' : x.ft.tx.frames[x.cur]? = some f := hcf
    have hpo : payOk x = true → maxCost x.ft ≤ x.appr.accts.balance f.target ∧
        x.appr.accts.nonce x.ft.tx.sender = x.ft.nonce := by
      unfold payOk; rw [hcf']; simp
    simp only [XCtx.toCtx] at hs hp ⊢
    by_cases hm : f.mode = .proofMode
    · simp only [hm, ↓reduceIte, not_true_eq_false, not_false_eq_true, ne_eq] at hs; cases hs
    simp only [hm, ↓reduceIte, not_true_eq_false, not_false_eq_true, ne_eq] at hs
    by_cases ha : x.address ≠ f.target
    · simp only [ha, ↓reduceIte, not_true_eq_false, not_false_eq_true, ne_eq] at hs; cases hs
    simp only [ha, ↓reduceIte, not_true_eq_false, not_false_eq_true, ne_eq] at hs
    by_cases hs3 : scope = 0 ∨ scope > 3 ∨ scope &&& (f.flags % 4) ≠ scope
    · simp only [hs3, ↓reduceIte, not_true_eq_false, not_false_eq_true, ne_eq] at hs; cases hs
    simp only [hs3, ↓reduceIte, not_true_eq_false, not_false_eq_true, ne_eq] at hs
    by_cases he : scope = APPROVE_EXECUTION
    · simp only [he, ↓reduceIte] at hs
      by_cases hg : x.appr.senderApproved = true ∨ ¬f.target = x.ft.tx.sender
      · simp only [hg, ↓reduceIte] at hs; cases hs
      · simp only [hg, ↓reduceIte] at hs; cases hs; exact absurd rfl hp
    simp only [he, ↓reduceIte] at hs
    by_cases hpay : scope = APPROVE_PAYMENT
    · simp only [hpay, ↓reduceIte] at hs
      by_cases hg : x.appr.payer.isSome = true ∨ (!payOk x) = true ∨ (!x.appr.senderApproved) = true
      · simp only [hg, ↓reduceIte] at hs; cases hs
      · simp only [hg, ↓reduceIte] at hs
        cases hs
        simp at hg
        obtain ⟨hn, hb, _⟩ := hg
        obtain ⟨h1, h2⟩ := hpo hb
        refine ⟨f, f.target, hcf', rfl, rfl, hn, h1, h2, ?_, ?_⟩
        · simp [hn, collect]
        · simp [hn, collect, h2]
    simp only [hpay, ↓reduceIte] at hs
    by_cases hg : x.appr.senderApproved = true ∨ x.appr.payer.isSome = true ∨ ¬f.target = x.ft.tx.sender ∨ (!payOk x) = true
    · simp only [hg, ↓reduceIte] at hs; cases hs
    · simp only [hg, ↓reduceIte] at hs
      cases hs
      simp at hg
      obtain ⟨_, hn, _, hb⟩ := hg
      obtain ⟨h1, h2⟩ := hpo hb
      refine ⟨f, f.target, hcf', rfl, rfl, hn, h1, h2, ?_, ?_⟩
      · simp [hn, collect]
      · simp [hn, collect, h2]

/-! ### Mode numbering: EIP-8141@7188434f (proof = 3) versus the node (proof = 4) -/

/-- Wire decoding of a frame mode, with the proof mode at `proofCode`. -/
def modeOfWire (proofCode : Nat) (n : Nat) : Option FrameMode :=
  if n = 0 then some .defaultMode else if n = 1 then some .verifyMode
  else if n = 2 then some .senderMode else if n = proofCode then some .proofMode else none

/-- The translation of wire modes from 8141@7188434f to the node: swap 3 and 4. -/
def wire8141ToNode (n : Nat) : Nat := if n = 3 then 4 else if n = 4 then 3 else n

/-- Proved translation: decoding the translated number with the node's numbering is decoding
the original with 8141@7188434f's numbering, for every wire value. -/
theorem mode_translation (n : Nat) : modeOfWire 4 (wire8141ToNode n) = modeOfWire 3 n := by
  unfold modeOfWire wire8141ToNode
  by_cases h3 : n = 3
  · subst h3; rfl
  by_cases h4 : n = 4
  · subst h4; rfl
  simp only [h3, h4, ↓reduceIte]

theorem modeOfWire_code (m : FrameMode) : modeOfWire 4 m.code = some m := by
  cases m <;> rfl

/-! ### Atomic batches (as read from EIP-8141@7188434f): a flagged frame is SENDER and is
followed by a SENDER frame. -/

def atomicOk (tx : FrameTx) : Prop :=
  ∀ i (hi : i < tx.frames.length), tx.frames[i].flags / 4 % 2 = 1 →
    tx.frames[i].mode = .senderMode ∧ ∃ g, tx.frames[i + 1]? = some g ∧ g.mode = .senderMode

/-- Round-2 static validity: round 1's `txValid`, atomic batches, and the gas budget the
payer is charged for. -/
def txValidX (t : FeeTx) (gasCap : Nat) : Prop :=
  txValid t.tx ∧ atomicOk t.tx ∧ totalGasLimit t.tx ≤ gasCap

/-! ### Embedding into an explicit `EthLib.Execution.Evm.Evm` -/

/-- An EthLib EVM frame extended with the frame-transaction state. -/
structure FrameEvm (fork : EthLib.Base.Fork) (Meter : Type) where
  evm : Evm fork Meter
  x   : XCtx

def addrBytes (a : EthLib.Base.Address) : ByteArray := ⟨a.toArray⟩

/-- The extended state seen by the instructions: `ADDRESS` is the EVM message's
`currentTarget`, memory is the EVM's memory. -/
def FrameEvm.view {fork Meter} (s : FrameEvm fork Meter) : XCtx :=
  { s.x with address := addrBytes s.evm.message.currentTarget, memory := s.evm.memory }

inductive EvmOutcome (fork : EthLib.Base.Fork) (Meter : Type) where
  | halt
  | revert
  | next (s : FrameEvm fork Meter) (push : List Nat)
  | exit (s : FrameEvm fork Meter) (ret : ByteArray)

/-- The three instructions on the extended EVM: success advances `pc` and stores memory;
`APPROVE` stops the frame with its return data as `output`. -/
def evmStep {fork Meter} (s : FrameEvm fork Meter) (op : Op) : EvmOutcome fork Meter :=
  match xstep s.view op with
  | .halt => .halt
  | .revert => .revert
  | .next x' w => .next ⟨{ s.evm with memory := x'.memory, pc := s.evm.pc + 1 }, x'⟩ w
  | .exit x' r => .exit ⟨{ s.evm with output := r, running := false }, x'⟩ r

/-- The relation between the EVM extension and the specified transitions: every EVM step is
exactly an `xstep` of its view (and hence a round-1 `step` of the projection), and touches
only `pc`/`memory` or `output`/`running` of the EthLib frame. -/
theorem evmStep_spec {fork Meter} (s : FrameEvm fork Meter) (op : Op) :
    (∀ s' w, evmStep s op = .next s' w ↔ ∃ x', xstep s.view op = .next x' w ∧
      s' = ⟨{ s.evm with memory := x'.memory, pc := s.evm.pc + 1 }, x'⟩) ∧
    (∀ s' r, evmStep s op = .exit s' r ↔ ∃ x', xstep s.view op = .exit x' r ∧
      s' = ⟨{ s.evm with output := r, running := false }, x'⟩) ∧
    (evmStep s op = .halt ↔ xstep s.view op = .halt) ∧
    (evmStep s op = .revert ↔ xstep s.view op = .revert) := by
  unfold evmStep
  cases xstep s.view op with
  | halt => simp
  | revert => simp
  | next x' w =>
    refine ⟨fun s' w' => ⟨fun h => ?_, fun ⟨y, hy, hs⟩ => ?_⟩, by simp, by simp, by simp⟩
    · cases h; exact ⟨x', rfl, rfl⟩
    · cases hy; subst hs; rfl
  | exit x' r =>
    refine ⟨by simp, fun s' r' => ⟨fun h => ?_, fun ⟨y, hy, hs⟩ => ?_⟩, by simp, by simp⟩
    · cases h; exact ⟨x', rfl, rfl⟩
    · cases hy; subst hs; rfl

/-- `FRAMEDATACOPY` on the EVM extension: the EthLib memory reads back the frame data. -/
theorem evm_frameDataCopy {fork Meter} (s : FrameEvm fork Meter) (hv : txValid s.x.ft.tx)
    (mo dof len i : Nat) (s' : FrameEvm fork Meter) (w : List Nat)
    (h : evmStep s (.frameDataCopy mo dof len i) = .next s' w) (hl : len ≠ 0) :
    ∃ f, s.x.ft.tx.frames[i]? = some f ∧ f.mode ≠ .proofMode ∧ s'.evm.pc = s.evm.pc + 1 ∧
      memoryReadBytes s'.evm.memory mo len = bufferBytes f.data dof len := by
  obtain ⟨x', hx, rfl⟩ := ((evmStep_spec s _).1 s' w).1 h
  unfold xstep at hx
  split at hx <;> try cases hx
  rename_i _ c hst
  obtain ⟨_, f, _, _, hf, hfm, _, _, hmem⟩ :=
    (frameIntrospection_well_formed s.view.toCtx hv).1 mo dof len i c w hst
  exact ⟨f, hf, hfm, rfl, (hmem hl).2⟩

/-! ### Round-2 examples -/

def acctsRich : Accounts := ⟨fun a => if a = addrA then 1000 else 0, fun _ => 5⟩
def ft0 : FeeTx := ⟨tx0, 5, 1⟩
def xAt (i : Nat) (addr : ByteArray) (approved : Bool) (accts : Accounts) : XCtx :=
  ⟨ft0, i, addr, .empty, ⟨approved, none, accts⟩, [1], [(0, 0)]⟩

/-- A DEFAULT-frame spoof is still rejected on the extended state. -/
example : (match xstep (xAt 2 addrB false acctsRich) (.approve 0 0 APPROVE_EXECUTION) with
    | .revert => true | _ => false) = true := by decide

/-- Payment from the sender's VERIFY frame succeeds when the state has the balance and nonce,
and the payer is debited `max_cost` (here 0 gas limits, so 0) with the nonce bumped. -/
example : (match xstep (xAt 1 addrA true acctsRich) (.approve 0 0 APPROVE_PAYMENT) with
    | .exit x' _ => x'.appr.payer == some addrA && x'.appr.accts.nonce addrA == 6
    | _ => false) = true := by decide

/-- A wrong nonce in state makes the derived guard fail: payment reverts. -/
example : (match xstep (xAt 1 addrA true ⟨acctsRich.balance, fun _ => 4⟩)
    (.approve 0 0 APPROVE_PAYMENT) with | .revert => true | _ => false) = true := by decide

/-- Rollback: a frame that approves payment and then halts (FRAMEPARAM status of its own
frame) leaves no payer and the accounts unchanged. -/
def x1 : XCtx := xAt 1 addrA true acctsRich
def runOk := runFrame x1 x1 [.frameParam 2 0, .approve 0 0 APPROVE_PAYMENT, .frameParam 5 1]
def runBad := runFrame x1 x1 [.frameParam 2 0, .frameParam 5 1, .approve 0 0 APPROVE_PAYMENT]

/-- Control: the frame exits at APPROVE with the payer set (later ops are not run). -/
example : runOk.2 = true ∧ runOk.1.appr.payer = some addrA := by decide

/-- Rollback: a frame that halts (FRAMEPARAM status of its own frame) keeps no payer and the
accounts' nonce unchanged. -/
example : runBad.2 = false ∧ runBad.1.appr.payer = none ∧ runBad.1.appr.accts.nonce addrA = 5 := by
  decide

/-- Proof-read: frame data of the proof frame is unreadable through the extension too. -/
example : (match xstep (xAt 2 addrB false acctsRich) (.frameDataCopy 0 0 32 0) with
    | .halt => true | _ => false) = true := by decide

/-- Out of bounds: index 3 of a 3-frame transaction halts; FRAMEPARAM 2 of frame 0 is 4. -/
example : (match xstep (xAt 2 addrB false acctsRich) (.frameParam 2 3) with
    | .halt => true | _ => false) = true := by decide
example : (match xstep (xAt 2 addrB false acctsRich) (.frameParam 2 0) with
    | .next _ w => w == [4] | _ => false) = true := by decide

/-- Malformed atomic batch: a flagged frame that is not SENDER violates `atomicOk`. -/
example : ¬ atomicOk ⟨addrA, [⟨.verifyMode, 4, addrA, 0, 0, 0, .empty⟩], sigH⟩ := by
  intro h; have := (h 0 (by decide) (by decide)).1; cases this

/-- The translation on concrete wire values. -/
example : modeOfWire 3 3 = some .proofMode ∧ modeOfWire 4 4 = some .proofMode ∧
    modeOfWire 4 3 = none := by decide

end EipAccountSpecs

#print axioms EipAccountSpecs.frameIntrospection_well_formed
#print axioms EipAccountSpecs.runFrame_rollback
#print axioms EipAccountSpecs.xapprove_payment
#print axioms EipAccountSpecs.mode_translation
#print axioms EipAccountSpecs.evmStep_spec
#print axioms EipAccountSpecs.evm_frameDataCopy
