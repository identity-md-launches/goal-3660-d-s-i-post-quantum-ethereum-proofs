import SphincsVerifierConformance
import EthLib.Cryptography.Sphincs.Serialization

namespace VAReplay
open EthLib.Cryptography.Sphincs

def toLib (bs : List VA.Byte) : ByteArray :=
  ByteArray.mk (bs.toArray.map fun b => UInt8.ofNat b.val)

def fromLib (bs : ByteArray) : List VA.Byte :=
  bs.data.toList.map fun b => Fin.ofNat 256 b.toNat

def vec (f : VA.Bytes n) : Vector UInt8 n :=
  Vector.ofFn fun i => UInt8.ofNat (f i).val

def oracle (exit variant : Nat) : VA.Oracle := fun bs =>
  if bs.length = 68 then
    if (bs[19]!).val = exit then Vector.replicate 32 0
    else Vector.ofFn fun i => if i.val % 2 = 0 then 255 else 85
  else
    let x := bs.foldl (fun acc b => (65599*acc + b.val) % 4294967291) variant
    Vector.ofFn fun i => Fin.ofNat 256 (x / 2^(i.val%17) + 71*i.val)

def keccakOracle : VA.Oracle := fun bs =>
  let v := EthLib.Cryptography.Sphincs.hash (toLib bs)
  v.map fun b => Fin.ofNat 256 b.toNat

def libTrace (H : VA.Oracle) (pk : PublicKey) (m : Message) (sig : Signature) :
    Bool × List (List VA.Byte) :=
  let query (bs : ByteArray) : StateM (List (List VA.Byte)) (Vector UInt8 32) := do
    let bs := fromLib bs
    modify (bs :: ·)
    return (H bs).map fun b => UInt8.ofNat b.val
  let (accepted, inputs) := (verifyWith query pk m sig).run []
  (accepted, inputs.reverse)

def label : VA.Exit → String
  | .bottomCodeword => "bottom"
  | .middleCodeword => "middle"
  | .topCodeword => "top"
  | .complete => "complete"

def check (name : String) (H : VA.Oracle) (expected : Option (VA.Exit × Bool))
    (pk : VA.PublicKey) (m : VA.Bytes 32) (bs : List VA.Byte) : IO Unit := do
  IO.eprintln s!"replaying {name}"
  let some modelSig := VA.decodeSignature bs | throw <| IO.userError "model decode failed"
  let .ok libSig := decodeSignature (toLib bs) | throw <| IO.userError "EthLib decode failed"
  unless VA.encodeSignature modelSig == bs && fromLib (encodeSignature libSig) == bs do
    throw <| IO.userError "signature codec mismatch"
  for invalid in [bs.take 7739, bs ++ [1]] do
    unless (VA.decodeSignature invalid).isNone && (decodeSignature (toLib invalid)).toOption.isNone do
      throw <| IO.userError "accepted malformed signature width"
  let libPk : PublicKey := ⟨vec pk.seed, vec pk.root⟩
  let actual := VA.verifyWith H pk m modelSig
  let (accepted, trace) := libTrace H libPk (vec m) libSig
  let permutations := (trace.map fun q => q.length / 136 + 1).sum
  unless actual.trace == trace && actual.value.2 == accepted &&
      actual.cost == (trace.length, permutations) do
    let mismatch := (actual.trace.zip trace).findIdx? fun (x,y) => x != y
    throw <| IO.userError s!"{name}: ordered query mismatch at {mismatch},       lengths {actual.trace.length}/{trace.length}, accept {actual.value.2}/{accepted}"
  if let some want := expected then
    unless actual.value == want do
      throw <| IO.userError s!"{name}: wrong stage or acceptance"
  IO.println s!"{name}: {label actual.value.1}, accepted={accepted}, calls={trace.length}, permutations={permutations}"

def synthetic (name : String) (H : VA.Oracle) (expected : VA.Exit × Bool) (variant : Nat) :
    IO Unit := do
  let bs : List VA.Byte := (List.range 7740).map fun i =>
    Fin.ofNat 256 (i*17 + i/7 + 31*variant)
  let m : VA.Bytes 32 := fun i => Fin.ofNat 256 (37*i.val + variant)
  let pk : VA.PublicKey := ⟨fun i => Fin.ofNat 256 (19*i.val + variant), fun _ => 123⟩
  check name H (some expected) pk m bs

def acceptingOracle : VA.Oracle := fun bs =>
  if bs.length = 80 && (bs[19]!).val = 2 && (bs[35]!).val = 2 && (bs[43]!).val = 10 then
    Vector.replicate 32 123
  else oracle 3 21 bs

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else none

def parseHex : List Char → Option (List VA.Byte)
  | [] => some []
  | a :: b :: rest => do
    let x ← hexDigit a
    let y ← hexDigit b
    return Fin.ofNat 256 (16*x + y) :: (← parseHex rest)
  | _ => none

def fixtureField (lines : List String) (name : String) : IO (List VA.Byte) := do
  let some ln := lines.find? (fun ln => ln.startsWith ("  " ++ name ++ ": '0x")) |
    throw <| IO.userError s!"missing fixture field {name}"
  let [_, raw, _] := ln.splitOn "'" | throw <| IO.userError s!"invalid fixture field {name}"
  let some bs := parseHex (raw.toList.drop 2) | throw <| IO.userError s!"invalid {name} hex"
  return bs

def fixture (root name : String) (expected : VA.Exit × Bool) : IO Unit := do
  let raw ← IO.FS.readFile (root ++ "/tests/cryptography/sphincs/verify/" ++ name ++ "/data.yaml")
  let lines := raw.splitOn "\n"
  let pk ← fixtureField lines "public_key"
  let msg ← fixtureField lines "message"
  let bs ← fixtureField lines "signature"
  let mkBytes {n : Nat} (bs : List VA.Byte) (offset : Nat) (i : Fin n) : VA.Byte :=
    bs[offset + i.val]!
  unless pk.length == 32 && msg.length == 32 do throw <| IO.userError "invalid fixture width"
  check name keccakOracle (some expected) ⟨mkBytes pk 0, mkBytes pk 16⟩ (mkBytes msg 0) bs

end VAReplay

open VAReplay

def main (args : List String) : IO Unit := do
  let [root] := args | throw <| IO.userError "expected the pinned EthLib checkout path"
  synthetic "forced bottom" (oracle 0 0) (.bottomCodeword,false) 0
  synthetic "forced middle" (oracle 1 7) (.middleCodeword,false) 7
  synthetic "forced top" (oracle 2 11) (.topCodeword,false) 11
  synthetic "completed root mismatch" (oracle 3 13) (.complete,false) 13
  synthetic "completed root match" acceptingOracle (.complete,true) 21
  fixture root "verify_valid_zero_seed" (.complete,true)
  fixture root "verify_wrong_root" (.bottomCodeword,false)
