
/-! replay appendix: theorem types, axioms, and the fixture of the Rust unit test
`proof_round_trips_through_its_one_encoding` (wire.rs @ d3228718) over a toy 32-byte hasher. -/
open VW

#check @VW.strict_refines
#check @VW.canonical
#check @VW.prefix_free
#check @VW.writer_refines
#check @VW.readProof_spec
#check @VW.read_append
#check @VW.result

def toyH : Hasher where
  leaf := fun ws => leNat 32 (ws.foldl (fun a w => (a * 1000003 + w + 1) % 2 ^ 200) 7)
  pair := fun a b => leNat 32 ((ofLE a * 31 + ofLE b * 17 + 5) % 2 ^ 200)

def fxRows : List (List Nat) := [[0, 0, 1], [0, 2, 3], [0, 0, 4], [0, 5, 0]]
def fxLeaf (q : Nat) : Bytes := toyH.leaf (fxRows.getD q [])
def fxPar (i : Nat) : Bytes := match i with
  | 0 => toyH.pair (fxLeaf 0) (fxLeaf 1)
  | _ => toyH.pair (fxLeaf 2) (fxLeaf 3)
def fxPath (q : Nat) : Path := ⟨q, fxRows.getD q [], [fxLeaf (q ^^^ 1), fxPar ((q / 2) ^^^ 1)]⟩
def fxProof : Proof := ⟨[⟨1, 2⟩], [[fxPath 3, fxPath 1, fxPath 3]]⟩

-- expected: 148 true true true true
#eval (toBytes fxProof).length
#eval (toBytes fxProof).length == (4 + 16) + 4 + (4 + 3 * 4) + 3 * 4 + 2 * 2 * 8 + 2 * 32
#eval fromBytes toyH (toBytes fxProof) == some fxProof
#eval fromBytes toyH (toBytes fxProof ++ [0]) == none
#eval fromBytes toyH ((toBytes fxProof).dropLast) == none

#print axioms VW.strict_refines
#print axioms VW.canonical
#print axioms VW.prefix_free
#print axioms VW.writer_refines
#print axioms VW.readProof_spec
#print axioms VW.read_append
#print axioms VW.result
