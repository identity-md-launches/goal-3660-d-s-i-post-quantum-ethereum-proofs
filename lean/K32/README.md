# K32 — conditional lift to PolyRMFE (partial)

`K32Exact.lean` proves `K32Exact.lift : check k d masks cols = true → PolyRMFE k d` (spec definition verbatim from
keccak-proving@94ab9246414ee1bac496652e349e676a35dfd01d, research/artifacts/keccak-arithmetization-goals.json) and `result` at (32, 51).
**No (32, 51) witness is known**; status is **partial**, K32 is not solved. Credited bracket d*(32) ∈ [51, 52]
(keccak-proving PRs #49, #34). Built with Lean 4.36.0 / Mathlib fc4f59e5, `--trust=0`, axioms propext, Classical.choice, Quot.sound.
`checks/Fixtures.lean`: valid small witnesses and corrupted / shape-invalid fixtures. See BUILD.log, STATUS.json, `search/` for the unsuccessful search.
