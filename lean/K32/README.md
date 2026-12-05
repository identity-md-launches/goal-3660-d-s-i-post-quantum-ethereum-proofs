# K32: `PolyRMFE 32 51` (keccak-proving W2-K1), round 1

Status: **not built** (and only *partial* in content). See `STATUS.json`.

- `K32Exact.lean`: one v2 artifact source. It has the spec bundle's imports, then one namespace
  `K32Exact`, the selected theorem `K32Exact.result`, and `#print axioms`. `PolyRMFE` is copied
  verbatim from `Keccak.PolyRMFE`
  ([spec @ 94ab9246](https://github.com/MuncleUscles/keccak-proving/blob/94ab9246414ee1bac496652e349e676a35dfd01d/research/artifacts/keccak-arithmetization-goals.json)).
  `result : ∀ masks cols, check 32 51 masks cols = true → PolyRMFE 32 51` is the bilinear lift. A
  witness would close the target with `lift 32 51 masks cols (by decide +kernel)`.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean 4.36.0, Mathlib fc4f59e5. Build in a
  copy or with `.lake` kept out of git. This directory deliberately has no `.gitignore`.
- `search/search.c`: local search for encoders (score = squares independent modulo cross products).
  Run with `gcc -O2 -o k32search search.c -lm && ./k32search 32 51 <seed> <seconds>`.
- `search/decoder.py k d mask_hex...`: computes the 2d-1 decoder columns and replays `check`
  exactly as Lean defines it.
- `search/CoreCheck.lean`: the same `clmul`/`decode`/`check` in core Lean (no Mathlib).
  `decide +kernel` proves the 6/8 and 7/9 witnesses and a full 1,024-pair replay at (32, 51).
- `search/*.log`: search runs (seeds 1 and 2 at (32, 51), and small widths).
- `BUILD.log`: every build command and its output.
