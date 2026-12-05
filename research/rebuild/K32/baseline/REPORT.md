# K32 baseline: independent wave-4 rebuild of the accepted K32 source

Target `base-k32`, batch `wave-4`, goal `a57a830b-17ff-4fbd-9ff4-1fac8232bed0`
([board](https://api.imd.fun/goals/a57a830b-17ff-4fbd-9ff4-1fac8232bed0/board?batch=wave-4)). Source brief:
Part 4 Brief 7 and §2.7 of the
[D.S.I report](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md#L301-L306)
([§2.7 pins](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md#L203-L212)).
Prior accepted work: [artifact 99931975…](https://api.imd.fun/artifacts/99931975ae577f4ba17f2f9619e076bce441e3751160806cb6eccd9a91c21b53)
and `lean/K32/STATUS.json` at trunk `de429538e1683e38b16eb1fead32632aac32bc0d`.

**Reproduce:** run `bash research/rebuild/K32/baseline/replay.sh` from the repository root. The run on this machine
exited **0** after about 13 s. Its full output, with machine paths replaced by placeholders, is in
[`replay-output.log`](replay-output.log).

## Status

| item | value |
|---|---|
| K32 target status | **partial**. The accepted source is rebuilt, but K32 is **not** solved. |
| this replay | **built**: 4 Lean files, all exit 0, axioms within {propext, Classical.choice, Quot.sound} |
| selected theorem | `K32Exact.result` in `lean/K32/K32Exact.lean` at trunk `de429538e1683e38b16eb1fead32632aac32bc0d` (blob `cf83c64e`) |
| Keccak track pins | policy v6, runner `a2a28236abd2f4f91cd637333a4c75b36e625b31`, Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` ([§2.7](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md#L203-L212)) |
| submission file | none. Nothing was proved, so `research/submissions/K32.json` is not written (that path also belongs to `work-k32`). |

## Exact board statement

W2-K1 / README Frontier 1, "Settle Exact Optimal Width d*(32)"
([keccak-proving README @7aebae83](https://github.com/MuncleUscles/keccak-proving/blob/7aebae839d2ef361eff44077025693da464529cc/README.md)):

- *Upper-bound rung:* "Construct a verified `PolyRMFE 32 d` for **`d ≤ 51`** (or beat `2k − 12` at `k = 64`, i.e., `PolyRMFE 64 d` for `d ≤ 115`); **or**"
- *Lower-bound rung:* "Prove unconditionally **`¬ PolyRMFE 32 50`** or **`¬ PolyRMFE 32 51`** …"

Definition from the spec bundle
([keccak-arithmetization-goals.json @94ab9246](https://github.com/MuncleUscles/keccak-proving/blob/94ab9246414ee1bac496652e349e676a35dfd01d/research/artifacts/keccak-arithmetization-goals.json),
sha256 `8a00c8df…6e214f53`, copied to [`pins/`](pins/keccak-arithmetization-goals.json) and re-hashed by `replay.sh`):

```lean
def PolyRMFE (k d : ℕ) : Prop :=
  ∃ (emb : (Fin k → ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2))
    (proj : Polynomial (ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)),
    (∀ u, (emb u).degree < (d : WithBot ℕ)) ∧ ∀ u v, proj (emb u * emb v) = u * v
```

Brief 7 asks for `K32Exact.result : Keccak.PolyRMFE 32 51` or its negation
([report L305](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md#L305)).

## Theorem and premises: the antecedent

The replay printed these types (`#check`, step 5):

```
result : ∀ (masks cols : List ℕ), check 32 51 masks cols = true → PolyRMFE 32 51
lift   : ∀ (k d : ℕ) (masks cols : List ℕ), check k d masks cols = true → PolyRMFE k d
```

- `K32Exact.result` is an **implication**. Its premise is `check 32 51 masks cols = true`: 32 masks below 2^51, 101
  columns below 2^32, and all 1,024 ordered basis pairs decode to `1 <<< i` when i = j and to 0 otherwise. It is
  **not** `PolyRMFE 32 51`, and it is not the statement Brief 7 asks to export. `Replay.lean` checks
  `@result = fun masks cols h => lift 32 51 masks cols h` by `rfl`.
- No known list satisfies the premise. The kernel decides that `check 32 51 [] [] = false` (`antecedent_empty`), and
  that the random (32, 51) data from `search/CoreCheck.lean` also gives `false` (`antecedent_random`).
- So the premise is discharged nowhere, and `result` proves no new fact about `PolyRMFE 32 51`. It is the
  infrastructure that a future witness would close with `lift 32 51 masks cols (by decide +kernel)`.

## What each declaration is

| kind | declarations | role |
|---|---|---|
| type / spec definition | `K32Exact.PolyRMFE` | Verbatim copy of `Keccak.PolyRMFE`. `policy.py spec` checks the body and the 7 imports against the pinned bundle. |
| computable checker (definition) | `clmul`, `decode`, `check`, `bitZ`, `P`, `emb`, `proj` | Checker over `Nat` bits, plus the linear maps built from its data |
| model theorems | `bitZ_xor`, `bitZ_shift`, `bitZ_one_shift`, `bitZ_high`, `bitZ_clmul`, `bitZ_decode`, `coeff_fsum`, `coeff_smul'`, `coeff_P`, `coeff_PP`, `emb_apply`, `proj_apply` | Connect the bit checker to Mathlib polynomials over `ZMod 2` |
| conditional exact proof | `lift`, `result` | `check … = true → PolyRMFE k d`. Exact Lean proof of the implication only. |
| exact small instances | `Fixtures.polyRMFE_{1_1,2_3,3_4,3_5}`, `K32Replay.polyRMFE_6_8`, `K32Replay.polyRMFE_7_9` | Unconditional `PolyRMFE k d` for small (k, d). The lift is discharged by `decide +kernel`. |
| kernel-checked controls | `Fixtures.bad_*`, `Fixtures.shape_*`, `K32Replay.bad*`, `T.bad68` | Corrupted or shape-invalid data, each shown to give `check = false` |
| external policy checks (not Lean) | `tools/policy.py` (`scan`, `spec`, `coredefs`, `axioms`), the sha256 checks, the dependency-revision check | Run by `replay.sh`. They are scripted text and hash checks, not kernel proofs. |

## File, trunk SHA, inputs, dependency hashes

- The proof inputs come from `git archive de429538e1683e38b16eb1fead32632aac32bc0d lean/K32`, tree `24fe688d…`, and
  are used without changes. If that commit is missing from a clone, the script uses the byte-identical scoped copies in
  [`inputs/`](inputs/). Either way the files must match [`inputs.SHA256SUMS`](inputs.SHA256SUMS):
  - `K32Exact.lean` `8aab421a…`
  - `checks/Fixtures.lean` `34ebd73b…`
  - `search/CoreCheck.lean` `f20d3954…`
  - `search/RESULTS.json`
  - `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`
- The archive's own `search/SHA256SUMS` is also checked and passes.
- Mathlib: the prebuilt package's `lake-manifest.json`, `lakefile.lean`, `lean-toolchain` and the 7 imported module
  sources were compared byte for byte with
  [mathlib4 @fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
  (raw.githubusercontent.com), and all 10 matched. Their hashes are in
  [`pins/mathlib-fc4f59e5.SHA256SUMS`](pins/mathlib-fc4f59e5.SHA256SUMS), and `replay.sh` enforces them.
- The revisions of plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries and Cli in K32's
  `lake-manifest.json` equal those in Mathlib's manifest, and every package is present. The olean sha256s are printed
  for information only, because they depend on the build.
- Toolchain: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`,
  `Lake version 5.0.0-src+611c117`.
- Offline workspace: `replay.sh` builds a Lake workspace under `$TMPDIR`. It uses `path` dependencies onto a symlink
  tree (`cp -as`) of the prebuilt packages, so there is no network access, no `lake update`, and nothing is written in
  the checkout.

## Commands, build output, exit codes

Run from the workspace with the pinned `lean-toolchain`. Warnings are elided here; they are all `if_pos`/`if_neg`
deprecations and unused-simp-argument linter notes, and every one is printed in full in `replay-output.log`.

| # | command | exit | output (non-warning) |
|---|---|---|---|
| 1 | `lake env lean --trust=0 -o <work>/olean/K32Exact.olean K32Exact.lean` | 0 | `'K32Exact.result' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| 2 | `LEAN_PATH=<olean> lake env lean --trust=0 checks/Fixtures.lean` | 0 | `'polyRMFE_3_5' depends on axioms: [propext, Classical.choice, Quot.sound]`, `'K32Exact.result' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| 3 | `LEAN_PATH=<olean> lake env lean --trust=0 checks/Replay.lean` (this baseline's [`checks/Replay.lean`](checks/Replay.lean)) | 0 | the types above and 21 `#print axioms` lines (below) |
| 4 | `lake env lean --trust=0 search/CoreCheck.lean` (core Lean only) | 0 | `'T.w68' depends on axioms: [propext]`, `'T.full3251' depends on axioms: [propext]` (8 s) |

### `#print axioms`

```
'K32Exact.PolyRMFE' depends on axioms: [propext, Classical.choice, Quot.sound]
'K32Exact.check' depends on axioms: [propext]
'K32Exact.bitZ_clmul' / 'bitZ_decode' / 'coeff_P' / 'coeff_PP' / 'emb' / 'proj' / 'lift' / 'result'
    depends on axioms: [propext, Classical.choice, Quot.sound]
'K32Replay.polyRMFE_6_8', 'K32Replay.polyRMFE_7_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'K32Replay.ok68', 'ok79', 'bad68_col0', 'bad68_mask0', 'bad68_short', 'bad79_width', 'bad79_col16',
'antecedent_empty', 'antecedent_random' depends on axioms: [propext]
'T.w68', 'T.full3251' depends on axioms: [propext]
```

The axiom gate (`policy.py axioms`) passed all 26 lines. The policy scan, which strips comments first, found no
`sorry`, `admit`, `native_decide`, `bv_decide`, `axiom` declaration or `extern`/`implemented_by` in the four Lean
files. All kernel computations use `decide +kernel`.

### Does the check catch failures?

These runs were done on a copy of this directory in `$TMPDIR`; they are not committed.

- **Injected fault.** One copy changed `antecedent_empty` to claim `= true` and added `theorem cheat : False := by sorry`.
  `replay.sh` exited **1**, with four failures:
  - the policy scan reported `sorry@56`;
  - the build failed with `checks/Replay.lean:69:58: error: (kernel) application type mismatch`;
  - the axiom gate rejected `sorryAx`;
  - its summary listed 4 FAIL lines.
- **Missing commit.** In a copy where the pinned commit was absent, the script fell back to the `inputs/` copies and
  still exited 0.
- **No toolchain.** With no toolchain or packages, the script reported
  `STATUS: NOT BUILT -- no lean/lake toolchain found` and exited 0. A missing toolchain is reported as *not built*, not
  as a pass of the proof. A compile, hash, policy or axiom failure always exits 1 and prints the diagnostics.

## Replay of small masks and corrupted controls

These are kernel-checked against the real `K32Exact.check`. `policy.py coredefs` checks that `CoreCheck.lean`'s
`T.check` is textually the same as `K32Exact.check`.

- **Valid inputs lifted to `PolyRMFE`.**
  - (1,1), (2,3), (3,4), (3,5), from Fixtures.
  - (6,8): encoder from [keccak-proving #103](https://github.com/MuncleUscles/keccak-proving/pull/103) with the
    decoder from `search/decoder.py`.
  - (7,9): the witness found by `search/search.c`.
- **Corrupted inputs that give `false`.**
  - Fixtures: a flipped column, a dropped column, a duplicate mask, a mask ≥ 2^d, a column ≥ 2^k, too few columns,
    too few masks, and d too small.
  - Replay: (6,8) with column 0 zeroed, (6,8) with mask 0 changed 129→128, (6,8) with the last column dropped, the
    (7,9) data at width 8, and (7,9) with bit 0 of column 16 flipped.

## Search coverage versus UNKNOWN

This comes from the accepted `search/RESULTS.json` and `search/STATUS.json`, re-read by `replay.sh` step 7.

- **Kernel-checked:** the lift, the small witnesses and the controls above.
- **Python-only exhaustive:** `exhaust44.py 4 4` finds 0 decodable tuples, which is an exhaustive negative for
  (k, d) = (4, 4) only. It is not a Lean proof.
- **Heuristic, with no coverage claim:**
  - `search.c`: annealing at (32, 51), two seeds of 540 s, best score 0 of 32.
  - `structured.{c,py}`: shorten and extend searches.
  - [evidence 3f374245](https://api.imd.fun/artifacts/3f37424578ebdeb11c01ecd48f0e84639e03276b8aead0e09ad1d9d657302d41),
    an XOR-CNF search, which states "UNKNOWN is not UNSAT".
  - [evidence 701027be](https://api.imd.fun/artifacts/701027be7316207415212b34ac4e2d9be12ab31cab8436c1ff38d39937bc1bea),
    a CRT profile search.
- **Decision at (32, 51): UNKNOWN.** `found: false`, and `check1024.pairs = 0`. Nothing at (32, 51) is excluded.

## Comparison: what it beats

It beats nothing. The credited bracket stays **d\*(32) ∈ [51, 52]**:

- upper bound 52 from [#34](https://github.com/MuncleUscles/keccak-proving/pull/34) (2k−12);
- lower bound 51 from [#49](https://github.com/MuncleUscles/keccak-proving/pull/49) (5k ≤ 3d+8 excludes 50).

Newer results do not move the k = 32 bound:

- [#102](https://github.com/MuncleUscles/keccak-proving/pull/102) (7k ≤ 4d+23) gives d ≥ 50.25 at k = 32.
- [#122](https://github.com/MuncleUscles/keccak-proving/pull/122) is a research note merged at 2026-12-05T22:53Z. It
  gives 7k ≤ 4d+22, so d ≥ 50.5 at k = 32.

I re-read the keccak-proving PR list (#84–#123) read-only through the GitHub API at about 23:00Z on 2026-12-05. No open
or merged pull request claims `PolyRMFE 32 51` or `¬PolyRMFE 32 51`. `main` was
[`298ebc6c`](https://github.com/MuncleUscles/keccak-proving/commit/298ebc6c49726809c5d00f159efec9524a8c2477).

## Dead ends

- **Unstructured search at (32, 51):** best score 0 of 32. It does not even reach the known (10, 14)
  ([#90](https://github.com/MuncleUscles/keccak-proving/pull/90)), so it is no evidence of non-existence
  (`lean/K32/STATUS.json`).
- **Cubic descent:** the [#63](https://github.com/MuncleUscles/keccak-proving/pull/63) route is blocked because
  [#76](https://github.com/MuncleUscles/keccak-proving/pull/76) witnesses `Cubic 5 6`
  ([report L306](https://github.com/Identity-md/research/blob/247824b46f395d2f3950b2c80b6c0ed617df396b/jobs/3cdb32c2-e251-4f5f-84b8-e5553ea41200/files/artifacts/goal/writeup/report.md#L306)).
- **Running `lake env` on the read-only prebuilt packages:** Lake tried to `git init` inside the read-only fetch. It
  was replaced by `path` dependencies onto a writable symlink tree.
- **Round-1 build failure** (`ENOSPC` in the original packet): a disk-space problem, not a Lean failure. It does not
  happen here; the replay uses the prebuilt oleans.

## Files in this directory

- `replay.sh`: the check.
- `checks/Replay.lean`: the second-holder replay.
- `tools/policy.py`: scan, spec, defs and axiom gate.
- `inputs/` and `inputs.SHA256SUMS`: the pinned proof inputs.
- `pins/`: the spec bundle and the Mathlib hashes.
- `replay-output.log`: the output of this run.
