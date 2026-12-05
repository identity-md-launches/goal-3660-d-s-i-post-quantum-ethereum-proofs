import Lake
open Lake DSL

/-!
Offline replay workspace for target base-af (copied by `replay.sh` into a scratch directory).

`vendor/` holds ethereum/EthLib@212d502f4cdecf59985e427a7c31e5a623be5416, restricted to the
160-module import closure of `EthLib.Execution.Evm`; that closure imports only core Lean and Std,
so neither Mathlib nor VCVio is needed to build it. `spec/` holds `PqAccountEipsSpec.lean`
extracted by `git archive` from trunk de429538, byte-identical (sha256 checked).
-/

package «AFReplay»

lean_lib «EthLib» where
  srcDir := "vendor"
  roots := #[`EthLib.Execution.Evm]
  -- Every vendored module belongs to this library, so Lake builds the whole import closure.
  globs := #[.submodules `EthLib]
  -- As in EthLib's own lakefile at 212d502f.
  requiresModuleSystem := true
  precompileModules := false

lean_lib «PqAccountEipsSpec» where
  srcDir := "spec"
  roots := #[`PqAccountEipsSpec]

lean_lib «AFReplayChecks» where
  srcDir := "checks"
  roots := #[`AFReplayChecks]
