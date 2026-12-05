# Vendored upstream files

`ethlib-212d502f/` holds the 18-module import closure of `EthLib.Cryptography.Sphincs.Serialization`,
two verify fixtures and the CC0 licence, copied unchanged from
https://github.com/ethereum/EthLib/tree/212d502f4cdecf59985e427a7c31e5a623be5416 .

- Archive: https://codeload.github.com/ethereum/EthLib/tar.gz/212d502f4cdecf59985e427a7c31e5a623be5416
- Archive sha256: `03d8ad4d204267705a5c7b1b9f50012a1a201fd87073721ab6c00f232a080311`
- Per-file sha256: `ethlib-212d502f/SHA256SUMS` (checked by `replay.sh`).
- The closure imports nothing outside EthLib (no Mathlib, no VCVio), so it compiles with the bare Lean 4.36.0 toolchain.

The Rust check uses leanVM
https://github.com/leanEthereum/leanVM/tree/d3228718029c792de015f75f469624ba2ac8f080 , archive
https://codeload.github.com/leanEthereum/leanVM/tar.gz/d3228718029c792de015f75f469624ba2ac8f080 ,
sha256 `e861a92e07afb309aeb155119add09226cdcdb62d3f3a84b16df213894cbd57e`. It is not vendored.
