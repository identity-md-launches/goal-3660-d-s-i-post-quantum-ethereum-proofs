# K32 search, round 2 (wave-2 item k32-search)

Status: **partial** (`PolyRMFE 32 51` stays UNKNOWN). Records: `STATUS.json`, `RESULTS.json`, `BUILD.log`, `fixtures.log`, `SHA256SUMS`.

- `evidence/`: the two pinned prior artifacts, stored byte-for-byte (SHA-256 equals the URL suffix).
- `structured.c` / `structured.py`: structured extend (k0/d0 → k0+1/d0+1) and shorten (k/d0 → k/d0-1) search.
  The score is exact: a decoder exists iff all k squares are independent modulo the span of the cross products.
  Usage: `python3 structured.py extend|shorten d0 seed seconds maskhex...`. Python stdlib only.
- `exhaust44.py k d`: exhaustive small-case decoder count (negative fixture at 4/4).
- `decoder.py`: exact decoder solving plus a replay of `check` (round 1).
Gap: K#34's 32/52 encoder exists only as abstract Lean CRT, with no concrete masks. A 32/51 shortening run needs those masks.
