#!/usr/bin/env python3
"""Stdlib port of structured.c (this machine has no C compiler). Same moves and exact score.
Usage: structured.py extend|shorten d0 seed seconds maskhex...
Score: rank-insert every cross product m_i*m_j (i<j) first, then count squares m_i^2 independent
modulo that span; decoder exists iff count == k (exact). Diagonals are only i == j."""
import sys, time, random, math

def clmul(a, b):
    r = 0
    while a:
        lo = a & -a; r ^= b * lo; a ^= lo
    return r

def score(m):
    basis = {}
    def ins(v):
        while v:
            h = v.bit_length() - 1
            if h not in basis: basis[h] = v; return 1
            v ^= basis[h]
        return 0
    k = len(m); rc = sum(ins(clmul(m[i], m[j])) for i in range(k) for j in range(i + 1, k))
    sc = sum(ins(clmul(x, x)) for x in m)
    return sc * 256 - rc, sc

def run(mode, d0, seed, secs, m0):
    ext = mode == "extend"; k0 = len(m0)
    K = k0 + 1 if ext else k0; D = d0 + 1 if ext else d0 - 1; mask = (1 << D) - 1
    R = random.Random(seed); t0 = time.time(); best = None; bestv = -10**9; it = starts = 0
    print(f"mode={mode} k0={k0} d0={d0} -> k={K} d={D} seed={seed} seconds={secs}")
    while time.time() - t0 < secs:
        starts += 1; var = R.randrange(3); m = []
        for x in m0:
            if ext: m.append(x << 1 if var == 1 else x)
            elif var == 0: m.append(x & mask)
            elif var == 1: m.append(x & mask if x & 1 else x >> 1)
            else:
                t = R.getrandbits(D)
                for b in range(x.bit_length() - 1, D - 1, -1):
                    if (x >> b) & 1: x ^= (1 << b) ^ (t << (b - D))
                m.append(x & mask)
        if ext: m.append(R.getrandbits(D) or 1)
        cur, _ = score(m); stall = 0; T = 1.0
        while stall < 3000 and time.time() - t0 < secs:
            i = (k0 if R.randrange(4) else R.randrange(K)) if ext else R.randrange(K)
            old = m[i]; m[i] ^= 1 << R.randrange(D)
            if R.randrange(3) == 0: m[i] ^= 1 << R.randrange(D)
            if not m[i]: m[i] = old; continue
            s, _ = score(m); it += 1
            if s >= cur or math.exp((s - cur) / T) > R.random(): stall = 0 if s > cur else stall + 1; cur = s
            else: m[i] = old; stall += 1
            T = max(0.05, T * 0.9999)
            if cur > bestv: bestv, best = cur, list(m)
            if (cur + 255) // 256 >= K: break
        if (bestv + 255) // 256 >= K: break
    sc = (bestv + 255) // 256
    print(f"end iterations={it} starts={starts} best_independent_squares={sc} of {K}")
    print(("WITNESS" if sc >= K else "BEST") + " " + " ".join(f"{x:x}" for x in best))
    return sc >= K

if __name__ == "__main__":
    a = sys.argv
    ok = run(a[1], int(a[2]), int(a[3]), float(a[4]), [int(x, 16) for x in a[5:]])
    sys.exit(0 if ok else 1)
