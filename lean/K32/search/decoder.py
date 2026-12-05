#!/usr/bin/env python3
"""K32 pipeline: from k encoder masks (< 2^d) compute the 2d-1 decoder columns (< 2^k), replay the
exact Boolean `check` of K32Exact.lean (same clmul/decode definitions), and print a Lean witness.
Usage: decoder.py k d mask_hex... """
import sys

def clmul(a, b, n):              # K32Exact.clmul a b n
    r = 0
    for i in range(n):
        if (a >> i) & 1:
            r ^= b << i
    return r

def decode(col, w, n):           # K32Exact.decode col w n
    r = 0
    for t in range(n):
        if (w >> t) & 1:
            r ^= col(t)
    return r

def check(k, d, masks, cols):    # K32Exact.check k d masks cols
    g = lambda L, i: L[i] if i < len(L) else 0
    if not all(g(masks, i) < 2 ** d for i in range(k)): return False
    if not all(g(cols, t) < 2 ** k for t in range(2 * d - 1)): return False
    return all(decode(lambda t: g(cols, t), clmul(g(masks, i), g(masks, j), d), 2 * d - 1)
               == ((1 << i) if i == j else 0) for i in range(k) for j in range(k))

def decoder(k, d, masks):
    """Solve for functionals f_l (2d-1 bits) with <f_l, m_i m_j> = 0 (i != j), <f_l, m_i^2> = [i = l].
    Returns cols with bit l of cols[t] = bit t of f_l, or None if no decoder exists."""
    N = 2 * d - 1
    rows = []                    # (vector over N unknowns, rhs k-bit word)
    for i in range(k):
        for j in range(i, k):
            rows.append((clmul(masks[i], masks[j], d), (1 << i) if i == j else 0))
    piv = {}                     # pivot bit -> (vec, rhs), reduced echelon
    for v, r in rows:
        for p, (pv, pr) in piv.items():
            if (v >> p) & 1:
                v ^= pv; r ^= pr
        if v == 0:
            if r: return None
            continue
        p = v.bit_length() - 1
        for q in list(piv):
            qv, qr = piv[q]
            if (qv >> p) & 1:
                piv[q] = (qv ^ v, qr ^ r)
        piv[p] = (v, r)
    # free unknowns = 0: unknown p = rhs of pivot row p
    cols = [0] * N
    for p, (v, r) in piv.items():
        cols[p] = r
    return cols

if __name__ == "__main__":
    k, d = int(sys.argv[1]), int(sys.argv[2])
    masks = [int(x, 16) for x in sys.argv[3:3 + k]]
    cols = decoder(k, d, masks)
    if cols is None:
        print("NO DECODER"); sys.exit(1)
    ok = check(k, d, masks, cols)
    print("check", ok)
    print("masks", masks)
    print("cols", cols)
    sys.exit(0 if ok else 1)
