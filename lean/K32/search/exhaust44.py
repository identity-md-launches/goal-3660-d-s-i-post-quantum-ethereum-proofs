#!/usr/bin/env python3
"""Negative regression fixture: exhaustive over ALL k-tuples of masks of degree < d (every GF(2)-linear
encoder is determined by its k basis images), exact decoder solvability via decoder.decoder.
Usage: exhaust44.py k d  -> prints count of tuples admitting a decoder. Stdlib only."""
import sys, itertools, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decoder import decoder
k, d = int(sys.argv[1]), int(sys.argv[2])
n = 0
for ms in itertools.combinations_with_replacement(range(1, 2 ** d), k):  # order irrelevant; repeated/zero masks never decode
    if len(set(ms)) == k and decoder(k, d, list(ms)) is not None: n += 1
print(f"k={k} d={d} decodable_unordered_tuples={n}")
sys.exit(0)
