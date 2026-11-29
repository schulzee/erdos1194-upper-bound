#!/usr/bin/env python3
"""Largest N allowed by inequality (3.1) of the note for k marks, 2 <= k <= 3000,
and the check N <= 2 k^(5/3).  Uses exact integer arithmetic (function `necessary` of claim2.py)."""
from claim2 import necessary
worst = 0.0
N = 1
for k in range(2, 3001):
    while necessary(k, N + 1):
        N += 1
    worst = max(worst, N / k ** (5 / 3))
    assert N <= 2 * k ** (5 / 3)
    if k in (2, 3, 4, 5, 8, 10, 27, 50, 100, 300, 1000, 3000):
        print(f"k={k}: N_max={N}  N_max/k^(5/3)={N / k ** (5 / 3):.4f}")
print("max ratio for 2<=k<=3000: %.4f   (limit 2*(3/4)^(2/3) = %.4f)" % (worst, 2 * 0.75 ** (2 / 3)))
