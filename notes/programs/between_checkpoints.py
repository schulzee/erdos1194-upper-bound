#!/usr/bin/env python3
"""Compact checkpoint construction (Theorems 2.3 and 2.4 of the note), stages 1 to 3.
Checks, with exact integers:
  (a) for j = 2, 3: the number of n in (N_{j-1}, 2 N_{j-1}] that are not differences of B_{j-1}
      is |I_{j-1}| >= 1, and each such n has a_n >= 9 n^4;
  (b) a_n <= 70304 n^4 for all n <= N_3.
"""
import itertools
from stages import block, isprime

def stage(B):
    X = B[-1]
    q = 2 * X + 1
    while not isprime(q):
        q += 1
    M = (q - 1) // 2
    D0 = {b - a for a, b in itertools.combinations(B, 2)}
    Q = 6 * q + X - 2
    C = block(q, M, D0, Q)
    return B + [2 * q + X + c for c in C], M, M - len(D0)

def tops(A, M):
    a = {}
    for i, x in enumerate(A):
        j = i + 1
        while j < len(A) and A[j] - x <= M:
            assert A[j] - x not in a
            a[A[j] - x] = A[j]
            j += 1
    return a

B = [1]
hist = []
for j in (1, 2, 3):
    Bn, N, nI = stage(B)
    hist.append((B, Bn, N, nI))
    B = Bn
for j in (2, 3):
    Bprev, Bj, Nj, _ = hist[j - 1]
    _, _, Nprev, nIprev = hist[j - 2]
    Dprev = {b - a for a, b in itertools.combinations(Bprev, 2)}
    a = tops(Bj, Nj)
    missing = [n for n in range(Nprev + 1, 2 * Nprev + 1) if n not in Dprev]
    worst = min(a[n] / n ** 4 for n in missing)
    assert len(missing) == nIprev >= 1 and all(a[n] >= 9 * n ** 4 for n in missing)
    print(f"stage {j}: N_(j-1)={Nprev}, labels of (N, 2N] not in D(B_(j-1)): {len(missing)} = |I_(j-1)|; "
          f"min a_n/n^4 over them = {worst:.1f} (>= 9: True)")
_, B3, N3, _ = hist[2]
a = tops(B3, N3)
assert len(a) == N3
m = max(range(1, N3 + 1), key=lambda n: a[n] / n ** 4)
assert all(a[n] <= 70304 * n ** 4 for n in range(1, N3 + 1))
print(f"all n <= {N3}: max a_n/n^4 = {a[m] / m ** 4:.1f} at n = {m} (<= 70304: True)")
