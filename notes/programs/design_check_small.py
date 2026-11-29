#!/usr/bin/env python3
"""Finite instance of Theorem 6.1 of the note (the mixed-radix construction), with the digits exactly as
displayed there: x_j(p) in [q_j+1, 2q_j-1], g_j^(x_j(p)) = p mod q_j, g_j the least primitive root.
Parameters: q = (3, 5, 1000003, 31); levels (k, r(k)) = (3, 1), (4, 2); P_k = successive primes from 2 that are
not one of the q_j.  The program builds the set and counts all positive differences."""
import itertools

def isprime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True

q = [None, 3, 5, 1000003, 31]            # q[1..4]
levels = [(3, 1), (4, 2)]
assert all(isprime(x) for x in q[1:])

def dlog_table(p):
    """least primitive root g of p and the table x -> exponent e in [0, p-2] with g^e = x."""
    fac = [f for f in range(2, 2000) if (p - 1) % f == 0 and isprime(f)]
    rest = p - 1
    for f in fac:
        while rest % f == 0:
            rest //= f
    if rest > 1:
        fac.append(rest)
    g = 2
    while any(pow(g, (p - 1) // f, p) == 1 for f in fac):
        g += 1
    tab, v = {}, 1
    for e in range(p - 1):
        tab[v] = e
        v = v * g % p
    assert len(tab) == p - 1
    return g, tab

tabs = {j: dlog_table(q[j]) for j in range(1, 5)}
def x(j, p):                              # the digit: exponent in [q_j+1, 2q_j-1]
    e = tabs[j][1][p % q[j]]
    return q[j] + 1 + (e - q[j] - 1) % (q[j] - 1)

Bs = [None, 1]
for j in range(1, 5):
    Bs.append(Bs[j] * 16 * q[j])          # B_{j+1} = 16 q_j B_j
def Qprod(a, b):
    r = 1
    for j in range(a + 1, b + 1):
        r *= q[j]
    return r

A = [1, 2]
primes = (p for p in itertools.count(2) if isprime(p) and p not in q[1:])
Dprev, Y = 1, {}
for k, r in levels:
    Dk = Bs[r + 1] // 8
    have = {b - a for a, b in itertools.combinations(A, 2)}
    I = [d for d in range(Dprev + 1, Dk + 1) if d not in have]
    new = []
    for d in I:
        p = next(primes)
        Y[k] = p
        tau = sum(x(j, p) * Bs[j] for j in range(r + 1, k + 1))
        new += [tau, tau + d]
    A = sorted(A + new)
    D = [b - a for a, b in itertools.combinations(A, 2)]
    c1 = Y[k] ** 2 < Qprod(r, k)
    print(f"level {k} (r={r}): checkpoint D_k={Dk}, new labels {len(I)}, largest prime {Y[k]}, (C1) {c1}; "
          f"marks {len(A)}, positive differences {len(D)}, distinct {len(set(D))}, "
          f"[1,{Dk}] covered {all(d in set(D) for d in range(1, Dk + 1))}, max < B_(k+1)/4 {max(new) < Bs[k + 1] / 4}")
    assert c1 and len(set(D)) == len(D)
    Dprev = Dk
print("(C2) at level 4, k'=3: first arm", Y[4] <= Qprod(3, 4), "; second arm", Y[4] * Y[3] <= Qprod(2, 3))
