#!/usr/bin/env python3
"""Exact check of Proposition 3.4 of the note (the two-point relaxation), for k = 30, 100, 300 marks and
N = floor(0.08 k^(5/3)).

For L in {floor(k^2/10), 10 k^2} let a_L be the normalized autocorrelation of the discrete tent of half-width L
and r_L = a_L, raised to 1 on 1 <= |d| <= N, with r_L(0) = k.  The Fourier transform of r_L is
(Fourier transform of a_L) + (k-1) + (Fourier transform of e), e = 1 - a_L on 1 <= |d| <= N, so it is
>= (k-1) - ||e||_1.  The program computes ||e||_1 and the masses with exact rational numbers and checks
  ||e||_1 <= k - 1 for both L,   mass(r_L1) < k^2 < mass(r_L2).
Then the convex combination with mass k^2 satisfies all conditions of the proposition.
The autocorrelation K_L(d) = sum_x (L-|x|)_+ (L-|x+d|)_+ is a cubic polynomial in d for 0 <= d <= L
(discrete B-spline); it is interpolated from d = 0..3 and compared with direct sums at d = 7 and d = N."""
from fractions import Fraction as Fr

def K_direct(L, d):
    return sum((L - abs(x)) * (L - abs(x + d)) for x in range(-L + 1, L - d) if abs(x + d) < L)

def K_poly(L):
    ys = [K_direct(L, d) for d in range(4)]
    def K(d):                                   # Lagrange interpolation through d = 0, 1, 2, 3
        tot = Fr(0)
        for i in range(4):
            term = Fr(ys[i])
            for j in range(4):
                if j != i:
                    term *= Fr(d - j, i - j)
            tot += term
        return tot
    return K

for k in (30, 100, 300):
    N = int(0.08 * k ** (5 / 3))
    res = []
    for L in (k * k // 10, 10 * k * k):
        assert N < L
        K = K_poly(L)
        assert K(7) == K_direct(L, 7) and K(N) == K_direct(L, N)
        K0 = K(0)
        assert K0 == Fr(L * (2 * L * L + 1), 3)
        e1 = 2 * sum(1 - K(d) / K0 for d in range(1, N + 1))        # ||e||_1
        assert all(0 <= K(d) <= K0 for d in range(1, N + 1))
        mass = Fr(L ** 4) / K0 + (k - 1) + e1                       # sum a_L = (sum w)^2 / sum w^2
        res.append((L, e1, mass))
    (L1, e1, m1), (L2, e2, m2) = res
    t = (m2 - k * k) / (m2 - m1)
    ok = e1 <= k - 1 and e2 <= k - 1 and m1 < k * k < m2 and 0 < t < 1
    print(f"k={k}: N={N} (N/k^(5/3)={N / k ** (5 / 3):.3f}); L={L1}: ||e||_1={float(e1):.3f}, mass={float(m1):.1f}; "
          f"L={L2}: ||e||_1={float(e2):.6f}, mass={float(m2):.1f}; k-1={k - 1}, k^2={k * k}, t={float(t):.5f}; "
          f"support |d| <= {2 * L2} = {2 * L2 // (k * k)} k^2; all conditions: {ok}")
    assert ok
