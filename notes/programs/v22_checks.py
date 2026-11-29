# Tests for Section 16 and Section 15.4 of the notes (version 2.2). Small sizes; nothing here is a proof.
# Every line of output that states a check ends with True if the check passes.
import math
from itertools import combinations


def D(X):
    X = sorted(X)
    return [b - a for a, b in combinations(X, 2)]


def build(theta, K, nmax, least_from=None):
    """The construction of Theorem 16.2 (least_from = None), or the greedy set (start of the search = least_from)."""
    A, diffs = [], set()
    tops = {}
    for n in range(1, nmax + 1):
        if n not in diffs:
            x = math.ceil(K * n ** theta) if least_from is None else least_from
            while True:
                if x not in A and x + n not in A:
                    new = [abs(x + e - a) for e in (0, n) for a in A]
                    if len(set(new)) == len(new) and n not in new and not (set(new) & diffs):
                        break
                x += 1
            if least_from is None:
                assert x < 2 * K * n ** theta
            for a in A:
                for e in (0, n):
                    tops[abs(x + e - a)] = max(x + e, a)
            tops[n] = x + n
            diffs |= set(new) | {n}
            A += [x, x + n]
    return sorted(A), tops


print("Theorem 16.2: the thin set, K = 16")
ok = True
for gamma, nmax in ((1 / 3, 60), (1 / 4, 40)):
    theta = 1 / gamma
    A, tops = build(theta, 16, nmax)
    d = D(A)
    sid = len(set(d)) == len(d)
    cov = all(n in tops for n in range(1, nmax + 1))
    top_ok = all(tops[n] <= 33 * n ** theta + 1e-6 for n in range(1, nmax + 1))
    cnt_ok = all(i + 1 <= 2 * (a / 16) ** gamma + 1e-9 for i, a in enumerate(A))
    ok &= sid and cov and top_ok and cnt_ok
    print("  gamma = %.3f, labels up to %d: %d marks, Sidon %s, covered %s, a_n <= 33 n^theta %s, A(x) <= 2 (x/16)^gamma %s"
          % (gamma, nmax, len(A), sid, cov, top_ok, cnt_ok))
print("  all:", ok)

print("Section 16.5: the greedy set (least start from 1)")
A, tops = build(3, 16, 80, least_from=1)
d = D(A)
R, okg = 0, len(set(d)) == len(d)
for N in range(1, 81):
    R = max(R, tops[N])
    okg &= R <= 16 * N ** 3 + N
print("  N = 80: %d marks, R(80) = %d, R(N) <= 16 N^3 + N for all N <= 80: %s; R(80) / 80^3 = %.3f" % (len(A), R, okg, R / 80 ** 3))
i0 = A[0]
print("  labels n = x_i - x_0 have a_n = n + x_0:", all(tops[a - i0] == a for a in A[1:] if a - i0 <= 80))

print("Proposition 16.5: for each top the largest a_n / n^2 is at the adjacent pair")
okq = True
for i in range(1, len(A)):
    z, h = A[i], A[i] - A[i - 1]
    okq &= all(z / (z - y) ** 2 <= z / h ** 2 + 1e-12 for y in A[:i])
print("  ", okq)

print("Proposition 16.3 on the greedy set, N = 80")
N = 80
labels = sorted(n for n in range(1, N + 1))
# longest set of labels with non-decreasing tops (longest non-decreasing subsequence of the tops)
best = [1] * N
for i in range(N):
    for j in range(i):
        if tops[j + 1] <= tops[i + 1]:
            best[i] = max(best[i], best[j] + 1)
s = max(best)
M = sum(1 for a in A if a <= max(tops[n] for n in range(1, N + 1)))
print("  longest set with monotone tops: %d; M(N) = %d >= s^2/(3N) = %.1f: %s" % (s, M, s * s / (3 * N), M >= s * s / (3 * N)))

print("Proposition 15.10: window moments of two sets with the same differences")
okm = True
for G, expect in (([0, 1, 4, 10, 12, 17], (45, 12, 0)), ([0, 1, 8, 11, 13, 17], (45, 13, 1))):
    X = 10
    direct = [0, 0, 0]
    for t in range(min(G) - X - 1, max(G) + 1):
        m = sum(1 for g in G if t < g <= t + X)
        for r in (2, 3, 4):
            direct[r - 2] += math.comb(m, r)
    formula = [sum(max(X - (v - u), 0) * math.comb(sum(1 for g in G if u < g < v), r - 2) for u, v in combinations(G, 2)) for r in (2, 3, 4)]
    okm &= tuple(direct) == expect == tuple(formula)
    print("  %s: differences %s; (M_2, M_3, M_4) at X = 10: %s" % (G, sorted(D(G)), tuple(direct)))
print("  same differences, formula equal to the direct count, values (45,12,0) and (45,13,1):", okm and sorted(D([0, 1, 4, 10, 12, 17])) == sorted(D([0, 1, 8, 11, 13, 17])))
