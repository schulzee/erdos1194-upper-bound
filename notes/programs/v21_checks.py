# Tests for Section 15 of the notes (version 2.1). Small sizes; nothing here is a proof.
# Every line of output that states a check ends with True if the check passes.
import math, random
from itertools import combinations

random.seed(1194)


def D(X):
    X = sorted(X)
    return [b - a for a, b in combinations(X, 2)]


def singer(q):
    v = q * q + q + 1
    rnd = random.Random(q)
    while True:
        a, b, c = rnd.randrange(q), rnd.randrange(q), rnd.randrange(1, q)
        s0, s1, s2 = 0, 0, 1
        S = []
        for i in range(v):
            if s0 == 0:
                S.append(i)
            s0, s1, s2 = s1, s2, (a * s2 + b * s1 + c * s0) % q
        if len(S) == q + 1 and len({(x - y) % v for x in S for y in S if x != y}) == v - 1:
            return v, S


# ---------------------------------------------------------------- the lemma on sets of Theorem 15.1
print("Theorem 15.1, lemma on sets: sum of C(|B_i|,2) >= m^2/16 for families with pairwise intersections of size 1 and no common point")
ok, cases = True, 0
for q in (2, 3, 5):
    v, S = singer(q)
    lines = [frozenset((s + i) % v for s in S) for i in range(v)]
    for _ in range(300):
        m = random.randint(3, v)
        fam = random.sample(lines, m)
        if frozenset.intersection(*fam):
            continue
        cases += 1
        ok &= sum(len(B) * (len(B) - 1) // 2 for B in fam) >= m * m / 16
    # sub-families restricted to a subset of the points (still pairwise intersections <= 1; keep those with exactly 1)
for m in range(3, 12):   # near-pencils: m-1 sets through P, each with one own point, and one set of the own points
    fam = [frozenset({0, i}) for i in range(1, m)] + [frozenset(range(1, m))]
    cases += 1
    ok &= sum(len(B) * (len(B) - 1) // 2 for B in fam) >= m * m / 16
print("  %d families (lines of small projective planes, near-pencils): %s" % (cases, ok))

# ---------------------------------------------------------------- Theorem 15.1 on small sets
print("Theorem 15.1: all Sidon subsets of several turns of a small modular Sidon set")
ok, count = True, 0
for v, S, turns in ((7, [0, 1, 3], 4), (13, [0, 1, 3, 9], 3), (21, [0, 1, 4, 14, 16], 2)):
    sites = [s + b * v for b in range(turns) for s in S]
    E = sorted(S)
    g = max((E[(i + 1) % len(E)] - E[i]) % v or v for i in range(len(E)))
    best = {}
    for mask in range(1, 1 << len(sites)):
        A = [sites[i] for i in range(len(sites)) if mask >> i & 1]
        d = D(A)
        if len(set(d)) != len(d):
            continue
        ds = set(d)
        T = 0
        while T + 1 in ds:
            T += 1
        if T < 1 or T >= v:
            continue
        count += 1
        L = max(A) - min(A)
        k = L // v
        r = {}
        for a in A:
            r[a % v] = r.get(a % v, 0) + 1
        c1 = sum(x * (x - 1) // 2 for x in r.values()) <= k
        c2 = all(s in r for s in S if any(0 < (s2 - s) % v <= T or 0 < (s - s2) % v <= T for s2 in S if s2 != s))
        mu = max(2, 4 * math.sqrt(k))
        c3 = min(sum(1 for s in S if (s - w) % v <= T) for w in range(v)) <= mu
        c4 = T + 1 < g * (1 + mu)
        ok &= c1 and c2 and c3 and c4
        best[k] = max(best.get(k, 0), T)
    print("  modulus %d, %d turns: largest T for k = 0, 1, ...: %s" % (v, turns, [best[k] for k in sorted(best)]))
print("  %d Sidon subsets, parts (i) to (iv): %s" % (count, ok))

# ---------------------------------------------------------------- Lemma 15.5
print("Lemma 15.5: the identities and the inequality on finite sets that measure [1, T] exactly once")


def spans_and_check(A, T):
    A = sorted(A)
    idx = {a: i for i, a in enumerate(A)}
    pair = {}
    for i, a in enumerate(A):
        k = i + 1
        while k < len(A) and A[k] - a <= T:
            assert A[k] - a not in pair
            pair[A[k] - a] = k - i
            k += 1
    assert all(d in pair for d in range(1, T + 1))
    ok = True
    for X in (T + 1, T // 2 + 1):
        lo, hi = A[0] - X - 1, A[-1] + 1
        ms = []
        Aset = set(A)
        cnt = sum(1 for a in A if lo < a <= lo + X)
        for t in range(lo, hi):
            ms.append(cnt)
            cnt += (t + X + 1 in Aset) - (t + 1 in Aset)
        ok &= sum(m * (m - 1) for m in ms) == X * (X - 1)
        s = math.sqrt(X) / math.log(X)
        for j in range(1, max(pair.values()) + 2):
            lhs = sum(max(m - j, 0) ** 2 for m in ms)
            num = 2 * sum(X - d for d in range(1, X) if pair[d] < j) + sum(X - d for d in range(1, X) if pair[d] == j)
            ok &= lhs == X * (X - 1) - num
            P = num / (X * (X - 1))
            Sj = sum(1 / d for d in range(1, X) if d > s and pair[d] == j)
            ok &= j * Sj >= 1 - P - 4 / math.log(X) - 1e-12
    return ok, max(pair.values())


res = []
for q in (31, 101, 331):
    v, S = singer(q)
    E = sorted(S)
    i = max(range(len(E)), key=lambda i: (E[(i + 1) % len(E)] - E[i]) % v)
    g = (E[(i + 1) % len(E)] - E[i]) % v
    start = E[(i + 1) % len(E)]
    cutset = sorted((x - start) % v for x in S)
    okq, mx = spans_and_check(cutset, g - 1)
    res.append(okq)
    print("  cut of a Singer set, q = %d: measures [1, %d], largest span %d: %s" % (q, g - 1, mx, okq))
print("  all:", all(res))

# ---------------------------------------------------------------- Section 15.2 example
ok = True
for p in (101, 499, 1009):
    pts = [(1, x, y) for x in range(1, int(math.isqrt(p)) // 4 + 1) for y in range(-(-p // 8), p // 4 + 1)]
    ok &= all((u[1] * w[1] + u[2] * w[0] + u[0] * w[2]) % p != 0 for u in pts for w in pts)
    print("  p = %d: %d points, %.4f p^(3/2), no pair with form 0" % (p, len(pts), len(pts) / p ** 1.5))
print("Section 15.2, the polarity example:", ok)

# ---------------------------------------------------------------- Proposition 15.8
LIM = 600
E4 = [sum(((n >> i) & 1) * 4 ** i for i in range(8)) for n in range(256)]
C0 = sorted(set([5 * b for b in E4 if 5 * b <= 20 * LIM] + [10 * b + 1 for b in E4 if 10 * b + 1 <= 20 * LIM] + list(range(3, 20 * LIM, 5))))
C = [c + 1 for c in C0]
mult, top, minbetween = {}, {}, {}
for i, a in enumerate(C):
    k = i + 1
    while k < len(C) and C[k] - a <= LIM:
        d = C[k] - a
        mult[d] = mult.get(d, 0) + 1
        top[d] = max(top.get(d, 0), C[k])
        minbetween[d] = min(minbetween.get(d, 10 ** 9), k - i - 1)
        k += 1
cov = all(d in mult for d in range(1, LIM + 1))
uniq = all(mult[d] == 1 for d in range(1, LIM + 1) if d % 5 in (1, 4))
tops = max(top[d] / d for d in range(1, LIM + 1) if d % 5 in (1, 4))
between = all(minbetween[d] >= d / 5 - 1 for d in range(1, LIM + 1))
print("Proposition 15.8, labels up to %d: all covered %s; d = +-1 mod 5 has one pair %s; largest top/d for these %.2f; at least d/5 - 1 marks between %s: %s"
      % (LIM, cov, uniq, tops, between, cov and uniq and between))
