# Tests for Section 8 of the notes. Small sizes; nothing here is a proof.
# Every line of output that states a check ends with True if the check passes.
import math, random
from fractions import Fraction
from itertools import combinations, product
from collections import Counter

random.seed(1194)


def singer(q):
    """A perfect difference set modulo v = q^2+q+1 with q+1 elements, q prime.
    Zeros of a linear recurrence of order 3 over the field with q elements; the result is tested."""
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
        if len(S) != q + 1:
            continue
        seen = set()
        good = True
        for x in S:
            for y in S:
                if x != y:
                    d = (x - y) % v
                    if d in seen:
                        good = False
                        break
                    seen.add(d)
            if not good:
                break
        if good and len(seen) == v - 1:
            return v, S


def D(X):
    X = sorted(X)
    return [b - a for a, b in combinations(X, 2)]


def is_sidon(X):
    d = D(X)
    return len(set(X)) == len(X) and len(set(d)) == len(d)


def primes_between(a, b):
    return [p for p in range(a + 1, b) if p > 2 and all(p % r for r in range(2, int(p ** 0.5) + 1))]


def rows(p, I, M):
    out = {}
    for d in I:
        u = (-d * pow(2, -1, p)) % p
        y = (u * u) % p
        out[d] = (u + M * y, u + d + M * y)
    return out


def cross_hits(R, Phi):
    """Labels pairs (d, d') of different rows with a difference in Phi."""
    pts = [(v, d) for d, pr in R.items() for v in pr]
    hits = []
    for (v, d), (w, e) in combinations(pts, 2):
        if d != e and abs(v - w) in Phi:
            hits.append((d, e))
    return hits


def random_sidon(k, top):
    A = []
    used = set()
    tries = 0
    while len(A) < k and tries < 100000:
        tries += 1
        x = random.randrange(1, top)
        if x in A:
            continue
        new = {abs(x - a) for a in A}
        if len(new) == len(A) and not (new & used):
            A.append(x)
            used |= new
    return sorted(A)


# ---------------------------------------------------------------- Lemma 8.2
print("Lemma 8.2 (i): the block is a Sidon set; form of the differences between rows")
ok = True
for p in (11, 13, 17, 19, 23, 29, 31):
    for _ in range(20):
        I = random.sample(range(1, (p - 1) // 2 + 1), random.randint(1, (p - 1) // 2))
        M = random.randint(4 * p + 1, 40 * p)
        R = rows(p, I, M)
        pts = [v for pr in R.values() for v in pr]
        ok &= is_sidon(pts) and len(pts) == 2 * len(I) and max(pts) < M * p and min(pts) >= 0
        ok &= all(pr[1] - pr[0] == d for d, pr in R.items())
        for (d, pr), (e, ps) in combinations(R.items(), 2):
            for v in pr:
                for w in ps:
                    h = abs(v - w)
                    m = round(h / M)
                    ok &= 1 <= m <= p - 1 and abs(h - m * M) < 2 * p
print("  7 primes, 140 instances:", ok)

print("Lemma 8.2 (ii): number of multipliers M in [H, 2H] for which h is a difference between rows")
ok = True
for p in (11, 13, 17, 19, 23):
    H = 8 * p + 1 + random.randint(0, 5 * p)
    I = list(range(1, (p - 1) // 2 + 1))
    cnt = Counter()
    for M in range(H, 2 * H + 1):
        R = rows(p, I, M)
        seen = set()
        pts = [(v, d) for d, pr in R.items() for v in pr]
        for (v, d), (w, e) in combinations(pts, 2):
            if d != e:
                seen.add(abs(v - w))
        cnt.update(seen)
    worst = max(cnt.values())
    ok &= worst < 25 * p
    print("  p = %d, H = %d: largest count %d, bound 25p = %d" % (p, H, worst, 25 * p))
print("  all below 25p:", ok)

print("Lemma 8.2 (iii): deletion of rows")
ok = True
for p in (29, 31, 37):
    B = random_sidon(12, 40 * p * p)
    Phi = set(D(B))
    I = [d for d in range(1, (p - 1) // 2 + 1) if d not in Phi]
    H = 8 * p + 1
    best = None
    for M in range(H, 2 * H + 1):
        hits = cross_hits(rows(p, I, M), Phi)
        if best is None or len(hits) < len(best[1]):
            best = (M, hits)
    M, hits = best
    J = set(I) - {d for d, e in hits}
    C = [v for pr in rows(p, J, M).values() for v in pr]
    ok &= len(I) - len(J) <= 25 * p * len(Phi) / H and not (set(D(C)) & Phi) and is_sidon(C)
print("  3 instances:", ok)

# ---------------------------------------------------------------- Lemma 8.3
print("Lemma 8.3: one round of repair (all bad events are found by enumeration)")


def repair_events(U, Phi, x):
    lab = [(d, e) for d in U for e in (0, 1)]
    z = {(d, e): x[d] + e * d for d, e in lab}
    ev = []
    for a, b in product(lab, lab):
        if a[0] != b[0] and (z[a] - z[b]) in Phi:
            ev.append((a[0], b[0]))
    sums = {}
    for a, b in combinations(lab + lab, 2):
        pass
    pairs = [(a, b) for i, a in enumerate(lab) for b in lab[i:]]
    for a, b in pairs:
        sums.setdefault(z[a] + z[b], []).append((a, b))
    for s, L in sums.items():
        if len(L) > 1:
            for (a, b) in L:
                ev.append((a[0], b[0]))
    return ev, z


ok = True
tot_del, tot_bound, trials = 0.0, 0.0, 0
for u, L in ((6, 4000), (8, 20000), (10, 60000)):
    for _ in range(40):
        B = random_sidon(10, 3000)
        Phi = set(D(B))
        U = random.sample([d for d in range(1, 200) if d not in Phi], u)
        x = {d: random.randint(1, L) for d in U}
        ev, z = repair_events(U, Phi, x)
        bad_rows = set()
        for d, e in ev:
            if d not in bad_rows and e not in bad_rows:
                bad_rows.add(d)
        Up = [d for d in U if d not in bad_rows]
        C = [x[d] + e * d for d in Up for e in (0, 1)]
        ok &= is_sidon(C) and len(C) == 2 * len(Up) and not (set(D(C)) & Phi)
        tot_del += len(bad_rows)
        tot_bound += (4 * u * u * len(Phi) + 16 * u ** 4) / L
        trials += 1
print("  %d trials: the kept rows are a Sidon set that avoids Phi: %s" % (trials, ok))
print("  mean number of deleted rows %.3f <= mean of the bound %.3f: %s"
      % (tot_del / trials, tot_bound / trials, tot_del <= tot_bound))

# ---------------------------------------------------------------- a small tower
print("Theorem 8.4: a small tower as an illustration (sampled multipliers; rows are kept greedily in the repair;")
print("  the holes after Step 1 are counted directly and are equal to the labels of the deleted rows)")


def stage(B, s):
    X = max(B)
    Phi = set(D(B))
    p = primes_between(2 * s, 4 * s)[0]
    H = max(math.ceil(s ** 1.9), 8 * p + 1)
    I = [d for d in range(1, s + 1) if d not in Phi]
    best = None
    for M in random.sample(range(H, 2 * H + 1), min(40, H + 1)):
        hits = cross_hits(rows(p, I, M), Phi)
        if best is None or len(hits) < len(best[1]):
            best = (M, hits)
    M, hits = best
    dele = set()
    for d, e in hits:
        if d not in dele and e not in dele:
            dele.add(d)
    C = [v for d, pr in rows(p, I, M).items() if d not in dele for v in pr]
    P = X + max(X, M * p) + 1
    B = sorted(set(B) | {P + c for c in C})
    # the holes after Step 1, counted directly; they must be the labels of the deleted rows
    Phi1 = set(D(B))
    missing = {d for d in range(1, s + 1) if d not in Phi1}
    assert missing == dele, (missing, dele)
    holes1 = len(missing)
    rounds = 0
    L = math.ceil(s ** 2.9)
    while True:
        Phi = set(D(B))
        U = [d for d in range(1, s + 1) if d not in Phi]
        if not U:
            break
        rounds += 1
        C, used = [], set()
        for d in U:
            x = random.randint(1, L)
            new = [x, x + d]
            cand = C + new
            dn = set(abs(a - b) for a in new for b in C) | {d}
            if len(set(cand)) == len(cand) and len(dn) == 2 * len(C) + 1 and not (dn & used) and not ((dn - {d}) & Phi):
                C = cand
                used |= dn
        if C:
            X = max(B)
            P = X + max(X, L + s) + 1
            B = sorted(set(B) | {P + c for c in C})
    return B, holes1, rounds


B = [1]
ok = True
s = 12
for j in range(1, 4):
    B, holes1, rounds = stage(B, s)
    d = D(B)
    sid = len(set(d)) == len(d)
    cov = all(n in set(d) for n in range(1, s + 1))
    ok &= sid and cov and len(B) <= 4 * s and max(B) <= 300 * s ** 2.9
    print("  stage %d: s = %d, marks %d (<= 4s: %s), holes after Step 1: %d, rounds of repair: %d, max = %d, max / s^2.9 = %.1f, Sidon: %s, [1,s] measured: %s"
          % (j, s, len(B), len(B) <= 4 * s, holes1, rounds, max(B), max(B) / s ** 2.9, sid, cov))
    s = math.ceil(s ** 1.2)
print("  all stages:", ok)

# ---------------------------------------------------------------- Proposition 8.6, 8.7
print("Proposition 8.6: clusters from a Singer set (the program uses a prime q in the range)")


def clusters(N, m):
    q = [p for p in primes_between(math.ceil(4 * N / math.sqrt(m)) - 1, math.ceil(8 * N / math.sqrt(m)))][0]
    v, S = singer(q)
    S = sorted(S)
    Sset = set(S)
    W = math.ceil(N * N / q)
    b = v // W
    best = None
    thetas = range(v) if v < 20000 else random.sample(range(v), 40)
    for theta in thetas:
        starts = [(theta + i * W) % v for i in range(b)]
        lens = [W] * (b - 1) + [v - (b - 1) * W]
        shapes = []
        for st, w in zip(starts, lens):
            pos = sorted(((x - st) % v) for x in S if (x - st) % v < w)
            mu = (q + 1) * w / v
            if len(pos) <= 2 * mu:
                shapes.append(pos)
        meas = set()
        for G in shapes:
            meas |= set(D(G))
        holes = [d for d in range(1, N + 1) if d not in meas]
        if best is None or len(holes) < len(best[1]):
            best = (shapes, holes, theta)
    shapes, holes, theta = best
    first_holes = len(holes)
    shapes = [list(G) for G in shapes]
    while len(holes) < q / 6:
        G = max(shapes, key=len)
        G.pop()
        meas = set()
        for G in shapes:
            meas |= set(D(G))
        holes = [d for d in range(1, N + 1) if d not in meas]
    shapes = [G for G in shapes if len(G) >= 2] + [[0, d] for d in holes]
    return q, v, shapes, first_holes, holes


ok = True
for N, m in ((30, 9), (60, 15), (100, 21), (40, 4), (1000, 100)):
    q, v, shapes, first_holes, holes = clusters(N, m)
    alld = [d for G in shapes for d in D(G)]
    c1 = all(2 <= len(G) <= m for G in shapes)
    c2 = len(set(alld)) == len(alld) and all(d in set(alld) for d in range(1, N + 1))
    tot = sum(len(G) for G in shapes)
    c3 = q / 3 <= tot <= 9 * q + 1
    c4 = sum(1 for G in shapes if len(G) == 2) >= q / 6
    # (v): placement
    placed, top, span = [], -1, 0
    diam = max(max(G) - min(G) for G in shapes)
    for G in shapes:
        base = 0 if top < 0 else top + max(N, span, diam) + 1
        placed += [base + g - min(G) for g in G]
        top = max(placed)
        span = top - min(placed)
    dd = D(placed)
    c5 = len(set(dd)) == len(dd) and all(d in set(dd) for d in range(1, N + 1)) and len(placed) == tot
    M = tot
    S2 = sum(len(G) ** 2 for G in shapes)
    # Proposition 8.7 needs each d <= N exactly once inside the shapes: true here, because all differences are distinct.
    h = (N + 1) // 2
    rhs = sum(max(0, h + (M - 1) * (1 - j * j)) for j in range(-h - 2, h + 3))
    c7 = S2 >= rhs and M >= N / (4 * m ** (2 / 3))
    ok &= c1 and c2 and c3 and c4 and c5 and c7 and first_holes <= 4 * q
    print("  N = %d, m = %d, q = %d: holes before the pairs %d (<= 4q), shapes %d, marks %d, (i) %s (ii) %s (iii) %s (iv) %s (v) %s; Prop. 8.7: S_2 = %d >= %d and M >= N/(4 m^(2/3)) = %.1f: %s"
          % (N, m, q, first_holes, len(shapes), tot, c1, c2, c3, c4, c5, S2, rhs, N / (4 * m ** (2 / 3)), c7))
print("  all:", ok)

# ---------------------------------------------------------------- Lemma 8.14
print("Lemma 8.14: a ruler for [1, T] that avoids a set Phi (T = 300, q = 47)")


def lemma_814(T, q, Phi):
    f = len(Phi)
    J = 20 * q + 12 * f * T / q
    K0 = q + 1 + 2 * J
    H = 2 * K0 ** 3 + 4 * K0 ** 2 + 4 * K0 * f + 6 * K0 + T
    v, S = singer(q)
    nb = v // T
    lens = [T] * (nb - 1) + [v - (nb - 1) * T]
    best = None
    for theta in random.sample(range(v), 60):
        pos = sorted((x - theta) % v for x in S)
        S1, start = [], 0
        for w in lens:
            inbin = [x for x in pos if start <= x < start + w]
            if len(inbin) <= 2 * (q + 1) * w / v:
                S1 += inbin
            start += w
        d1 = set(D(S1))
        lost = sum(1 for d in range(1, T + 1) if d not in d1)
        if best is None or lost < best[0]:
            best = (lost, S1)
    lostA, S1 = best
    okA = lostA <= 20 * q and is_sidon(S1)
    deg = max(sum(1 for y in S1 if y != x and abs(y - x) <= T) for x in S1)
    okA &= deg < 12 * T / q
    S2 = list(S1)
    dels = 0
    while True:
        hit = None
        for a, b in combinations(sorted(S2), 2):
            if b - a in Phi:
                hit = b
                break
        if hit is None:
            break
        S2.remove(hit)
        dels += 1
    d2 = set(D(S2))
    U = [d for d in range(1, T + 1) if d not in Phi and d not in d2]
    okB = dels <= f and len(U) <= J and not (d2 & Phi)
    S = sorted(S2)
    cur = set(D(S))
    largest_t = 0
    for d in U:
        if d in cur:
            continue
        Sset = set(S)
        t = 0
        while True:
            if t not in Sset and t + d not in Sset:
                new = [abs(t + e - a) for e in (0, d) for a in S]
                if len(set(new)) == len(new) and not any(x in Phi or x in cur or x == d for x in new):
                    break
            t += 1
        largest_t = max(largest_t, t)
        cur |= set(new) | {d}
        S = sorted(S + [t, t + d])
    dd = D(S)
    okC = (len(set(dd)) == len(dd) and not (set(dd) & Phi) and all(d in set(dd) or d in Phi for d in range(1, T + 1))
           and len(S) <= K0 and max(S) <= H and largest_t <= H - T)
    return okA, okB, okC, lostA, dels, len(U), len(S), max(S), J, K0, H


ok = True
for npts in (0, 6):
    Phi = set(D(random_sidon(npts, 4000))) if npts else set()
    okA, okB, okC, lostA, dels, holes, marks, top, J, K0, H = lemma_814(300, 47, Phi)
    ok &= okA and okB and okC
    print("  f = %d: labels lost in Step A %d (<= 20q = 940), deletions %d, holes %d (<= J = %.0f), marks %d (<= K_0 = %.0f), max %d (<= H = %.3g); steps A, B, C: %s %s %s"
          % (len(Phi), lostA, dels, holes, J, marks, K0, top, H, okA, okB, okC))
print("  all:", ok)

# ---------------------------------------------------------------- Proposition 8.8 (i)
print("Proposition 8.8 (i): E <= ceil(2N/r) (M + 2 h(r)) on random Sidon sets")
ok = True
cases = 0
for _ in range(60):
    G = random_sidon(random.randint(5, 40), random.choice([300, 2000, 20000]))
    d = D(G)
    for N in (5, 17, 60, 250, 1000):
        E = sum(1 for x in d if N < x <= 2 * N)
        for r in (1, 2, 3, 7, N // 2 or 1, N):
            if 1 <= r <= N:
                hr = sum(1 for x in d if x <= r)
                ok &= E <= math.ceil(2 * N / r) * (len(G) + 2 * hr)
                cases += 1
print("  %d cases: %s" % (cases, ok))

# ---------------------------------------------------------------- Propositions 8.10, 8.11
print("Propositions 8.10 and 8.11: exact enumeration for small sizes")
n, K = 4, 3
edges = [(0, 1), (1, 2), (2, 3), (0, 2), (3, 1)]
tot = Fraction(0)
for gains in product(range(K), repeat=len(edges)):
    Z = sum(1 for x in product(range(K), repeat=n) if all((x[j] - x[i]) % K != g for (i, j), g in zip(edges, gains)))
    tot += Z
EZ = tot / K ** len(edges)
print("  n = 4, K = 3, m = 5: E Z =", EZ, "= K^n (1 - 1/K)^m:", EZ == Fraction(K ** n) * Fraction(K - 1, K) ** len(edges))
ok = True
for _ in range(50):
    n, K = random.randint(3, 6), random.randint(2, 5)
    x = [random.randrange(K) for _ in range(n)]
    y = [random.randrange(K) for _ in range(n)]
    both = sum(1 for i in range(n) for j in range(n) if i != j for g in range(K)
               if (x[j] - x[i]) % K != g and (y[j] - y[i]) % K != g)
    prob = Fraction(both, n * (n - 1) * K)
    cnt = Counter((a - b) % K for a, b in zip(x, y))
    r = Fraction(sum(c * (c - 1) for c in cnt.values()), n * (n - 1))
    ok &= prob == 1 - Fraction(2, K) + r / K
print("  Step 1 of Proposition 8.11, 50 random pairs of assignments:", ok)
A_ok = True
for K in (2, 3, 5, 10, 50):
    A = (math.log(K) - 1 + 1 / K) / (1 - 1 / K) ** 2
    for _ in range(2000):
        w = [random.random() ** random.choice([1, 3, 8]) for _ in range(K)]
        t = sum(w)
        p = [a / t for a in w]
        I = sum(a * math.log(K * a) for a in p if a > 0)
        S = sum(a * a for a in p) - 1 / K
        A_ok &= I >= A * S - 1e-12
print("  Step 3, I(p) >= A S for 10000 random vectors p:", A_ok)
