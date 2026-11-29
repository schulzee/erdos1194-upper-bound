# Tests for Sections 9 to 14 of the notes (version 2). Small sizes; nothing here is a proof.
# Every line of output that states a check ends with True if the check passes.
import math, random
from itertools import combinations

random.seed(1194)


def D(X):
    X = sorted(X)
    return [b - a for a, b in combinations(X, 2)]


def is_sidon(X):
    d = D(X)
    return len(set(X)) == len(X) and len(set(d)) == len(d)


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % r for r in range(2, int(p ** 0.5) + 1))]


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


# ---------------------------------------------------------------- Theorem 9.1
print("Theorem 9.1: the set with covering and separation, constant delta, labels up to 2^15")
LIM = 2 ** 15
for delta in (0.5, 0.25):
    covered = bytearray(LIM + 1)
    runs = []
    i = 1
    while 2 ** i <= LIM:
        m = int(delta * 2 ** i)
        run = list(range(2 ** i, 2 ** i + m))
        runs.append(run)
        for a in range(len(run)):
            s = 0
            for b in range(a, len(run)):
                s += run[b]
                if s > LIM:
                    break
                covered[s] = 1
        i += 1
    U = [n for n in range(1, LIM + 1) if not covered[n]]
    G = sorted(set(U) | {x for r in runs for x in r if x <= LIM})
    # (H1) for all n <= LIM, through the gaps: n is a gap or a sum of consecutive gaps
    pos = {g: k for k, g in enumerate(G)}
    block = bytearray(LIM + 1)
    for a in range(len(G)):
        s = 0
        for b in range(a, len(G)):
            s += G[b]
            if s > LIM:
                break
            block[s] = 1
    h1 = all(block[n] for n in range(1, LIM + 1))
    # the test (9.2)
    ok92 = True
    I0, I1 = math.log2(1 + delta / 4), math.log2(1 + delta / 2)
    for p in (3, 5, 7, 11, 13):
        for n in range(p, LIM + 1, p):
            if n >= 4 * p * max(2 * p, 8) / delta:
                f = (math.log2(n) - math.log2(p)) % 1.0
                if I0 + 1e-12 <= f <= I1 - 1e-12:
                    ok92 &= bool(covered[n])
    # tops: b_k <= 1 + S(n) is an identity of the construction; print S(n)/n^2 at the end
    S = sum(G)
    dens = [sum(1 for n in U if 2 ** k <= n < 2 ** (k + 1)) / 2 ** k for k in (8, 11, 14)]
    print("  delta = %.2f: gaps %d, (H1) for all n <= 2^15: %s; test (9.2) for p <= 13: %s; S(n)/n^2 at 2^15 = %.3f <= 2 delta + U(n)/n = %.3f: %s"
          % (delta, len(G), h1, ok92, S / LIM ** 2, 2 * delta + len(U) / LIM, S / LIM ** 2 <= 2 * delta + len(U) / LIM))
    print("    proportion of U in [2^8,2^9), [2^11,2^12), [2^14,2^15): %.3f %.3f %.3f" % tuple(dens))

# ---------------------------------------------------------------- Remark 9.3 (MacMahon 1923)
print("Remark 9.3 (MacMahon 1923): increasing gaps force a repeated block sum at 29")
g = []
sums = {}
forced = []
while True:
    h = 1
    while h in sums:
        h += 1
    if h > 29:
        break
    g.append(h)
    forced.append(h)
    for a in range(len(g)):
        s = sum(g[a:])
        sums[s] = sums.get(s, 0) + 1
rep = sorted(n for n, c in sums.items() if c > 1)
print("  greedy gaps up to 29:", forced, "; the first eight are forced; first repeated sum:", rep[0], "; no repeated sum below 29:", forced[:8] == [1, 2, 4, 5, 8, 10, 14, 15] and rep[0] == 29)

# ---------------------------------------------------------------- Lemmas 9.6, 9.7, Proposition 9.8
ok = True
for _ in range(100):
    X = random.randint(5, 40)
    Y = []
    while len(Y) < 5:
        y = random.randrange(60)
        if is_sidon(Y + [y]):
            Y.append(y)
    used, rows = set(), {}
    for y in Y:
        R = []
        for _t in range(200):
            x = random.randrange(X + 1)
            if x in R:
                continue
            nd = {abs(x - r) for r in R}
            if len(nd) == len(R) and not (nd & used) and is_sidon(R + [x]):
                R.append(x)
                used |= nd
            if len(R) == 3:
                break
        rows[y] = R
    Q = 2 * X + 1
    A = [Q * y + x for y in Y for x in rows[y]]
    ok &= is_sidon(A)
print("Lemma 9.6 (lattice of rows), 100 random instances:", ok)
ok = True
for m in range(1, 9):
    for a in range(m * (m - 1) + 1, m * (m - 1) + 30):
        ok &= is_sidon([k * (k + 1) // 2 for k in range(a - 1, a + m)])
print("Lemma 9.7 (triangular numbers), m <= 8:", ok)
ok = True
for q in (5, 7, 11, 13, 17, 19, 23, 29, 31):
    v, S = singer(q)
    Sset = set(S)
    for L in range(0, v + 1, max(1, v // 40)):
        for st in range(0, v, max(1, v // 25)):
            cnt = sum(1 for i in range(L) if (st + i) % v in Sset)
            ok &= abs(cnt - L * (q + 1) / v) <= math.sqrt(q) * (1 + math.log(v))
print("Proposition 9.8 (Singer sets in intervals), q <= 31:", ok)

# ---------------------------------------------------------------- Propositions 10.2, 10.3, 10.4, Lemma 10.5
print("Propositions 10.2 and 10.3: lifts of the shell (N, 2N] from Singer sets, q <= 31")


def liftable(v, S, labels):
    """Weighted union-find for the equations x_top - x_bottom = d."""
    pair = {}
    for a in S:
        for b in S:
            if a != b:
                pair[(b - a) % v] = (a, b)
    par = {s: s for s in S}
    off = {s: 0 for s in S}   # x_s - x_root

    def find(s):
        if par[s] == s:
            return s, 0
        r, o = find(par[s])
        par[s] = r
        off[s] += o
        return r, off[s]

    for d in labels:
        a, b = pair[d]
        ra, oa = find(a)
        rb, ob = find(b)
        if ra == rb:
            if ob - oa != d:
                return False
        else:
            par[rb] = ra
            off[rb] = oa + d - ob
    return True


ok2 = ok3 = True
for q in (7, 11, 13, 17, 19, 23, 29, 31):
    v, S = singer(q)
    E = sorted(S)
    g = max((E[(i + 1) % len(E)] - E[i]) % v for i in range(len(E)))
    for N in range(2, v // 4):
        lab = range(N + 1, 2 * N + 1)
        lf = liftable(v, S, lab)
        if g > 2 * N:
            ok3 &= lf
        if g <= N:
            ok3 &= not lf
        if N * (3 * N + 1) // 2 < v:
            best = min(sum(1 for d in lab for a in S if ((a + d) % v) in set(S) and (a - th) % v + d >= v) for th in range(v))
            ok2 &= best == 0 and lf
print("  Proposition 10.2 (a rotation without wrap when the sum of the labels is below v):", ok2)
print("  Proposition 10.3 (g > 2N: lift exists; g <= N: no lift):", ok3)
found = []
def rec(X, top):
    d = D(X)
    if len(X) >= 3 and len(set(d)) == len(d) and sorted(d) == list(range(min(d), max(d) + 1)):
        found.append(tuple(X))
    for x in range(X[-1] + 1, top + 1):
        nd = [x - y for y in X]
        if len(set(nd) | set(d)) == len(nd) + len(d):
            rec(X + [x], top)
rec([0], 22)
big = [X for X in found if len(X) >= 6]
print("Proposition 10.4: Sidon sets in [0, 22] with 3 or more marks whose difference set is an interval:", found, "; none with 6 marks:", not big)
ok = True
gap = lambda i: int(round(i ** (2 / 3) - 0.5 + 1e-9)) if False else int(i ** (2 / 3) + 1e-9)
b = [1]
for i in range(1, 40000):
    b.append(b[-1] + max(1, gap(i)))
gaps = [b[i] - b[i - 1] for i in range(1, len(b))]
first = {}
for i, u in enumerate(gaps):
    first.setdefault(u, i)
for d in range(8, 1025):
    h = 1
    while 8 * h ** 3 <= d:
        u, r = divmod(d, h)
        st = first[u + 1] - (h - r)
        ok &= sum(gaps[st:st + h]) == d
        h += 1
print("Lemma 10.5 (iii) (supply), d <= 1024:", ok)

# ---------------------------------------------------------------- Lemma 11.1, Proposition 11.2
ok1 = ok2 = True
for p, k in ((3, 2), (3, 3), (5, 2), (5, 3), (7, 2)):
    P = p ** k
    cnt = {}
    for x1 in range(P):
        for x2 in range(P):
            a = (x1 - x2) % P
            if a:
                key = (a, (x1 * x1 - x2 * x2) % P)
                cnt[key] = cnt.get(key, 0) + 1
    for (a, bb), c in cnt.items():
        v = 0
        while a % p ** (v + 1) == 0:
            v += 1
        ok1 &= c == p ** v and bb % p ** v == 0
    Q = 4 * P + 1
    block = [X + Q * ((X * X) % P) for X in range(2 * P) if X % P]
    random.shuffle(block)
    S, used = [], set()
    for m in block:
        nd = {abs(m - s) for s in S}
        if len(nd) == len(S) and not (nd & used):
            S.append(m)
            used |= nd
    bound = min(p ** v + 2 * math.sqrt(2) * P * p ** (-v / 2) for v in range(1, k))
    ok2 &= len(S) <= bound
    print("  p = %d, k = %d: block %d marks, greedy Sidon subset %d, bound %.1f" % (p, k, len(block), len(S), bound))
print("Lemma 11.1 (multiplicities):", ok1, "; Proposition 11.2 (bound):", ok2)

# ---------------------------------------------------------------- Theorem 13.2
ok = True
wit = {3: (12, [0, 5, 8, 14, 18, 25]), 4: (18, [0, 6, 14, 23, 27, 34, 39, 49]), 5: (23, [0, 10, 16, 21, 28, 36, 45, 58, 77, 91]),
       6: (28, [0, 12, 20, 30, 39, 46, 52, 63, 77, 100, 121, 136])}
cases = 0
for s, (T, G) in wit.items():
    k = len(G)
    for h in range(2 * s, T // 2 + 1):
        ok &= h ** 4 <= 512 * k ** 4 * (h * max(0, k - 2 * s + 1) + 1.5 * s * s)
        F = {}
        for x in G:
            for u in range(h):
                F[x + u] = F.get(x + u, 0) + 1
        C = lambda j: sum(c * F.get(x + j * h, 0) for x, c in F.items())
        ok &= C(0) == k * h + (h - s) * (h - s + 1) and C(1) == h * h - s * (s - 1) // 2
        cases += 1
print("Theorem 13.2 (identities for C_0, C_1 and the inequality) on the witnesses of Section 4.1, %d cases: %s" % (cases, ok))

# ---------------------------------------------------------------- Section 14
print("Section 14: sorted blocks")


def block_half(N):
    q = [p for p in primes_upto(4 * N + 2) if p >= 2 * N + 1][0]
    x = {d: (q - d // 2 if d % 2 == 0 else (q - d) // 2) for d in range(1, N + 1)}
    y = {d: (d * d) % q for d in range(1, N + 1)}
    return q, x, y


ok = True
for N in (4, 8, 16, 32, 64):
    q, x, y = block_half(N)
    pts = [(x[d], y[d]) for d in x] + [(x[d] + d, y[d]) for d in x]
    vec = [(a[0] - b[0], a[1] - b[1]) for a in pts for b in pts if a != b]
    ok &= len(set(pts)) == 2 * N and len(set(vec)) == len(vec)
    ok &= all(0 <= x[d] < q and y[d] <= min(q, math.sqrt(q) * d) for d in x) and q < 4 * N
print("  Proposition 14.4 (block with levels d^2 mod q), N <= 64:", ok)
ok = True
for N in (6, 10, 16, 24, 32):
    q = [p for p in primes_upto(4 * N + 2) if p >= 2 * N + 1][0]
    best = min(max(((bb * d * d + e) % q) / d for d in range(1, N + 1)) for bb in range(1, q) for e in range(q))
    low = (math.sqrt(4 * N + 9) - 3) / 4
    ok &= best > low
    print("    N = %d, q = %d: least max y_d/d over the level maps = %.3f > %.3f" % (N, q, best, low))
print("  Proposition 14.5:", ok)
# Theorem 14.3 with the blocks of Proposition 14.4 (a = 1/2, c_1 = 4, c_2 = 4)
c1, c2 = 4, 4
K = (3 * c1 + 5) * c2 + 2 * c1 + 4
B, ok = [1], True
for j in range(1, 4):
    X = max(B)
    N = X
    q, x, y = block_half(N)
    DB = set(D(B))
    I = [d for d in range(1, N + 1) if d not in DB]
    W = c1 * N + N - 1
    P, M = X + W + 1, X + 3 * W + 1
    C = [x[d] + M * y[d] for d in I] + [x[d] + d + M * y[d] for d in I]
    B = sorted(set(B) | {P + c for c in C})
    dd = D(B)
    sid = len(set(dd)) == len(dd)
    cov = set(range(1, N + 1)) <= set(dd)
    # the top of the pair of each label n <= N, by a scan of the sorted set (every stage, also the third)
    tops = {}
    Bs = sorted(B)
    for i_, lo in enumerate(Bs):
        j_ = i_ + 1
        while j_ < len(Bs) and Bs[j_] - lo <= N:
            tops[Bs[j_] - lo] = Bs[j_]
            j_ += 1
    worst = max(t_ / (K ** 2.5 * n ** 4) for n, t_ in tops.items())
    ok &= len(tops) == N and worst <= 1
    ok &= sid and cov and max(B) <= K * N * N
    print("    stage %d: N = %d, marks %d, max = %d <= K N^2 = %d, Sidon: %s, [1,N] measured: %s, max a_n / (K^2.5 n^4) = %.2e (<= 1)"
          % (j, N, len(B), max(B), K * N * N, sid, cov, worst))
print("  Theorem 14.3 with a = 1/2, three stages:", ok)
rho = lambda kap: (1 + 3 * kap - math.sqrt((1 + 3 * kap) ** 2 - 4 * kap ** 2)) / (2 * kap ** 2)
e = lambda mu, eta: (1 + eta) / rho((1 - mu) / (1 + eta))
c0 = 2 * math.sqrt(3) - 1
mu = 1e-4
zs = [e(m_, c0 * m_) for m_ in (1e-2, 1e-3)]
print("  Proposition 14.8: e(0,0) = %.6f = 2 + sqrt 3: %s; for small mu the exponent is below 2 + sqrt 3 for c = %.3f and at c = 2 sqrt 3 - 1, and above for c = %.3f: %s"
      % (e(0, 0), abs(e(0, 0) - 2 - math.sqrt(3)) < 1e-9, c0 - 0.05, c0 + 0.05,
         e(mu, (c0 - 0.05) * mu) < e(0, 0) < e(mu, (c0 + 0.05) * mu) and all(z < e(0, 0) for z in zs)))
print("    at the threshold: e - (2 + sqrt 3) = %.3e (mu = 0.01), %.3e (mu = 0.001): second order in mu" % (zs[0] - e(0, 0), zs[1] - e(0, 0)))
