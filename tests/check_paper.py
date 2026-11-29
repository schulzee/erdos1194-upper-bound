# Referee sanity tests for paper/erdos1194_upper_bound.md (written by an AI referee agent).
# Small brute force; nothing here is a proof.
import random, itertools, math
random.seed(1194)

def is_sidon(pts):
    pts = sorted(set(pts)); seen = set()
    for i in range(len(pts)):
        for j in range(i):
            d = pts[i]-pts[j]
            if d in seen: return False
            seen.add(d)
    return True

def rand_sidon(k, M):
    A = []
    tries = 0
    while len(A) < k and tries < 10000:
        tries += 1
        x = random.randrange(M)
        if x not in A and is_sidon(A+[x]): A.append(x)
    return sorted(A)

def D(X): return {x-y for x in X for y in X if x != y}

def g1(c, c2, Phi):
    return all((x-y) not in Phi for x in (c[1], c[1]+c[0]) for y in (c2[1], c2[1]+c2[0]))

def pts(S): return [p for (d, z) in S for p in (z, z+d)]

# Test 1: Lemma 3(b): distinct classes + (g1) => four points Sidon.
# Test 2: Lemma 3(d): for a good pair c,c' and a class f, the number of c'' = (f, z'') such that
#         {c,c',c''} is a minimal bad triple is bounded independently of W (kappa != 0).
viol_b = 0; pairs_b = 0; max_d = 0
for trial in range(30):
    N = random.choice([3, 4, 5, 6])
    A = rand_sidon(random.randint(0, 2*N), 400)
    DA = D(A)
    J = set(range(-2*N, 2*N+1)); Phi = DA | J
    I = [d for d in range(1, 2*N+1) if d not in DA]
    if len(I) < 3: continue
    W = 3000
    for _ in range(400):
        d, e = random.sample(I, 2)
        c = (d, random.randrange(W)); c2 = (e, c[1] + random.randrange(-60, 60))
        if c2[1] < 0 or not g1(c, c2, Phi): continue
        pairs_b += 1
        if not is_sidon(pts([c, c2])): viol_b += 1
    for _ in range(6):
        d, e, f = random.sample(I, 3)
        c = (d, random.randrange(1000, 2000)); c2 = (e, c[1] + random.randrange(-200, 200))
        if not g1(c, c2, Phi): continue
        cnt = 0
        for z in range(W):
            c3 = (f, z)
            if g1(c, c3, Phi) and g1(c2, c3, Phi) and not is_sidon(pts([c, c2, c3])): cnt += 1
        max_d = max(max_d, cnt)
print("Lemma 3(b): good pairs tested", pairs_b, "non-Sidon:", viol_b)
print("Lemma 3(d): max number of c'' per (c,c',class), W=3000:", max_d, "(bound 1296)")

# Test 3: Lemma 5, i = 1, o = 3: one candidate carries at most 48N decorated solutions, for every u != 0.
worst = 0.0
for trial in range(40):
    N = random.choice([4, 6, 8])
    A = rand_sidon(2*N, 30*N*N)
    L = 2*max(A) + 50
    d = random.randint(1, 2*N); z = random.randrange(40)
    cnt = {}
    for q in (z, z+d):
        x = L + q
        for a, b, c in itertools.product(A, repeat=3):
            # new coordinate in place 1,2,3,4 ; conditions x1!=x2, x3!=x4
            for place in range(4):
                xs = [a, b, c]; xs.insert(place, x)
                if xs[0] == xs[1] or xs[2] == xs[3]: continue
                u = xs[0]-xs[1]-xs[2]+xs[3]
                if u != 0: cnt[u] = cnt.get(u, 0) + 1
    worst = max(worst, max(cnt.values())/(48*N))
print("Lemma 5 i=1,o=3: max over u of (solutions carried by one candidate)/(48N) =", round(worst, 3))

# Test 4: constants of section 5 and section 7 (alpha, theta cancel).
e2 = math.e**2
print("item 6: 32.8*1.02 =", 32.8*1.02, "<= 34 ; need C1*alpha*theta >=", 680*e2)
print("item 8: 64*1.02 =", 64*1.02, "<= 66 ; need C1*alpha*theta >=", 500*6e4*66*e2, "have 2e10")
print("(e/4) = exp(", math.log(math.e/4), ")")
print("(iv): 1/(1-2^-1.15) =", 1/(1-2**-1.15), " 2^1.2 =", 2**1.2)
print("(iii): (1.01/8)*(4/3) =", 1.01/8*4/3)
print("1+8*theta =", 1+8/60)
# t <= D0/2 and D >= D0/5 for D = floor(D0/4), D^-alpha <= 1/2: check a range of D0
bad = [D0 for D0 in [x/10 for x in range(200, 100000)] if not (1.5*math.floor(D0/4)+1 <= D0/2 and math.floor(D0/4) >= D0/5)]
print("D0 in [20,10^4): violations of t<=D0/2 or D>=D0/5:", len(bad))
