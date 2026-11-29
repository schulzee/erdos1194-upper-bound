# Referee end-to-end test of the construction (written by an AI referee agent from the text of an earlier
# write-up of the argument; no code of the author agent is used).
# Numbering: the printed labels follow that earlier write-up. Its "Lemma 2(b)" is Lemma 3(b) of
# paper/erdos1194_upper_bound.md, its "Lemma 3(b)" is Lemma 4(b), and its exponents N^1.5, N^1.4 are
# N^1.2, N^1.15 in the paper (theta = 1/60 in place of 1/20). The program logic is not changed.
# Requirements: numpy, and the SAT solver `cadical` on the PATH.
# Usage: python3 e2e.py N0 STAGES c D0 SEED [TAG] [FFTMAX]   (writes e2e_TAG.txt and A_TAG_<stage>.txt
# into the current directory)
# Stage j:  N = 2^j N0,  P = ceil(c N^3 / ln N),  A = A_{j-1},  I = [1,2N] \ D(A),  W = P - 2N,
#   thinning: every candidate (d,z), d in I, z in [0,W), is kept with probability D0/W,
#   H' = minimal bad sets inside the kept candidates (sizes 2,3,4), built explicitly,
#   black-box substitute: SAT solver (cadical) finds one kept candidate per class with no edge of H',
#   B = points of the chosen candidates,  A_j = A_{j-1} u (L + B),  L = 0 (j = 0), 2P + 1 (j >= 1).
# All verifications are exact (integers) and do not use H'.
import sys, math, subprocess, os, time, itertools
import numpy as np

def sidon_check(X):
    X = np.asarray(sorted(X), dtype=np.int64)
    d = (X[:, None] - X[None, :])[np.triu_indices(len(X), 1)]
    d = np.abs(d)
    return len(np.unique(d)) == len(d)

def diffs_pos(X):
    X = np.asarray(sorted(X), dtype=np.int64)
    d = (X[None, :] - X[:, None])[np.triu_indices(len(X), 1)]
    return d  # positive, one per unordered pair

def r_exact_fft(X, extra_u=()):
    """max over u != 0 of r_X(u) = #{(d,d') in D(X)^2 : d - d' = u}; exact by FFT on the indicator multiset of D(X).
    Works for any finite X (multiplicities of differences are counted, as in the definition by quadruples)."""
    dp = diffs_pos(X)
    M = int(dp.max())
    n = 1 << int(4 * M + 4).bit_length()
    f = np.zeros(n, dtype=np.float64)
    np.add.at(f, dp + M, 1.0)
    np.add.at(f, -dp + M, 1.0)
    F = np.fft.rfft(f)
    del f
    F = (F * np.conj(F))
    r = np.fft.irfft(F, n=n)
    del F
    r = np.rint(r).astype(np.int64)
    r[0] = 0
    half = n // 2
    u = int(np.argmax(r))
    val = int(r[u])
    if u > half:
        u = u - n
    return val, abs(u), r

def r_at(Dsorted, us):
    out = []
    for u in us:
        idx = np.searchsorted(Dsorted, Dsorted + u)
        idx[idx >= len(Dsorted)] = len(Dsorted) - 1
        out.append(int(np.count_nonzero(Dsorted[idx] == Dsorted + u)))
    return out

def stage(j, N, P, A, D0, rng, log, cadical_time=900, max_resample=50, need_b=False):
    A = sorted(A)
    Aarr = np.asarray(A, dtype=np.int64)
    dA = diffs_pos(A) if len(A) > 1 else np.zeros(0, dtype=np.int64)
    DAset = np.unique(dA)
    I = np.setdiff1d(np.arange(1, 2 * N + 1, dtype=np.int64), DAset)
    n = len(I)
    W = P - 2 * N
    Phi = np.unique(np.concatenate([DAset, -DAset, np.arange(-2 * N, 2 * N + 1, dtype=np.int64)]))
    def inPhi(x):
        idx = np.searchsorted(Phi, x)
        idx[idx >= len(Phi)] = len(Phi) - 1
        return Phi[idx] == x
    log(f"stage {j}: N={N} P={P} |A|={len(A)} n=|I|={n} W={W} |Phi0|={len(Phi)}  rho=(4n|Phi0|+8n^3)/P={(4*n*len(Phi)+8*n**3)/P:.2f}")
    # ---- thinning (resample until Lemma 3(b) holds: no two kept candidates with a common point)
    for attempt in range(max_resample):
        cls, zs = [], []
        for a in range(n):
            kk = rng.binomial(W, D0 / W)
            z = rng.choice(W, size=kk, replace=False) if kk else np.zeros(0, dtype=np.int64)
            cls.append(np.full(kk, a)); zs.append(np.sort(z))
        cls = np.concatenate(cls); zs = np.concatenate(zs).astype(np.int64)
        m = len(cls)
        d = I[cls]
        pts = np.stack([zs, zs + d], axis=1)          # m x 2
        flat = pts.reshape(-1)
        shared = len(flat) - len(np.unique(flat))
        counts = np.bincount(cls, minlength=n)
        if (shared == 0 or not need_b) and counts.min() >= 1:
            break
    log(f"  thinning: attempts={attempt+1}  kept={m}  class sizes min/mean/max={counts.min()}/{counts.mean():.1f}/{counts.max()}  point coincidences among kept={shared}")
    # ---- 2-edges by definition of (g1)
    diffclass = cls[:, None] != cls[None, :]
    E2 = np.zeros((m, m), dtype=bool)
    for ia in range(2):
        for ib in range(2):
            dm = pts[:, ia][:, None] - pts[:, ib][None, :]
            E2 |= inPhi(dm.reshape(-1)).reshape(m, m)
    E2 &= diffclass
    assert (E2 == E2.T).all()
    deg2 = E2.sum(1)
    # local degree (kept neighbours in one class) and common 2-degree
    onehot = np.zeros((m, n), dtype=np.int32); onehot[np.arange(m), cls] = 1
    local = (E2.astype(np.int32) @ onehot).max()
    E2f = E2.astype(np.float32)
    common = (E2f @ E2f); np.fill_diagonal(common, 0)
    common_max = int(common.max()); del common
    # ---- Sidon relations among kept points: equal sums of pairs (i <= j)
    npts = 2 * m
    iu, ju = np.triu_indices(npts)
    s = flat[iu] + flat[ju]
    order = np.argsort(s, kind="stable")
    s = s[order]; iu = iu[order].astype(np.int32); ju = ju[order].astype(np.int32)
    rel = []
    t = 1
    while True:
        eq = s[t:] == s[:-t]
        if not eq.any():
            break
        k = np.nonzero(eq)[0]
        rel.append(np.stack([iu[k], ju[k], iu[k + t], ju[k + t]], axis=1))
        t += 1
    del s, iu, ju, order
    rel = np.concatenate(rel) if rel else np.zeros((0, 4), dtype=np.int32)
    # distinct points required: {x1,x4} != {x2,x3} is automatic (different index pairs with distinct values); kept points may coincide only if shared>0
    own = np.sort(rel // 2, axis=1)                  # owners (candidates)
    nun = 1 + (own[:, 1:] != own[:, :-1]).sum(1)
    log(f"  relations x1+x4=x2+x3 among kept points: {len(rel)}  by number of owners 1/2/3/4: {[int((nun==q).sum()) for q in (1,2,3,4)]}")
    # owners of the same class (distinct candidates) can never be chosen together: such relations are irrelevant
    def distinct_classes(o):
        c = np.sort(cls[o], axis=1)
        distinct_cand = 1 + (o[:, 1:] != o[:, :-1]).sum(1)
        distinct_cls = 1 + (c[:, 1:] != c[:, :-1]).sum(1)
        return distinct_cand == distinct_cls
    ok = distinct_classes(own)
    own = own[ok]; nun = nun[ok]
    # Lemma 2(b) check: a relation with exactly 2 owners (distinct classes) must be a Phi0-hit
    o2 = own[nun == 2]
    viol2b = 0
    if len(o2):
        a_ = o2[:, 0]; b_ = o2[:, 3]
        viol2b = int((~E2[a_, b_]).sum())
    assert (nun != 1).all() or shared > 0
    # 3-edges
    o3 = own[nun == 3]
    T3 = set()
    if len(o3):
        u3 = np.unique(np.stack([o3.min(1), np.median(o3, axis=1).astype(o3.dtype), o3.max(1)], axis=1), axis=0)
        # median of 4 sorted values with 3 distinct: the repeated one may be any; recompute properly
        u3 = np.array([sorted(set(r)) for r in o3.tolist()], dtype=np.int64)
        u3 = np.unique(u3, axis=0)
        good = ~(E2[u3[:, 0], u3[:, 1]] | E2[u3[:, 0], u3[:, 2]] | E2[u3[:, 1], u3[:, 2]])
        u3 = u3[good]
        T3 = set(map(tuple, u3.tolist()))
    deg3 = np.zeros(m, dtype=np.int64); cod3 = {}
    for tpl in T3:
        for x in tpl: deg3[x] += 1
        for pr in itertools.combinations(tpl, 2): cod3[pr] = cod3.get(pr, 0) + 1
    # 4-edges
    o4 = own[nun == 4]
    T4 = set()
    if len(o4):
        u4 = np.unique(o4, axis=0)
        good = np.ones(len(u4), dtype=bool)
        for x, y in itertools.combinations(range(4), 2):
            good &= ~E2[u4[:, x], u4[:, y]]
        u4 = u4[good]
        for row in u4.tolist():
            if any(tuple(row[:q] + row[q + 1:]) in T3 for q in range(4)):
                continue
            T4.add(tuple(row))
    deg4 = np.zeros(m, dtype=np.int64); cod42 = {}; cod43 = {}
    for tpl in T4:
        for x in tpl: deg4[x] += 1
        for pr in itertools.combinations(tpl, 2): cod42[pr] = cod42.get(pr, 0) + 1
        for pr in itertools.combinations(tpl, 3): cod43[pr] = cod43.get(pr, 0) + 1
    Dm = counts.mean()
    fm = math.log(Dm) - deg2.mean() / (2 * Dm) - deg3.mean() / (3 * Dm**2) - deg4.mean() / (4 * Dm**3)
    log(f"  H': 2-edges={int(E2.sum())//2} Delta2={int(deg2.max())} (mean {deg2.mean():.1f}; D0*4n|Phi0|/W={D0*4*n*len(Phi)/W:.1f})  local degree max={int(local)}  common 2-degree max={common_max}")
    log(f"      3-edges={len(T3)} Delta3={int(deg3.max()) if m else 0} Delta_(3,2)={max(cod3.values(), default=0)}   4-edges={len(T4)} Delta4={int(deg4.max())} (mean {deg4.mean():.1f}; 8n^3D0^3/W={8*n**3*D0**3/W:.1f}) Delta_(4,2)={max(cod42.values(), default=0)} Delta_(4,3)={max(cod43.values(), default=0)}")
    log(f"      relations with 2 owners that are NOT Phi0-hits (Lemma 2(b) says 0): {viol2b};  first-moment exponent ln D - d2/2D - d3/3D^2 - d4/4D^3 = {fm:+.2f}")
    # ---- SAT
    cnf = f"stage_{os.getpid()}_{j}.cnf"
    with open(cnf, "w") as f:
        e2i, e2j = np.nonzero(np.triu(E2, 1))
        ncl = n + len(e2i) + len(T3) + len(T4)
        f.write(f"p cnf {m} {ncl}\n")
        start = np.concatenate([[0], np.cumsum(counts)])
        for a in range(n):
            f.write(" ".join(str(x + 1) for x in range(start[a], start[a + 1])) + " 0\n")
        f.write("".join(f"-{x+1} -{y+1} 0\n" for x, y in zip(e2i.tolist(), e2j.tolist())))
        f.write("".join(f"-{x+1} -{y+1} -{z+1} 0\n" for x, y, z in T3))
        f.write("".join(f"-{x+1} -{y+1} -{z+1} -{w+1} 0\n" for x, y, z, w in T4))
    t0 = time.time()
    out = subprocess.run(["cadical", "-q", "-t", str(cadical_time), cnf], capture_output=True, text=True).stdout
    os.remove(cnf)
    status = [l for l in out.splitlines() if l.startswith("s ")]
    log(f"  cadical: {status} in {time.time()-t0:.1f}s  (vars {m}, clauses {ncl})")
    if not status or "s SATISFIABLE" not in status[0]:
        return None
    lits = [int(x) for l in out.splitlines() if l.startswith("v ") for x in l[2:].split()]
    true = np.array(sorted(x - 1 for x in lits if x > 0), dtype=np.int64)
    # one candidate per class (the first true one; any subset of a conflict-free set is conflict-free)
    chosen = {}
    for x in true.tolist():
        chosen.setdefault(int(cls[x]), x)
    assert len(chosen) == n
    S = np.array([chosen[a] for a in range(n)])
    B = np.sort(pts[S].reshape(-1))
    Q = np.unique(flat)
    info = dict(I=I, n=n, W=W, m=m, Q=Q, shared=shared)
    return B, info

def verify_stage(j, N, P, A, B, L, I, log):
    """Exact, independent verification of (S1)-(S3) and of (R1), (R2), (R4), (R5)."""
    A = np.asarray(sorted(A), dtype=np.int64); B = np.asarray(sorted(B), dtype=np.int64)
    okS1 = len(np.unique(B)) == 2 * len(I) and B.min() >= 0 and B.max() < P and sidon_check(B)
    dB = diffs_pos(B)
    okS2 = np.array_equal(np.sort(dB[dB <= 2 * N]), np.sort(I))
    dA = diffs_pos(A) if len(A) > 1 else np.zeros(0, dtype=np.int64)
    okS3 = len(np.intersect1d(dB, dA)) == 0
    Anew = np.concatenate([A, L + B])
    dN = diffs_pos(Anew)
    uniq = np.unique(dN)
    okR1 = len(uniq) == len(dN) and len(Anew) <= 4 * N        # Sidon, |A_j| <= 2 N_{j+1} = 4 N_j
    okR2 = np.isin(np.arange(1, 2 * N + 1), uniq).all()       # [1, N_{j+1}] in D(A_j)
    okR4 = Anew.max() <= 3 * P
    newd = np.setdiff1d(uniq, dA)
    okR5 = (j == 0) or newd.min() > N
    log(f"  verify: S1={okS1} S2={okS2} S3={okS3} R1(Sidon,|A_j|={len(Anew)}<=4N)={okR1} R2={okR2} R4(max={int(Anew.max())}<=3P)={okR4} R5={okR5}")
    return bool(okS1 and okS2 and okS3 and okR1 and okR2 and okR4 and okR5), Anew

def a_n_table(A, nmax):
    """a_n = larger element of the unique pair with difference n, for n <= nmax."""
    A = np.asarray(sorted(A), dtype=np.int64)
    out = {}
    X = A[None, :] - A[:, None]   # X[i,k] = A[k]-A[i]
    ii, kk = np.nonzero((X >= 1) & (X <= nmax))
    for i, k_ in zip(ii.tolist(), kk.tolist()):
        nn = int(X[i, k_]); assert nn not in out
        out[nn] = int(A[k_])
    return out

def main():
    N0 = int(sys.argv[1]); J = int(sys.argv[2]); c = float(sys.argv[3]); D0 = float(sys.argv[4]); seed = int(sys.argv[5])
    tag = sys.argv[6] if len(sys.argv) > 6 else f"N{N0}_c{c:g}_D{D0:g}_s{seed}"
    fftmax = float(sys.argv[7]) if len(sys.argv) > 7 else 6e8
    rng = np.random.default_rng(seed)
    lf = open(f"e2e_{tag}.txt", "w")
    def log(sx):
        print(sx, flush=True); lf.write(sx + "\n"); lf.flush()
    log(f"e2e: N0={N0} stages={J} c={c} D0={D0} seed={seed}   (P_j = ceil(c N^3/ln N), offset +1 at the end)")
    A = []
    for j in range(J):
        N = N0 * 2**j
        P = math.ceil(c * N**3 / math.log(N))
        if j >= 1:
            assert max(A) < P, "M_{j-1} < P_j fails"
        res = None
        for trial in range(5):
            res = stage(j, N, P, A, D0, rng, log)
            if res is not None:
                break
            log("  no transversal found in this thinned system; new thinning")
        if res is None:
            log("STOP: black-box substitute failed"); break
        B, info = res
        L = 0 if j == 0 else 2 * P + 1
        ok, Anew = verify_stage(j, N, P, A, B, L, info["I"], log)
        if not ok:
            log("VERIFICATION FAILED"); break
        # ---- invariant
        Aold = np.asarray(sorted(A), dtype=np.int64)
        dn = diffs_pos(Anew); Dfull = np.sort(np.concatenate([dn, -dn]))
        span = 4 * int(Anew.max())
        small = list(range(1, 4 * N + 1))
        r_small = r_at(Dfull, small)
        msg = f"  invariant r_A(u): max over 1<=u<=4N: {max(r_small)} at u={small[int(np.argmax(r_small))]}"
        if span <= fftmax:
            val, u, r = r_exact_fft(Anew)
            del r
            msg += f";  EXACT max over all u!=0: {val} at |u|={u} ({'in' if np.isin(u, dn) else 'not in'} D(A_j))"
            exact = val
        else:
            # sample: differences of A_j of small size and random elements of D - D
            cand = np.unique(np.concatenate([dn[dn <= 64 * N], rng.choice(dn, 300) - rng.choice(dn, 300)]))
            cand = cand[cand != 0]
            rs = r_at(Dfull, cand.tolist())
            msg += f";  sampled ({len(cand)} values u: small differences of A_j and random D-D) max: {max(rs)} at u={int(cand[int(np.argmax(rs))])} (lower bound for the true max)"
            exact = None
        best = max(max(r_small), exact or 0, 0 if span <= fftmax else max(rs))
        msg += f"   | max/N={best/N:.1f} max/(N ln N)={best/(N*math.log(N)):.2f}  N^1.5={N**1.5:.0f} N^1.4={N**1.4:.0f}"
        log(msg)
        # ---- superset quantity of Lemma 5: Y(u) = r_{A u (L+Q)}(u) - r_A(u)
        Xs = np.unique(np.concatenate([Aold, L + info["Q"]]))
        if 4 * int(Xs.max()) <= fftmax:
            _, _, rQ = r_exact_fft(Xs)
            if len(Aold) > 1:
                _, _, rA = r_exact_fft(Aold)
                nn = len(rQ)
                # align: both arrays are indexed by u mod length; lengths differ, so compare via positive u
                ymax = 0; yu = 0
                up = min(len(rA) // 2, nn // 2)
                y = rQ[:nn // 2].copy(); y[:up] -= rA[:up]
                yu = int(np.argmax(y[1:])) + 1; ymax = int(y[yu])
                del rA
            else:
                yu = int(np.argmax(rQ[1:len(rQ) // 2])) + 1; ymax = int(rQ[yu])
            del rQ
            q4 = len(info['Q'])**4 * 2 / (3 * info['W'])
            log(f"  Lemma 5 superset: |Q|={len(info['Q'])}  max_u Y(u) = {ymax} at u={yu};  generic term (2/3)|Q|^4/W = {q4:.0f}  ratio={ymax/q4:.2f}   (N^1.4={N**1.4:.0f})")
        # ---- a_n
        tab = a_n_table(Anew, 2 * N)
        lo = 2 if j == 0 else N + 1
        worst = max(((tab[x] + 1) * math.log(x) / x**3, x) for x in range(lo, 2 * N + 1))
        log(f"  a_n (with the final shift +1): max over n in [{lo},{2*N}] of a_n ln n / n^3 = {worst[0]:.2f} at n={worst[1]};  max A_j = {int(Anew.max())} = {Anew.max()*math.log(2*N)/(2*N)**3:.2f} * (2N)^3/ln(2N)")
        A = Anew.tolist()
        np.savetxt(f"A_{tag}_{j}.txt", np.asarray(sorted(A), dtype=np.int64), fmt="%d")
    # final global check of everything, from the saved set only
    A = np.asarray(sorted(A), dtype=np.int64)
    d = diffs_pos(A)
    Ntop = N0 * 2**(j + 1) if res is not None else N0 * 2**j
    okS = len(np.unique(d)) == len(d)
    okC = np.isin(np.arange(1, Ntop + 1), d).all()
    log(f"FINAL: |A|={len(A)} max A={int(A.max())} Sidon(all differences distinct)={okS} [1,{Ntop}] covered={okC}")

if __name__ == "__main__":
    main()
