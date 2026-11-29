# Referee simulation of the round of the paper, Appendix A, section A.5 (independent of stt_sim.c).
# Written by an AI referee agent. Nothing here is a proof.
# Tests: (1) deterministic lemmas R0(a),(c), per-row inequality behind (A6.2), invariants J1,J2;
#        (2) expectation identities of A.6.1, A.6.3-A.6.4, A.6.8 at a fixed state, by Monte Carlo.
# The printed label "(6.2)" is equation (A6.2) of the paper.
# Requirement: numpy.  Usage: python3 ref_sim.py SEED K [n lam0 [d2 d3 d4 [EPS_ADV [N_ADV]]]]
#   K = number of Monte Carlo samples; n classes with lam0 candidates each; d2, d3, d4 = target numbers of
#   conflicts of size 2, 3, 4 for each candidate; N_ADV rounds with eps = EPS_ADV between the two measurements.
import numpy as np, sys
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
n, lam0 = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (50, 24)
d2t, d3t, d4t = (int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])) if len(sys.argv) > 7 else (7, 86, 1380)
EPS_ADV = float(sys.argv[8]) if len(sys.argv) > 8 else 0.04
N_ADV = int(sys.argv[9]) if len(sys.argv) > 9 else 8
K = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
NC = n * lam0
cls = np.arange(NC) // lam0
def rand_conf(j, m):
    r = rng.integers(0, NC, size=(m, j)); r.sort(axis=1)
    ok = np.ones(m, bool); c = cls[r]
    for a in range(j):
        for b in range(a + 1, j): ok &= c[:, a] != c[:, b]
    return np.unique(r[ok], axis=0)
conf = {2: rand_conf(2, NC * d2t // 2), 3: rand_conf(3, NC * d3t // 3), 4: rand_conf(4, NC * d4t // 4)}
status = np.zeros(NC, np.int8)        # 0 listed, 1 in M, 2 removed
def residues(status):
    """live conflicts grouped by residue size; rows padded; returns dict r -> array (rows, r)"""
    out = {2: [], 3: [], 4: []}
    for j, R in conf.items():
        st = status[R]
        live = ~(st == 2).any(axis=1)
        R, st = R[live], st[live]
        r = (st == 0).sum(axis=1)
        assert not (r == 0).any(), "J1 violated"
        assert not (r == 1).any(), "J2 violated"
        for rr in (2, 3, 4):
            if rr > j: continue
            sel = r == rr
            if sel.any():
                Rs, ss = R[sel], st[sel]
                order = np.argsort(ss != 0, axis=1, kind="stable")   # listed first
                out[rr].append(np.take_along_axis(Rs, order, axis=1)[:, :rr])
    return {rr: (np.concatenate(v) if v else np.zeros((0, rr), int)) for rr, v in out.items()}
class State:
    def __init__(self, status):
        self.status = status
        self.res = residues(status)
        self.listed = status == 0
        self.U = np.unique(cls[self.listed])
        cnt = np.bincount(cls[self.listed], minlength=n)
        self.lam = int(cnt[self.U][0]) if len(self.U) else 1; assert (cnt[self.U] == self.lam).all()
        self.d = {j: np.bincount(self.res[j].ravel(), minlength=NC) for j in (2, 3, 4)}
        lam = self.lam
        self.w = self.d[2] / lam + 2 * self.d[3] / lam**2 + 3 * self.d[4] / lam**3
        self.omega = self.w[self.listed].max() if self.listed.any() else 0.0
        pr = np.unique(np.sort(self.res[2], axis=1), axis=0)          # distinct partner pairs
        self.pairs = pr
        self.pkeys = pr[:, 0] * NC + pr[:, 1]
        self.nP = np.bincount(pr.ravel(), minlength=NC)
def inP(S, a, b):
    lo, hi = np.minimum(a, b), np.maximum(a, b)
    return np.isin(lo * NC + hi, S.pkeys)
def one_round(S, eps, want_new=False, stats=None):
    lam = S.lam; p = eps / lam; kappa = eps * S.omega
    rho = kappa - p * S.nP
    assert (rho[S.listed] >= -1e-12).all()
    Sel = (rng.random(NC) < p) & S.listed
    Z = (rng.random(NC) < rho) & S.listed
    blocked = np.zeros(NC, bool)
    for j in (2, 3, 4):
        R = S.res[j]; sr = Sel[R]
        tot = sr.sum(axis=1)
        for a in range(j):
            hit = (tot - sr[:, a]) == j - 1
            blocked[R[hit, a]] = True
    killed = (blocked | Z) & S.listed
    nf = np.bincount(cls[Sel], minlength=n)
    nblk = np.bincount(cls[Sel & blocked], minlength=n)
    clean = (nf == 1) & (nblk == 0)
    Mnew = Sel & clean[cls]
    bad = killed | clean[cls]
    bsel = np.bincount(S.pairs[:, 0], weights=Sel[S.pairs[:, 1]], minlength=NC) + \
           np.bincount(S.pairs[:, 1], weights=Sel[S.pairs[:, 0]], minlength=NC)
    out = {"killed_per_class": np.bincount(cls[killed], minlength=n),
           "Y1": np.bincount(cls, weights=Z + bsel * S.listed, minlength=n)}
    X, Yzb, Yu, S1, S2 = {}, {}, {}, {}, {}
    viol = 0
    for j in (2, 3, 4):
        R = S.res[j]
        X[j] = np.zeros(NC); Yzb[j] = np.zeros(NC); Yu[j] = np.zeros(NC); S1[j] = np.zeros(NC); S2[j] = np.zeros(NC)
        if len(R) == 0: continue
        badr = bad[R]; Zr = Z[R].astype(int); br = bsel[R]; ur = nf[cls[R]]; er = clean[cls[R]].astype(int); sr = Sel[R].astype(int)
        for a in range(j):
            c = R[:, a]
            others = [b for b in range(j) if b != a]
            ind = badr[:, others].any(axis=1)
            zc = Zr[:, others].sum(axis=1)
            bc = np.zeros(len(R))
            for b in others:
                bc += br[:, b] - (inP(S, c, R[:, b]) & Sel[c])
            uc = ur[:, others].sum(axis=1); ue = er[:, others].sum(axis=1)
            m = zc + bc + ue; mo = zc + bc + uc
            viol += int((ind < np.minimum(1, m)).sum())                    # m >= 1 must imply "destroyed"
            viol += int((ind < m - mo * (mo - 1) / 2).sum())               # row form of (6.2)
            X[j] += np.bincount(c, weights=ind, minlength=NC)
            Yzb[j] += np.bincount(c, weights=zc + bc, minlength=NC)
            Yu[j] += np.bincount(c, weights=uc, minlength=NC)
            so = sr[:, others].sum(axis=1)
            S1[j] += np.bincount(c, weights=so, minlength=NC)
            S2[j] += np.bincount(c, weights=so * (so - 1) / 2, minlength=NC)
    out.update(X=X, Yzb=Yzb, Yu=Yu, S1=S1, S2=S2, viol=viol)
    if want_new:
        st = S.status.copy()
        st[Mnew] = 1
        cleanclass = clean[cls]
        st[S.listed & cleanclass & ~Mnew] = 2
        st[S.listed & ~cleanclass & killed] = 2
        surv = (st == 0)
        cnt = np.bincount(cls[surv], minlength=n)
        Unew = np.unique(cls[surv | ((st == 2) & S.listed & ~cleanclass)])
        Unew = np.array([f for f in S.U if not clean[f]])
        theta = kappa + 0.01 * eps
        lam_target = int(np.ceil(lam * (1 - theta)))
        lam_new = min(lam_target, int(cnt[Unew].min())) if len(Unew) else 0
        out["list_fail"] = len(Unew) > 0 and cnt[Unew].min() < lam_target
        out["min_surv"] = int(cnt[Unew].min()) if len(Unew) else 0
        for f in Unew:                                                    # trim to exactly lam_new
            idx = np.flatnonzero(surv & (cls == f))
            if len(idx) > lam_new: st[rng.choice(idx, len(idx) - lam_new, replace=False)] = 2
        out["status"] = st
    return out
def check_R0(S, o, Snew):
    """Lemma R0(c): d'_j(c) <= d_j(c) - X_j(c) + S1_{j+1}(c) + S2_{j+2}(c) for c listed in the new state"""
    L = Snew.listed; v = 0
    for j in (2, 3, 4):
        rhs = S.d[j] - o["X"][j]
        if j + 1 <= 4: rhs = rhs + o["S1"][j + 1]
        if j == 2: rhs = rhs + o["S2"][4]
        v += int((Snew.d[j][L] > rhs[L] + 1e-9).sum())
    return v
def mc(S, eps, K, label):
    lam = S.lam; p = eps / lam; kappa = eps * S.omega
    print(f"\n== {label}: lam={lam} |U|={len(S.U)} omega(max w)={S.omega:.4f} mean w={S.w[S.listed].mean():.4f} eps={eps} K={K}")
    print(f"   live residues: size2={len(S.res[2])} size3={len(S.res[3])} size4={len(S.res[4])}; |M|={(S.status==1).sum()}")
    acc = {}; acc2 = {}
    tot = {}
    def add(name, v):
        acc[name] = acc.get(name, 0) + v; acc2[name] = acc2.get(name, 0) + v * v
        tot.setdefault(name, []).append(float(v.sum()))
    viol = 0; r0v = 0; r0n = 0
    for it in range(K):
        o = one_round(S, eps, want_new=(it % 25 == 0))
        viol += o["viol"]
        if it % 25 == 0:
            Sn = State(o["status"]); r0v += check_R0(S, o, Sn); r0n += 1
        add("killed", o["killed_per_class"].astype(float)); add("Y1", o["Y1"])
        for j in (2, 3, 4):
            add(f"X{j}", o["X"][j]); add(f"Yzb{j}", o["Yzb"][j]); add(f"Yu{j}", o["Yu"][j]); add(f"S1_{j}", o["S1"][j])
    def report(name, exact, mask):
        mean = acc[name][mask] / K; var = acc2[name][mask] / K - mean**2
        se = np.sqrt(np.maximum(var, 1e-30) / K)
        ex = exact[mask]
        nz = var > 1e-12
        z = (mean[nz] - ex[nz]) / se[nz]
        t = np.array(tot[name]); tse = t.std(ddof=1) / np.sqrt(K)   # SE of the total from per-sample totals (all entries)
        full_exact = exact.sum() if name != "Y1" else ex.sum()
        zt = (t.mean() - full_exact) / tse
        print(f"   {name:7s} total: measured {t.mean():12.3f}  exact {full_exact:12.3f}  rel.dev {(t.mean()-full_exact)/max(full_exact,1e-9):+.5f}  z(total) {zt:+.2f} | "
              f"per-entry z: mean {z.mean():+.3f} sd {z.std():.3f} max|z| {np.abs(z).max():.2f} (n={int(nz.sum())})")
    L = S.listed; Um = np.zeros(n, bool); Um[S.U] = True
    report("Y1", np.full(n, kappa * lam), Um)
    mean_k = acc["killed"][Um] / K
    print(f"   killed per class: mean {mean_k.mean():.4f} (kappa*lam = {kappa*lam:.4f}); ratio {mean_k.mean()/(kappa*lam):.4f}")
    for j in (2, 3, 4):
        if len(S.res[j]) == 0: continue
        R = S.res[j]; corr = np.zeros(NC)
        for a in range(j):
            for b in range(j):
                if a != b: corr += np.bincount(R[:, a], weights=inP(S, R[:, a], R[:, b]), minlength=NC)
        report(f"Yu{j}", eps * (j - 1) * S.d[j].astype(float), L)
        report(f"Yzb{j}", kappa * (j - 1) * S.d[j] - p * corr, L)
        if j >= 3: report(f"S1_{j}", p * (j - 1) * S.d[j].astype(float), L)
        mx = acc[f"X{j}"][L].sum() / K; first = (j - 1) * (kappa + eps) * S.d[j][L].sum()
        print(f"   X{j}: sum of means {mx:.3f}; first order (j-1)(kappa+eps)*sum d_j = {first:.3f}; ratio {mx/first:.4f} (deficit = second order, about eps(1+omega) = {eps*(1+S.omega):.3f})")
    print(f"   violations of the row inequality behind (6.2): {viol};  violations of Lemma R0(c): {r0v} in {r0n} new states (J1, J2 asserted in each)")
S = State(status)
mc(S, 0.05, K, "initial state")
# advance some rounds with a larger eps, checking the deterministic lemmas each round
eps = EPS_ADV
for r in range(N_ADV):
    o = one_round(S, eps, want_new=True)
    Sn = State(o["status"])
    lam = S.lam
    pred = S.omega * (1 - eps)
    print(f"round {r}: lam {lam}->{Sn.lam} (min surv {o['min_surv']}, list fail {o['list_fail']}), |U| {len(S.U)}->{len(Sn.U)}, "
          f"mean w {S.w[S.listed].mean():.4f}->{Sn.w[Sn.listed].mean():.4f} (first order {S.w[S.listed].mean()*(1-eps):.4f}), max w {S.omega:.4f}->{Sn.omega:.4f}, "
          f"row viol {o['viol']}, R0(c) viol {check_R0(S, o, Sn)}")
    S = Sn
mc(S, 0.05, K, f"state after {N_ADV} rounds (M non-empty, residues of mixed origin)")
