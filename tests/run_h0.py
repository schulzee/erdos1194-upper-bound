# Driver for h0_brute: random instances (A random Sidon set in [0,P), I random subset of [1,2N] \ D(A)).
# Usage: python3 run_h0.py [quick]    (quick: 3 + 2 instances in place of 8 + 4)
import os, random, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))

def sidon_random(k, P, rng):
    A, D = [], set()
    tries = 0
    while len(A) < k and tries < 100000:
        tries += 1
        x = rng.randrange(P)
        if x in A:
            continue
        nd = [x - a for a in A]
        if any(d in D or -d in D for d in nd) or len(set(abs(d) for d in nd)) < len(nd):
            continue
        for d in nd:
            D.add(d); D.add(-d)
        A.append(x)
    return sorted(A)

def run(N, P, k, nmax, seed, check5=0):
    rng = random.Random(seed)
    A = sidon_random(k, P, rng)
    DA = {a - b for a in A for b in A if a != b}
    I = [d for d in range(1, 2 * N + 1) if d not in DA]
    if nmax and len(I) > nmax:
        I = sorted(rng.sample(I, nmax))
    inp = f"{N} {P} {len(A)} {' '.join(map(str, A))} {len(I)} {' '.join(map(str, I))} {check5}\n"
    out = subprocess.run([os.path.join(HERE, "h0_brute")], input=inp, capture_output=True, text=True).stdout
    print(f"--- seed {seed}  A={A}  I={I}")
    print(out, flush=True)

if __name__ == "__main__":
    quick = len(sys.argv) > 1 and sys.argv[1] == "quick"
    full4 = [(4, 48, 0, 0, 1), (4, 48, 4, 0, 2), (4, 60, 6, 0, 3), (5, 50, 5, 6, 4), (6, 62, 8, 6, 5),
             (8, 56, 10, 6, 6), (6, 40, 7, 0, 7), (10, 60, 12, 6, 8)]
    for args in (full4[:3] if quick else full4):
        run(*args)
    # minimal bad 5-sets: smaller instances, full check
    full5 = [(3, 30, 0, 0, 11), (3, 34, 3, 0, 12), (4, 30, 4, 5, 13), (5, 34, 5, 5, 14)]
    for args in (full5[:2] if quick else full5):
        run(*args, check5=1)
