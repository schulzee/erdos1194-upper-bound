# Sparse-regime checks: (1) exact degrees of sampled candidates in the full H0 (h0_fixed);
# (2) minimal bad 5-sets in random induced subsystems (h0_brute with subsampling).
# Usage: python3 run_h0b.py [quick]    (quick: the first instance of each of the two lists)
import os, random, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
QUICK = len(sys.argv) > 1 and sys.argv[1] == "quick"
from run_h0 import sidon_random
def inst(N, P, k, nmax, seed):
    rng = random.Random(seed)
    A = sidon_random(k, P, rng)
    DA = {a - b for a in A for b in A if a != b}
    I = [d for d in range(1, 2 * N + 1) if d not in DA]
    if nmax and len(I) > nmax: I = sorted(rng.sample(I, nmax))
    return A, I
for (N, P, k, nmax, seed) in [(4, 400, 0, 0, 21), (4, 400, 6, 0, 22), (6, 300, 10, 8, 23), (8, 600, 12, 6, 24), (5, 250, 8, 0, 25)][:1 if QUICK else None]:
    A, I = inst(N, P, k, nmax, seed)
    inp = f"{N} {P} {len(A)} {' '.join(map(str, A))} {len(I)} {' '.join(map(str, I))} 3 {seed}\n"
    print(f"--- fixed-candidate, seed {seed} A={A} I={I}")
    print(subprocess.run([os.path.join(HERE, "h0_fixed")], input=inp, capture_output=True, text=True).stdout, flush=True)
for (N, P, k, nmax, seed, q) in [(4, 3000, 5, 0, 31, 0.006), (6, 20000, 8, 0, 32, 0.0008), (5, 1000, 0, 0, 33, 0.015), (8, 60000, 12, 0, 34, 0.0002)][:1 if QUICK else None]:
    A, I = inst(N, P, k, nmax, seed)
    inp = f"{N} {P} {len(A)} {' '.join(map(str, A))} {len(I)} {' '.join(map(str, I))} 1 {q} {seed}\n"
    print(f"--- subsample 5-set check, seed {seed} A={A} I={I}")
    print(subprocess.run([os.path.join(HERE, "h0_brute")], input=inp, capture_output=True, text=True).stdout, flush=True)
