# Independent check of a saved finite set A_j (one integer per line), in pure Python (no numpy).
# It verifies, from the file only:
#   (1) all positive differences of the set are distinct (Sidon property);
#   (2) every integer in [1, TOP] is a difference, where TOP is the largest such number;
#   (3) it prints max over 2 <= n <= TOP of a_n * ln(n) / n^3, with a_n = (larger element of the pair) + 1
#       (the paper shifts the set by +1 at the end, so that it lies in the positive integers).
# Usage: python3 verify_set.py FILE
# This program was written for this repository (it is not one of the referee programs). Nothing here is a proof.
import math, sys

def main():
    A = sorted(int(x) for x in open(sys.argv[1]).read().split())
    assert len(set(A)) == len(A) and A[0] >= 0
    larger = {}
    sidon = True
    for i, a in enumerate(A):
        for b in A[:i]:
            d = a - b
            if d in larger:
                sidon = False
            larger[d] = a
    top = 0
    while top + 1 in larger:
        top += 1
    worst = max((larger[n] + 1) * math.log(n) / n**3 for n in range(2, top + 1))
    print(f"{sys.argv[1]}: |A|={len(A)} max A={A[-1]} Sidon={sidon} covered=[1,{top}] "
          f"max_(2<=n<={top}) a_n ln n / n^3 = {worst:.2f}  "
          f"max over the upper half ({top // 2 + 1}..{top}): "
          f"{max((larger[n] + 1) * math.log(n) / n**3 for n in range(top // 2 + 1, top + 1)):.2f}")
    sys.exit(0 if sidon else 1)

if __name__ == "__main__":
    main()
