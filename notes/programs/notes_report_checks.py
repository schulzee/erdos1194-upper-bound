# Checks of the corrections that were made after the referee report on the first draft
# of the notes ("notes report"). Every line of output ends with True if the check passes.
import math
from itertools import combinations

print("Note 3: counterexample to the form of Proposition 6.3 without the condition W >= N")
marks = sorted(1 + x + 134 * ((x * x) % 67) for x in range(67))
diffs = [b - a for a, b in combinations(marks, 2)]
print("  67 marks,", len(diffs), "positive differences, all distinct:", len(set(diffs)) == len(diffs) == 2211)
lower, upper = marks[:33], marks[33:]
labels = [u - c for c in lower for u in upper]
m, N = len(labels), max(labels) - min(labels)
print("  labels:", m, "distinct:", len(set(labels)) == m, "range", min(labels), max(labels), "N =", N,
      (m, min(labels), max(labels), N) == (1122, 384, 8757, 8373))
false_bound = m * m / (2 * N + m)
print("  false bound m^2/(2N+m) = %.4f; true number of lower endpoints h = %d; bound fails: %s"
      % (false_bound, len(lower), false_bound > len(lower)))
shared = len(set(upper))
print("  every two lower endpoints have", shared, "common upper endpoints (W = 1 < N):", shared == 34)

print("Corollary 3.2: constants")
b = 2 * (3 / 4) ** (2 / 3)
cL = b ** (-6 / 5)
print("  2(3/4)^(2/3) = %.6f; c_L = %.10f; 0.5479 < c_L < 0.548: %s" % (b, cL, 0.5479 < cL < 0.548))
print("  0.740^2 = %.4f is below c_L, and 0.548 is above c_L: %s" % (0.740 ** 2, 0.740 ** 2 < cL < 0.548))
ratios = [((k * (k - 1) // 2 + 1) / k ** (5 / 3), k) for k in range(2, 65)]
mx = max(ratios)
print("  max over 2<=k<=64 of (C(k,2)+1)/k^(5/3) = %.10f at k = %d; equal to 2017/1024 < 1.97: %s"
      % (mx[0], mx[1], mx[1] == 64 and abs(mx[0] - 2017 / 1024) < 1e-12 and mx[0] < 1.97))
val = 0.97 ** 1.5 - 3 / 16 * 0.97
print("  0.97^(3/2) - (3/16) 0.97 = %.4f > 3/4: %s" % (val, val > 0.75))
print("  1.97^(-3/5) = %.4f > 0.66 and 2^(-3/5) = %.4f < 0.66: %s"
      % (1.97 ** -0.6, 2 ** -0.6, 1.97 ** -0.6 > 0.66 > 2 ** -0.6))

print("Theorem 2.4: first stage")
q1, X0 = 3, 1
Q1 = 6 * q1 + X0 - 2
print("  Q_1 =", Q1, "< 6 q_1 =", 6 * q1, "; X_1 = 26 >= 3 q_1 (q_1 - 1) =", 3 * q1 * (q1 - 1), ":", Q1 < 6 * q1 and 26 >= 18)

print("Corollary 4.4: positive roots of 2 - c = 1/K + 4 pi^2 / (3 K^2)")
for c, Kc in ((1.5, 6.3), (1.75, 9.6), (1.9, 17.6)):
    e = 2 - c
    root = (1 + math.sqrt(1 + 16 * math.pi ** 2 * e / 3)) / (2 * e)
    print("  c = %.2f: root %.4f < %.1f: %s" % (c, root, Kc, root < Kc))

print("Corollary 4.6: c_0 = 2 (256/3)^(1/5) = %.6f < 4.87: %s" % (2 * (256 / 3) ** 0.2, 2 * (256 / 3) ** 0.2 < 4.87))

print("Theorem 8.4: exponents of the holes")
from fractions import Fraction as F
u = F(1) + F(5, 3) - F(19, 10)
seq = [u]
for _ in range(3):
    u = 2 * u - F(9, 10)
    seq.append(u)
print("  ", [str(x) for x in seq], seq == [F(23, 30), F(19, 30), F(11, 30), F(-1, 6)])
