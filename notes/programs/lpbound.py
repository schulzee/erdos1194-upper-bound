#!/usr/bin/env python3
"""Theorem A numerics. For an s-separated Sidon set with M marks whose differences contain [s,U) :
   M >= -2 * sum_{d=s}^{U-1} (1-d/U) cos(2 pi d theta)   for every real theta   (Fejer kernel test).
 With theta=1/U this is M >= 1 + 2 sum_{d=1}^{s-1} (1-d/U) cos(2 pi d/U).
 need(s,T) = max over U<=T and theta of the right side = a lower bound for the number of marks.
 Tmax(s,M) = largest T with ceil(need(s,T)) <= M  (an upper bound for T_M(s))."""
import math, sys
def need(s, T, grid=400):
    best = 0.0
    for U in range(s + 1, T + 1):
        for i in range(1, grid + 1):
            th = i / (grid * 2.0 * s)  # theta in (0, 1/(2s)]
            v = -2 * sum((1 - d / U) * math.cos(2 * math.pi * d * th) for d in range(s, U))
            if v > best: best = v
    return best
def tmax(s, M, cap):
    T = s + 1; last = s
    while T <= cap:
        if need(s, T, 120) > M + 1e-9: return last
        last = T; T += 1
    return None
if __name__ == "__main__":
    print("s  M=ceil(1.5s)  LP upper bound for T   | M=2s-2  LP bound")
    for s in range(3, 13):
        M = (3 * s + 1) // 2
        print(s, M, tmax(s, M, 30 * s), "|", 2 * s - 2, tmax(s, 2 * s - 2, 60 * s))
    print("closed form: M >= 2s-1 - s(s-1)/T - (2 pi^2/3) s(s-1)(2s-1)/T^2")
    for c in (1.25, 1.5, 1.75, 1.9):
        # largest K=T/s allowed by the closed form for large s:  2-c >= ... -> 2-c <= 1/K + (4 pi^2/3)/K^2
        a = 2 - c; K = (1 + math.sqrt(1 + 4 * a * 4 * math.pi ** 2 / 3)) / (2 * a)
        print("c=%.2f: T <= %.2f s (1+o(1))" % (c, K))
