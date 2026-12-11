#!/usr/bin/env python3
"""Minimal self-contained verifier for the order-6 proper Euler magic matrices.

Exact integer arithmetic only. No dependencies. Run:  python3 ORDER6_MINIMAL_VERIFIER.py

Definition (Muller, arXiv:2504.16260v2, Def. 1.1), 0-based indices:
  M is Euler magic with constant gamma != 0 when
      M M^t = gamma I,  sum_k M[k][k]^2 = gamma,  sum_k M[k][n-1-k]^2 = gamma
  and proper when the n^2 values |M[i][j]| are pairwise distinct.
"""
from math import gcd

WITNESSES = {
    18500: [[-55, -52, -89, -53, -21, 40], [-30, -83, 49, -2, 91, 5],
            [69, -71, -42, 81, -18, 7], [90, 9, -37, -74, 57, -15],
            [-33, -8, -41, 13, 11, -124], [25, -61, 58, -59, -78, -35]],
    43290: [[-68, -58, 23, -175, -52, -38], [-75, 150, 36, 6, 12, -117],
            [93, 100, 18, -108, 82, 77], [-10, -84, 79, 7, 162, -60],
            [24, -9, -180, -30, 57, -78], [154, -17, 50, -4, -65, -112]],
}


def check(M, gamma):
    n = len(M)
    ok = True
    for i in range(n):
        for j in range(n):
            s = sum(M[i][k] * M[j][k] for k in range(n))
            want = gamma if i == j else 0
            if s != want:
                print(f"  FAIL (MM^t)[{i}][{j}] = {s}, expected {want}")
                ok = False
    for j in range(n):
        for i in range(n):
            s = sum(M[k][i] * M[k][j] for k in range(n))
            want = gamma if i == j else 0
            if s != want:
                print(f"  FAIL (M^tM)[{i}][{j}] = {s}, expected {want}")
                ok = False
    d = sum(M[k][k] ** 2 for k in range(n))
    a = sum(M[k][n - 1 - k] ** 2 for k in range(n))
    if d != gamma:
        print(f"  FAIL diagonal {d} != {gamma}"); ok = False
    if a != gamma:
        print(f"  FAIL antidiagonal {a} != {gamma}"); ok = False
    vals = [abs(x) for row in M for x in row]
    if len(set(vals)) != n * n:
        print(f"  FAIL properness: {len(set(vals))} distinct of {n*n}"); ok = False
    g = 0
    for v in vals:
        g = gcd(g, v)
    print(f"  gamma={gamma}  entry gcd={g}  distinct |entries|={len(set(vals))}/{n*n}"
          f"  diag={d}  antidiag={a}")
    return ok


if __name__ == "__main__":
    allok = True
    for gamma in sorted(WITNESSES):
        print(f"witness with gamma = {gamma}:")
        allok &= check(WITNESSES[gamma], gamma)
    print("\nRESULT:", "ALL CHECKS PASS" if allok else "FAILED")
    raise SystemExit(0 if allok else 1)
