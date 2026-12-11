#!/usr/bin/env python3
"""Independent exact validation of the order-6 Euler magic claim.

Written from the object model as stated in RequestProject/EulerMagic6.lean and
Kominers arXiv:2607.19416v1 Definition 1.1. NO search code and NO existing
verification implementation from the export was read, imported, or copied before
this file was written.

Definition being checked (order n, 0-based indices):

    M : n x n integer matrix is EULER MAGIC with constant gamma != 0 when
        M M^T   = gamma * I
        sum_k (M[k][k])^2        = gamma          (main diagonal)
        sum_k (M[k][n-1-k])^2    = gamma          (anti-diagonal)
    and PROPER when the n^2 absolute values |M[i][j]| are pairwise distinct.

Arithmetic is exact Python int throughout. No float, no numpy, no fractions.
Python ints are arbitrary precision, so overflow is impossible by construction;
check N asserts this explicitly rather than assuming it.
"""

import json
import os
import sys
from math import gcd

FAILURES = []
CHECKS = 0


def record(ok, label, detail=""):
    global CHECKS
    CHECKS += 1
    if not ok:
        FAILURES.append((label, detail))
    return ok


# ----------------------------------------------------------------- primitives

def transpose(M):
    return [[M[i][j] for i in range(len(M))] for j in range(len(M[0]))]


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)]
            for i in range(n)]


def entries(M):
    return [x for row in M for x in row]


# -------------------------------------------------------------------- checks

def verify(M, gamma, name, expect_primitive=True, n_expected=6):
    """Run checks A..N. Returns dict of per-check booleans."""
    print(f"\n{'=' * 72}\nWITNESS {name}   claimed gamma = {gamma}\n{'=' * 72}")
    for row in M:
        print("   " + " ".join(f"{x:>6}" for x in row))
    res = {}

    # A. shape
    okA = (len(M) == n_expected and all(len(r) == n_expected for r in M))
    res["A_shape"] = record(okA, f"{name}.A_shape",
                            f"got {len(M)}x{[len(r) for r in M]}")

    # B. integrality  (bool is a subclass of int -- exclude it explicitly)
    bad = [(i, j, x) for i, r in enumerate(M) for j, x in enumerate(r)
           if not isinstance(x, int) or isinstance(x, bool)]
    res["B_integer"] = record(not bad, f"{name}.B_integer", str(bad[:5]))

    # C. gamma positive and nonzero
    res["C_gamma_pos"] = record(isinstance(gamma, int) and gamma > 0,
                                f"{name}.C_gamma_pos", str(gamma))

    n = len(M)
    Mt = transpose(M)

    # D. M M^T = gamma I
    P = matmul(M, Mt)
    badD = [(i, j, P[i][j], gamma if i == j else 0)
            for i in range(n) for j in range(n)
            if P[i][j] != (gamma if i == j else 0)]
    res["D_MMt"] = record(not badD, f"{name}.D_MMt", str(badD[:6]))

    # E. M^T M = gamma I  (computed independently, not inferred from D)
    Q = matmul(Mt, M)
    badE = [(i, j, Q[i][j], gamma if i == j else 0)
            for i in range(n) for j in range(n)
            if Q[i][j] != (gamma if i == j else 0)]
    res["E_MtM"] = record(not badE, f"{name}.E_MtM", str(badE[:6]))

    # F. row square sums
    badF = [(i, s) for i in range(n)
            if (s := sum(x * x for x in M[i])) != gamma]
    res["F_rows"] = record(not badF, f"{name}.F_rows", str(badF))

    # G. column square sums
    badG = [(j, s) for j in range(n)
            if (s := sum(M[i][j] ** 2 for i in range(n))) != gamma]
    res["G_cols"] = record(not badG, f"{name}.G_cols", str(badG))

    # H. main diagonal
    dmain = sum(M[k][k] ** 2 for k in range(n))
    res["H_diag"] = record(dmain == gamma, f"{name}.H_diag",
                           f"{dmain} != {gamma}")

    # I. anti-diagonal  (k, n-1-k)  -- matches Fin.rev in the Lean source
    danti = sum(M[k][n - 1 - k] ** 2 for k in range(n))
    res["I_antidiag"] = record(danti == gamma, f"{name}.I_antidiag",
                               f"{danti} != {gamma}")

    # J. squared entries pairwise distinct
    sq = [x * x for x in entries(M)]
    res["J_sq_distinct"] = record(len(set(sq)) == n * n,
                                  f"{name}.J_sq_distinct",
                                  f"{len(set(sq))} distinct of {n * n}")

    # K. absolute values pairwise distinct
    av = [abs(x) for x in entries(M)]
    dupK = sorted({v for v in av if av.count(v) > 1})
    res["K_abs_distinct"] = record(len(set(av)) == n * n,
                                   f"{name}.K_abs_distinct", f"dups={dupK}")

    # L. primitivity
    g = 0
    for x in entries(M):
        g = gcd(g, abs(x))
    res["L_primitive"] = record((g == 1) if expect_primitive else True,
                                f"{name}.L_primitive", f"gcd={g}")
    print(f"   entry gcd = {g}")

    # M. det(M)^2 = gamma^n   -- exact integer determinant via fraction-free
    #    Bareiss elimination, so no rational or float arithmetic appears.
    det = bareiss_det([row[:] for row in M])
    res["M_det"] = record(det * det == gamma ** n, f"{name}.M_det",
                          f"det={det} det^2={det * det} gamma^n={gamma ** n}")
    print(f"   det(M) = {det}")
    print(f"   det^2  = {det * det}")
    print(f"   g^{n}   = {gamma ** n}")

    # N. exactness: every quantity above is a Python int (unbounded precision)
    allints = all(isinstance(v, int) and not isinstance(v, bool)
                  for v in entries(P) + entries(Q) + [det, dmain, danti, gamma])
    res["N_exact"] = record(allints, f"{name}.N_exact",
                            "non-int intermediate found")

    for k, v in res.items():
        print(f"   {'PASS' if v else 'FAIL':<5} {k}")
    return res


def bareiss_det(A):
    """Exact integer determinant, fraction-free Bareiss. No division remainder."""
    n = len(A)
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if swap is None:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * A[k][k] - A[i][k] * A[k][j]
                A[i][j] = num // prev          # exact by Bareiss
                assert num % prev == 0, "Bareiss division was not exact"
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


# ------------------------------------------------------------- relationships

def check_scalar_multiple(A, B, nameA, nameB):
    """Are A and B related by a scalar (or sign) multiple? They must NOT be."""
    ea, eb = entries(A), entries(B)
    ratios = set()
    for x, y in zip(ea, eb):
        if y == 0:
            if x != 0:
                ratios.add("undef")
            continue
        if x % y == 0:
            ratios.add(x // y)
        else:
            ratios.add("frac")
    distinct = len(ratios) > 1
    record(distinct, f"{nameA}_vs_{nameB}_not_scalar_multiple", str(ratios))
    print(f"\n   {nameA} vs {nameB}: entrywise ratio set = "
          f"{sorted(map(str, ratios))[:6]} -> "
          f"{'DISTINCT (not a scalar copy)' if distinct else 'SCALAR COPY'}")
    # also compare multisets of absolute values
    same_abs = sorted(abs(x) for x in ea) == sorted(abs(x) for x in eb)
    record(not same_abs, f"{nameA}_vs_{nameB}_abs_multiset_differs",
           "identical |entry| multisets")
    print(f"   |entry| multisets identical? {same_abs} "
          f"({'would indicate a permuted/signed copy' if same_abs else 'differ'})")


def check_primitive_reduction(raw, raw_gamma, prim, prim_gamma, factor):
    """Verify raw = factor * prim and raw_gamma = factor^2 * prim_gamma."""
    print(f"\n{'=' * 72}\nPRIMITIVE REDUCTION: raw (gamma={raw_gamma}) "
          f"= {factor} * primitive (gamma={prim_gamma})\n{'=' * 72}")
    ok_entries = all(raw[i][j] == factor * prim[i][j]
                     for i in range(len(prim)) for j in range(len(prim)))
    record(ok_entries, "reduction.entries", "raw != factor * primitive")
    ok_gamma = (raw_gamma == factor * factor * prim_gamma)
    record(ok_gamma, "reduction.gamma",
           f"{raw_gamma} != {factor}^2 * {prim_gamma} = "
           f"{factor * factor * prim_gamma}")
    print(f"   entries  raw == {factor}*prim : {ok_entries}")
    print(f"   gamma    {raw_gamma} == {factor}^2 * {prim_gamma} "
          f"= {factor * factor * prim_gamma} : {ok_gamma}")


# --------------------------------------------------------------------- data
# Transcribed from RequestProject/EulerMagic6.lean. Phase 2 separately checks
# these against the imported artifacts; they are NOT assumed authoritative.

M6 = [[-68, -58, 23, -175, -52, -38],
      [-75, 150, 36, 6, 12, -117],
      [93, 100, 18, -108, 82, 77],
      [-10, -84, 79, 7, 162, -60],
      [24, -9, -180, -30, 57, -78],
      [154, -17, 50, -4, -65, -112]]
GAMMA_M6 = 43290

M6b = [[-55, -52, -89, -53, -21, 40],
       [-30, -83, 49, -2, 91, 5],
       [69, -71, -42, 81, -18, 7],
       [90, 9, -37, -74, 57, -15],
       [-33, -8, -41, 13, 11, -124],
       [25, -61, 58, -59, -78, -35]]
GAMMA_M6b = 18500


def main():
    print("INDEPENDENT ORDER-6 EULER MAGIC VALIDATION (exact integer arithmetic)")
    print("written from the definition; no search or verifier code reused")

    verify(M6, GAMMA_M6, "M6")
    verify(M6b, GAMMA_M6b, "M6b")

    # raw second witness reported as 4*M6b with gamma 296000
    raw = [[4 * x for x in row] for row in M6b]
    verify(raw, 296000, "M6b_raw(4*M6b)", expect_primitive=False)
    check_primitive_reduction(raw, 296000, M6b, GAMMA_M6b, 4)

    check_scalar_multiple(M6, M6b, "M6", "M6b")

    print(f"\n{'=' * 72}")
    print(f"CHECKS RUN: {CHECKS}   FAILURES: {len(FAILURES)}")
    for label, detail in FAILURES:
        print(f"   FAIL  {label}  {detail}")
    print("RESULT:", "ALL INDEPENDENT CHECKS PASS" if not FAILURES
          else "VALIDATION FAILED")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
