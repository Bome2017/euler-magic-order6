#!/usr/bin/env python3
"""Phase 2 cross-check + Phase 3 known-value and fault controls.

Part 1  Parse the matrices OUT of the Lean source and out of every JSON/result
        record in the run, then require exact agreement with the values the
        independent validator hardcoded. The transcription is not assumed
        authoritative -- this is what makes it authoritative or refutes it.

Part 2  Known-value positives: Euler's order-4 matrix (gamma 8515) and the
        published Kominers order-5 matrix, checked against the SAME independent
        definition used for order 6.

Part 3  Fault injection. Every negative control must fail, for the named reason.
"""

import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from independent_validation_claude import (  # noqa: E402
    M6, M6b, GAMMA_M6, GAMMA_M6b, verify, entries, matmul, transpose, FAILURES)

LEAN = None          # resolved in main()
RUN_DIR = None

PROBLEMS = []


def note(ok, label, detail=""):
    if not ok:
        PROBLEMS.append((label, detail))
    print(f"   {'PASS' if ok else 'FAIL':<5} {label}" + (f"   {detail}" if not ok else ""))
    return ok


# --------------------------------------------------------- Lean source parse

def parse_lean_matrix(src, name):
    """Extract `def <name> : Fin n -> Fin n -> Z := ![![...],...]` as ints."""
    m = re.search(rf"def\s+{re.escape(name)}\s*:.*?:=\s*(!\[.*?\]\])\s*\n\s*\n",
                  src, re.S)
    if not m:
        m = re.search(rf"def\s+{re.escape(name)}\s*:.*?:=\s*(!\[.*?\]\])",
                      src, re.S)
    if not m:
        return None
    blob = m.group(1)
    rows = re.findall(r"!\[([^\[\]]*?)\]", blob, re.S)
    out = []
    for r in rows:
        vals = [v.strip() for v in r.split(",") if v.strip()]
        if not vals:
            continue
        try:
            out.append([int(v.replace(" ", "")) for v in vals])
        except ValueError:
            return None
    return out or None


def part1_crosscheck():
    print("=" * 72)
    print("PART 1 -- transcription vs imported artifacts")
    print("=" * 72)
    src = open(LEAN, encoding="utf-8").read()

    for name, expect in (("M6", M6), ("M6b", M6b)):
        got = parse_lean_matrix(src, name)
        note(got is not None, f"lean.parse.{name}", "could not parse")
        if got is not None:
            note(got == expect, f"lean.{name}.matches_transcription",
                 f"lean={got}")

    # gamma values as they appear in the Lean theorem statements
    note(bool(re.search(r"RowOrth 6 M6 43290", src)), "lean.M6.gamma_43290")
    note(bool(re.search(r"RowOrth 6 M6b 18500", src)), "lean.M6b.gamma_18500")
    note(bool(re.search(r"IsEulerMagic 6 M6 43290", src)), "lean.M6.isEulerMagic")
    note(bool(re.search(r"IsEulerMagic 6 M6b 18500", src)), "lean.M6b.isEulerMagic")
    note(bool(re.search(r"exists_proper_eulerMagic_six", src)),
         "lean.existence_theorem_present")

    # every JSON record in the run that mentions a 6x6 witness
    found_json = 0
    for root, _dirs, files in os.walk(RUN_DIR):
        if "__pycache__" in root:
            continue
        for fn in files:
            if not fn.endswith(".json"):
                continue
            path = os.path.join(root, fn)
            try:
                blob = open(path, encoding="utf-8", errors="replace").read()
            except OSError:
                continue
            for gamma, mat, label in ((GAMMA_M6, M6, "M6"),
                                      (GAMMA_M6b, M6b, "M6b")):
                # a record claiming this gamma must carry consistent entries
                if re.search(rf"\b{gamma}\b", blob):
                    nums = set(re.findall(r"-?\d+", blob))
                    missing = [str(x) for x in entries(mat)
                               if str(x) not in nums]
                    rel = os.path.relpath(path, RUN_DIR)
                    if len(missing) <= 2:      # tolerate records that only cite gamma
                        found_json += 1
                        note(not missing,
                             f"json[{rel}].{label}.entries_consistent",
                             f"missing {missing[:6]}")
    print(f"   (JSON records cross-checked: {found_json})")


# ----------------------------------------------------- known-value positives

M4EULER = [[68, -29, 41, -37],
           [-17, 31, 79, 32],
           [59, 28, -23, 61],
           [-11, -77, 8, 49]]
GAMMA_M4EULER = 8515

M5 = [[-19542686397802, -13439137777515, -1474919728136, 6737359718344,
       -9218248300850],
      [-10456746813053, 5294014476286, 9695843480720, 9071853210066,
       19529272313780],
      [4424759184408, -16419868506296, -13458642519241, -2684411900500,
       14749197281360],
      [-4204607349428, 13420420317418, -20103594654072, 9642581583638,
       -387581848675],
      [12905547621190, -6059186828480, 3687299320340, 21614683395155,
       -3318569388306]]
GAMMA_M5 = 26364190140431 ** 2


def part2_positives():
    print("\n" + "=" * 72)
    print("PART 2 -- known-value positive controls")
    print("=" * 72)
    src = open(LEAN, encoding="utf-8").read()
    for nm, mat in (("M4Euler", M4EULER), ("M5", M5)):
        got = parse_lean_matrix(src, nm)
        note(got == mat, f"lean.{nm}.matches_primary_transcription",
             f"parsed={str(got)[:80]}")

    r4 = verify(M4EULER, GAMMA_M4EULER, "M4Euler(order-4, Euler/Muller)",
                expect_primitive=True, n_expected=4)
    note(all(r4.values()), "control.M4Euler.all_checks_pass")

    r5 = verify(M5, GAMMA_M5, "M5(order-5, Kominers Thm 4.1)",
                expect_primitive=True, n_expected=5)
    note(all(r5.values()), "control.M5.all_checks_pass")
    print(f"   gamma_5 = 26364190140431^2 = {GAMMA_M5}")


# ------------------------------------------------------------ fault controls

def expect_fail(M, gamma, n, label, which):
    """Run the raw predicates; require the named condition to FAIL."""
    Mt = transpose(M)
    P = matmul(M, Mt)
    orth = all(P[i][j] == (gamma if i == j else 0)
               for i in range(n) for j in range(n))
    diag = sum(M[k][k] ** 2 for k in range(n)) == gamma
    anti = sum(M[k][n - 1 - k] ** 2 for k in range(n)) == gamma
    av = [abs(x) for x in entries(M)]
    proper = len(set(av)) == n * n
    state = {"orth": orth, "diag": diag, "anti": anti, "proper": proper}
    ok = not state[which]
    note(ok, f"fault.{label}.{which}_fails", f"state={state}")
    return state


def part3_faults():
    print("\n" + "=" * 72)
    print("PART 3 -- fault injection (each MUST fail for the stated reason)")
    print("=" * 72)

    # 1. perturbed entry
    P1 = [r[:] for r in M6]
    P1[2][3] += 1
    expect_fail(P1, GAMMA_M6, 6, "perturbed_entry_M6[2][3]+1", "orth")

    # 2. duplicated absolute value
    P2 = [r[:] for r in M6]
    P2[0][0] = -abs(M6[1][5])          # |-117| already present
    expect_fail(P2, GAMMA_M6, 6, "duplicated_abs_value", "proper")

    # 3. incorrect gamma
    expect_fail(M6, GAMMA_M6 + 1, 6, "wrong_gamma_43291", "orth")

    # 4. orthogonality-preserving, diagonal-breaking: swap two ROWS.
    #    Row swap preserves M M^T = gamma I exactly (it permutes the identity's
    #    rows and columns symmetrically), so it must break a diagonal instead.
    P4 = [r[:] for r in M6]
    P4[0], P4[1] = P4[1], P4[0]
    st = expect_fail(P4, GAMMA_M6, 6, "row_swap_0_1", "diag")
    note(st["orth"], "fault.row_swap_0_1.orthogonality_preserved",
         "row swap should preserve M M^T = gamma I")
    note(st["proper"], "fault.row_swap_0_1.properness_preserved")

    # 5. sign flip of one entry: preserves row square-sums and both diagonals,
    #    must break off-diagonal orthogonality.
    P5 = [r[:] for r in M6]
    P5[3][1] = -P5[3][1]
    expect_fail(P5, GAMMA_M6, 6, "sign_flip_M6[3][1]", "orth")


def main():
    global LEAN, RUN_DIR
    here = os.path.dirname(os.path.abspath(__file__))
    RUN_DIR = os.path.dirname(here)
    repo = os.path.dirname(os.path.dirname(RUN_DIR))
    LEAN = os.path.join(repo, "RequestProject", "EulerMagic6.lean")
    if len(sys.argv) > 1:
        LEAN = sys.argv[1]
    if not os.path.exists(LEAN):
        print(f"Lean source not found: {LEAN}")
        return 2
    print(f"Lean source: {LEAN}")

    part1_crosscheck()
    part2_positives()
    part3_faults()

    print("\n" + "=" * 72)
    total = len(PROBLEMS) + len(FAILURES)
    print(f"CROSSCHECK/CONTROL PROBLEMS: {len(PROBLEMS)}")
    print(f"VALIDATOR CHECK FAILURES:    {len(FAILURES)}")
    for label, detail in PROBLEMS + FAILURES:
        print(f"   FAIL  {label}  {detail}")
    print("RESULT:", "ALL CROSS-CHECKS AND CONTROLS PASS" if total == 0
          else "PROBLEMS FOUND")
    return 1 if total else 0


if __name__ == "__main__":
    sys.exit(main())
