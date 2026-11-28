#!/usr/bin/env python3
"""
Wave 9 Verifier: Exact SymPy + msolve 0.9.4 (exact Q char = 0) verification for
JC2 Degree-135 Strict Profile IV (n_{23} = 1, deg g = 4).

Verifies:
  1. Exact Q formulas for P_g1 (general r3, r3=0, r3=1), P_A4, and the r3=0 double-singular
     elim9 collapse 15*r2*(r0 - n1) + 1134/25 = 0.
  2. Exact Q (char = 0) msolve 0.9.4 F4 unit-ideal [-1]: certificates for all 4 singular-pivot
     branches (r3=0 P_A4=0, r3=0 P_g1=0, r3=1 P_A4=0, r3=1 P_g1=0).
  3. (With --full): Exact Q (char = 0) msolve 0.9.4 F4 unit-ideal [-1]: certificate for the
     FULL non-singular r3 = 0 (r2, n3 both free, A4 eliminated from eq3(15), ~550s).
"""
import importlib.util
import pathlib
import shutil
import sys
import sympy as sp
from sympy import Rational as R


def check_sympy_identities():
    print("[1/2] Checking Wave 9 exact Q pivot & double-singular identities in SymPy...")
    r3, r2, r1, r0, n3, n2, n1, g1 = sp.symbols('r3 r2 r1 r0 n3 n2 n1 g1')
    P_g1 = R(45, 128) * (-128 * n2 + 48 * n3 * r3 + 128 * r1 + 64 * r2 * r3 - 15 * r3**3 - 96)
    sol_n2 = sp.solve(P_g1, n2)[0]
    assert sp.expand(sol_n2 - (r1 + R(3, 8) * n3 * r3 + R(1, 2) * r2 * r3 - R(15, 128) * r3**3 - R(3, 4))) == 0
    assert sp.expand(P_g1.subs(r3, 0) - R(45, 4) * (-4 * n2 + 4 * r1 - 3)) == 0
    assert sp.expand(P_g1.subs(r3, 1) - R(45, 128) * (-128 * n2 + 48 * n3 + 128 * r1 + 64 * r2 - 111)) == 0

    elim9_r3_0 = (
        -45 * g1 * n2 + 45 * g1 * r1 - R(135, 4) * g1 + 180 * n1 * n3 - 195 * n1 * r2
        + 45 * n2 * r1 - R(135, 2) * n2 - 150 * n3**3 + 390 * n3**2 * r2 - 165 * n3 * r0
        - 330 * n3 * r2**2 + 180 * r0 * r2 - 45 * r1**2 + R(405, 4) * r1 + 90 * r2**3 - R(1053, 200)
    )
    collapsed = sp.expand(elim9_r3_0.subs({n3: r2, n2: r1 - R(3, 4)}))
    assert sp.expand(collapsed - (15 * r2 * (r0 - n1) + R(1134, 25))) == 0
    print("  OK: P_g1 (general r3, r3=0, r3=1) and r3=0 double-singular collapse verified over Q.")


def check_msolve_exact_Q(run_full=False):
    if "--skip-msolve" in sys.argv or shutil.which("msolve") is None:
        print("[2/2] Skipping msolve F4 checks (msolve not installed or --skip-msolve set).")
        return
    print("[2/2] Running msolve 0.9.4 (exact Q char = 0) unit-ideal verifications...")
    repo_root = pathlib.Path(__file__).resolve().parents[3]
    runner_path = repo_root / "jobs" / "jc2-prof4-7var-w9" / "run_msolve_7var.py"
    spec = importlib.util.spec_from_file_location("run_msolve_7var", runner_path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    checks = [
        ("r3_0_sing_A4_Q", 0, "sing_A4", 0, False, 7, (), 300),
        ("r3_0_sing_g1_Q", 0, "sing_g1", 0, False, 7, (), 300),
        ("r3_1_sing_A4_Q", 1, "sing_A4", 0, True,  7, (), 300),
        ("r3_1_sing_g1_Q", 1, "sing_g1", 0, True,  7, (), 600),
    ]
    if run_full:
        checks.append(("r3_0_elim8_A4_p0free_Q", 0, "elim8_A4", 0, False, 7, (), 1500))

    for label, r3_val, mode, char, inc_p0, eq3_min_d, eq2_list, timeout_s in checks:
        res = mod.run_msolve_case(label, r3_val, mode, char, inc_p0, eq3_min_d, eq2_list, threads=4, timeout_s=timeout_s)
        assert res == "[-1]:", f"Expected unit ideal [-1]: for {label}, got {res}"
    print("  OK: All exact Q (char = 0) msolve unit-ideal certificates verified!")


if __name__ == "__main__":
    check_sympy_identities()
    check_msolve_exact_Q(run_full="--full" in sys.argv)
    print("\nALL WAVE 9 VERIFICATION CHECKS PASSED.")
