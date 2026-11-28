"""
Wave 11 Verification Script for Erdős Problem #272 (JSP-000233)
1. Static audit of Erdos272W11.lean (zero sorry/admit/axiom, #print axioms).
2. Numerical audit of the proved all-N inequalities (N=1..100).
3. Reproducible exact CP-SAT extremal checks on N=5..10 (requires ortools).
"""
import math
import re
import time
from pathlib import Path

def audit_lean_file(path: Path):
    text = path.read_text(encoding="utf-8")
    # Strip block comments and line comments for keyword check
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
    no_comments = re.sub(r"--.*", "", no_block)
    for bad in ["sorry", "admit", "axiom "]:
        assert bad not in no_comments, f"Forbidden token {bad!r} found in {path}"
    theorems = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", no_comments, flags=re.M)
    prints = re.findall(r"^#print axioms\s+([A-Za-z0-9_']+)", no_comments, flags=re.M)
    print(f"[LEAN AUDIT] {path.name}: {len(text.splitlines())} lines, "
          f"{len(theorems)} lemmas/theorems, {len(prints)} #print axioms, ZERO sorry/admit/axiom.")
    assert len(prints) >= 10

def verify_analytic_bounds():
    for N in range(1, 101):
        c2 = math.comb(N, 2)
        if N >= 19:
            assert 8 * N + 16 <= c2 + 1, f"tau2 bound failed at N={N}"
        if N >= 35:
            assert 16 * N + 32 <= c2 + 1, f"general max4 bound failed at N={N}"
    assert 8 * 18 + 16 > math.comb(18, 2) + 1
    assert 16 * 34 + 32 > math.comb(34, 2) + 1
    print("[ANALYTIC AUDIT] Verified 8N+16 <= C(N,2)+1 (sharp threshold N>=19) and "
          "16N+32 <= C(N,2)+1 (sharp threshold N>=35) for all N<=100.")

def verify_cpsat_small_n():
    from ortools.sat.python import cp_model

    def is_nonempty_ap(mask):
        if mask == 0:
            return False
        if mask.bit_count() <= 2:
            return True
        elems = [i for i in range(mask.bit_length()) if (mask >> i) & 1]
        d = elems[1] - elems[0]
        return all(elems[k] - elems[k-1] == d for k in range(2, len(elems)))

    # 1. Exact check: non-starred max|A| == 4 for N=5,6,7
    expected_max4 = {5: 11, 6: 15, 7: 20}
    for n, exp_val in expected_max4.items():
        N_masks = 1 << n
        ap_ok = [is_nonempty_ap(m) for m in range(N_masks)]
        valid = [m for m in range(1, N_masks) if m.bit_count() <= 4]
        model = cp_model.CpModel()
        x = {m: model.NewBoolVar(f"x_{m}") for m in valid}
        for i, m1 in enumerate(valid):
            for j in range(i + 1, len(valid)):
                if not ap_ok[m1 & valid[j]]:
                    model.AddBoolOr([x[m1].Not(), x[valid[j]].Not()])
        for e in range(n):
            model.AddBoolOr([x[m] for m in valid if not ((m >> e) & 1)])
        model.AddBoolOr([x[m] for m in valid if m.bit_count() == 4])
        model.Maximize(sum(x[m] for m in valid))
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = 2
        st = solver.Solve(model)
        val = int(solver.ObjectiveValue())
        assert st == cp_model.OPTIMAL and val == exp_val and val <= math.comb(n, 2) + 1
        print(f"[CP-SAT] N={n} non-starred max|A|==4: OPTIMAL={val} <= C({n},2)+1={math.comb(n,2)+1}")

    # 2. Exact check: One-Miss Starred Bound |F_u| <= C(N,2) at N=10 center u=4 (element 5)
    n = 10
    N_masks = 1 << n
    ap_ok = [is_nonempty_ap(m) for m in range(N_masks)]
    u = 4
    B = ((1 << n) - 1) ^ (1 << u)
    cands = [m for m in range(1, N_masks) if ((m >> u) & 1) and ap_ok[m & B]]
    model = cp_model.CpModel()
    x = {m: model.NewBoolVar(f"x_{m}") for m in cands}
    for i, m1 in enumerate(cands):
        for j in range(i + 1, len(cands)):
            if not ap_ok[m1 & cands[j]]:
                model.AddBoolOr([x[m1].Not(), x[cands[j]].Not()])
    model.Maximize(sum(x[m] for m in cands))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 2
    st = solver.Solve(model)
    val = int(solver.ObjectiveValue())
    assert st == cp_model.OPTIMAL and val == math.comb(n, 2)
    print(f"[CP-SAT] N=10 complement-set starred bound |F_5|: OPTIMAL={val} == C(10,2)=45")

if __name__ == "__main__":
    t0 = time.time()
    audit_lean_file(Path(__file__).parent / "Erdos272W11.lean")
    verify_analytic_bounds()
    verify_cpsat_small_n()
    print(f"ALL WAVE 11 CHECKS PASSED in {time.time() - t0:.2f}s.")
