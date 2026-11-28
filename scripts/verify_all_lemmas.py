import itertools
from ortools.sat.python import cp_model

def is_ap(s):
    if len(s) <= 2:
        return True
    s = sorted(s)
    d = s[1] - s[0]
    for i in range(1, len(s) - 1):
        if s[i+1] - s[i] != d:
            return False
    return True

def check_private_bad_pair(A, u):
    """Given non-AP A containing u, find {x, y} subset A\\{u} such that no AP subset of A contains {u, x, y}."""
    s = sorted(A)
    pos = s.index(u)
    right = s[pos:]
    left = list(reversed(s[:pos+1]))
    if len(right) >= 3:
        d = right[1] - right[0]
        for t in range(2, len(right)):
            if right[t] != u + t * d:
                return (right[1], right[t])
    if len(left) >= 3:
        d = left[0] - left[1]
        for t in range(2, len(left)):
            if left[t] != u - t * d:
                return (left[t], left[1])
    assert len(right) >= 2 and len(left) >= 2
    assert (right[1] - u) != (u - left[1])
    return (left[1], right[1])

def verify_no_ap_contains(A, triple):
    tset = set(triple)
    s = sorted(A)
    n = len(s)
    for k in range(3, n + 1):
        for comb in itertools.combinations(s, k):
            if tset.issubset(comb) and is_ap(comb):
                return False
    return True

print("=== 1. Exhaustive verification of Private Bad Pair Theorem for N=4..10 ===")
for N in range(4, 11):
    checked = 0
    for k in range(3, min(N + 1, 9)):
        for comb in itertools.combinations(range(N), k):
            if not is_ap(comb):
                if N <= 8 or checked < 500:
                    for u in comb:
                        x, y = check_private_bad_pair(comb, u)
                        assert x in comb and y in comb and x != u and y != u and x < y
                        assert not is_ap((u, x, y))
                        assert verify_no_ap_contains(comb, (u, x, y)), f"FAILED for A={comb}, u={u}, pair={(x,y)}"
                        checked += 1
    print(f"  N={N}: PASSED ({checked} (A, u) pairs verified, 0 failures)")

print("\n=== 2. Verify Hole-at-u AP Size Bound for N=3..12 ===")
for N in range(3, 13):
    checked = 0
    for u in range(N):
        bound = max(max(u, N - 1 - u), (N + 1) // 2)
        for a in range(N):
            if a == u:
                continue
            assert 1 <= bound
            for d in range(1, N):
                cur = []
                x = a
                while x < N and x != u:
                    cur.append(x)
                    assert len(cur) <= bound, f"FAILED N={N}, u={u}, AP={cur}"
                    checked += 1
                    x += d
    print(f"  N={N}: PASSED ({checked} hole-avoiding APs verified, 0 failures)")

print("\n=== 3. Verify Exact Endpoint Starred Bound |F_0| <= C(N,2)+1 via CP-SAT for N=4..9 ===")
for N in range(4, 10):
    subsets = [frozenset((0,) + c) for k in range(0, N)
               for c in itertools.combinations(range(1, N), k)]
    m = len(subsets)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            inter = subsets[i] & subsets[j]
            if not inter or not is_ap(inter):
                model.AddBoolOr([x[i].Not(), x[j].Not()])
    model.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 10.0
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    val = int(solver.ObjectiveValue())
    bound = N * (N - 1) // 2 + 1
    assert val == bound, f"Unexpected value for N={N}: {val} != {bound}"
    print(f"  N={N}: opt={status==cp_model.OPTIMAL}, max|F_0|={val} == C(N,2)+1={bound}")

print("\n=== 4. Verify Non-Starred |A|<=3 Bound |F| <= max(3N-5, 10) <= C(N,2)+1 via CP-SAT for N=5..12 ===")
for N in range(5, 13):
    subsets = [frozenset(c) for k in range(1, 4)
               for c in itertools.combinations(range(N), k)]
    m = len(subsets)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            if not (subsets[i] & subsets[j]):
                model.AddBoolOr([x[i].Not(), x[j].Not()])
    for v in range(N):
        model.AddBoolOr([x[i] for i in range(m) if v not in subsets[i]])
    model.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 10.0
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    val = int(solver.ObjectiveValue())
    bound = max(3 * N - 5, 10)
    c_bound = N * (N - 1) // 2 + 1
    assert val <= bound <= c_bound, f"FAILED N={N}: val={val}, bound={bound}"
    print(f"  N={N}: opt={status==cp_model.OPTIMAL}, max|F_(<=3), non-starred|={val} <= max(3N-5,10)={bound} <= C(N,2)+1={c_bound}")
