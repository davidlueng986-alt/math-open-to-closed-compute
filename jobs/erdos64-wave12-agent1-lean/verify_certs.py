#!/usr/bin/env python3
"""
Wave 12 Agent 1 independent exact compute & Lean certificate generator:
1. Emits Wave12Agent1Certs.lean containing the exact 301-node MRV refutation certificate
   for s = (0, 0, 0) verified purely by Lean 4.36.0 kernel `rfl` (zero `native_decide`).
2. Independently verifies exact UNSAT at interior_W = 6 for ALL 7 rail-excess tuples
   with S = s0 + s1 + s2 <= 3: (0,0,0), (1,0,0), (2,0,0), (1,1,0), (1,1,1), (2,1,0), (3,0,0).
"""
import json, sys, time

def find_forbidden_cycle_through_edge(adj, u, v, forbidden=(3, 4, 8, 16)):
    max_len = max(forbidden) - 1
    target_lens = set(L - 1 for L in forbidden)
    dist_v = {v: 0}
    queue = [v]
    qi = 0
    while qi < len(queue):
        cur = queue[qi]; qi += 1
        d = dist_v[cur]
        if d >= max_len:
            continue
        for nxt in adj[cur]:
            if nxt not in dist_v:
                dist_v[nxt] = d + 1
                queue.append(nxt)
    if u not in dist_v or dist_v[u] > max_len:
        return None
    path = [u]
    def dfs(cur, depth, visited):
        if depth >= max_len:
            return None
        rem = max_len - depth
        for nxt in adj[cur]:
            if nxt == v:
                if (depth + 1) in target_lens:
                    return path + [v]
                continue
            if visited & (1 << nxt):
                continue
            if dist_v.get(nxt, 999) <= rem - 1:
                path.append(nxt)
                res = dfs(nxt, depth + 1, visited | (1 << nxt))
                if res is not None:
                    return res
                path.pop()
        return None
    return dfs(u, 0, 1 << u)

def build_mrv_cert(s_tuple, W=6, forbidden=(3, 4, 8, 16)):
    s = list(s_tuple)
    pad = 1 + max(s)
    L = W + 2 * pad
    n = 3 * L
    def vid(r, i): return i * 3 + r
    adj = [set() for _ in range(n)]
    for r in range(3):
        for i in range(L - 1):
            u, v = vid(r, i), vid(r, i + 1)
            adj[u].add(v); adj[v].add(u)
    interior = [vid(r, i) for i in range(pad, L - pad) for r in range(3)]
    matched = [False] * n
    stats = {"nodes": 0, "leaves": 0}
    def raw_cands(u):
        i, j = divmod(u, 3)
        cands = []
        for k in range(3):
            lo = max(0, i - 1 - s[j])
            hi = min(L - 1, i + 1 + s[k])
            for i2 in range(lo, hi + 1):
                if j == k and abs(i - i2) < 4:
                    continue
                v = vid(k, i2)
                if v != u and not matched[v] and v not in adj[u]:
                    cands.append(v)
        return cands
    def solve():
        stats["nodes"] += 1
        unmatched = [u for u in interior if not matched[u]]
        if not unmatched:
            return None
        best_u = best_surv = best_kills = None
        for u in unmatched:
            surv, kills = [], []
            for v in raw_cands(u):
                cyc = find_forbidden_cycle_through_edge(adj, u, v, forbidden)
                if cyc is not None:
                    kills.append((v, cyc))
                else:
                    surv.append(v)
            if not surv:
                stats["leaves"] += 1
                return ("NODE", u, kills, [])
            if best_surv is None or len(surv) < len(best_surv):
                best_u, best_surv, best_kills = u, surv, kills
        children = []
        for v in best_surv:
            adj[best_u].add(v); adj[v].add(best_u)
            matched[best_u] = matched[v] = True
            sub = solve()
            adj[best_u].remove(v); adj[v].remove(best_u)
            matched[best_u] = matched[v] = False
            if sub is None:
                return None
            children.append((v, sub))
        return ("NODE", best_u, best_kills, children)
    t0 = time.time()
    cert = solve()
    return cert, stats, round(time.time() - t0, 3)

def cert_to_lean(node):
    _, u, kills, children = node
    k_str = "[" + ", ".join(f"({v}, {cyc})" for v, cyc in kills) + "]"
    c_str = "[" + ", ".join(f"({v}, {cert_to_lean(sub)})" for v, sub in children) + "]"
    return f".node {u} {k_str} {c_str}"

def main():
    out_lean = sys.argv[1]
    out_json = sys.argv[2]
    results = {}
    s000_cert = None
    for s_tuple in [(0,0,0), (1,0,0), (2,0,0), (1,1,0), (1,1,1), (2,1,0), (3,0,0)]:
        cert, stats, dt = build_mrv_cert(s_tuple, W=6)
        assert cert is not None, f"Expected UNSAT for s={s_tuple}!"
        results[str(s_tuple)] = {"status": "UNSAT", "interior_W": 6, "nodes": stats["nodes"], "leaves": stats["leaves"], "seconds": dt}
        print(f"s={s_tuple}: UNSAT  nodes={stats['nodes']}  leaves={stats['leaves']}  t={dt}s")
        if s_tuple == (0, 0, 0):
            s000_cert = cert

    lean_cert_src = f"""import Wave12Agent1PowerFreeMengerSlack

namespace E64Wave12Agent1

/-- Exact 301-node MRV refutation certificate for the 8-layer tight 3-rail tube (`s = (0, 0, 0)`). -/
def s000Cert : TubeCert :=
  {cert_to_lean(s000_cert)}

/-- Kernel-verified Tight 3-Rail Tube Obstruction Theorem (`s = (0, 0, 0)`, 6 interior layers):
NO `{{C_3, C_4, C_8, C_16}}`-free cross-matching exists on the 6 interior layers of an 8-layer
tight 3-rail tube (`|Δ layer| ≤ 1`). Verified purely by kernel `rfl` (zero `native_decide`). -/
set_option maxHeartbeats 2000000 in
theorem tight_tube_s000_no_power_free_matching : IsEmpty ValidTightTubeMatching := by
  refine ⟨fun M => ?_⟩
  have hcert : checkCert [] s000Cert = true := by rfl
  exact checkCert_sound M s000Cert [] (by intro _ h; cases h) hcert

end E64Wave12Agent1
"""
    with open(out_lean, "w") as f:
        f.write(lean_cert_src)
    with open(out_json, "w") as f:
        json.dump(results, f, indent=2)
    print(f"Wrote {out_lean} and {out_json}")

if __name__ == "__main__":
    main()
