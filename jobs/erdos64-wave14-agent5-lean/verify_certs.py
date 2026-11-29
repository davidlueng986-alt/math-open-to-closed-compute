#!/usr/bin/env python3
"""
Wave 14 Agent 5 independent exact compute & Lean 4.36.0 kernel-rfl certificate generator:
1. Emits Wave14Agent5Certs.lean containing exact canonical refutation certificates (pure kernel rfl,
   zero native_decide) for:
   - Width-3 5-layer bipartite 3-regular 3-edge-connected tubes [3,3,3,3,3] (bfs=false, {C_4, C_8}-free)
     for ALL 4 feasible edge counts e0 in {3, 4, 5, 6} (total 650 nodes).
   - Width-4 5-layer BFS-layered bipartite 3-regular tubes [4,4,4,4,4] (bfs=true, {C_4, C_8}-free)
     for e0 = 4 (860 nodes).
2. Runs independent exact audit for:
   - Control-system sanity test: {C_4}-free ONLY on [3]*5 and [4]*5 -> SAT.
   - All width-4 e0 in {4, 5, 6, 7, 8} (bfs=true, {C_4, C_8}-free) -> UNSAT.
"""
import json, sys, time

def find_forb_cycle(adj, u, v, forb=(4, 8)):
    max_len = max(forb) - 1
    targets = set(L - 1 for L in forb)
    dist = {v: 0}
    q = [v]
    qi = 0
    while qi < len(q):
        cur = q[qi]; qi += 1
        d = dist[cur]
        if d >= max_len:
            continue
        for nxt in adj[cur]:
            if nxt not in dist:
                dist[nxt] = d + 1
                q.append(nxt)
    if u not in dist or dist[u] > max_len:
        return None
    path = [u]
    def dfs(cur, depth, vis):
        if depth >= max_len:
            return None
        rem = max_len - depth
        for nxt in adj[cur]:
            if nxt == v:
                if (depth + 1) in targets:
                    return path + [v]
                continue
            if vis & (1 << nxt):
                continue
            if dist.get(nxt, 999) <= rem - 1:
                path.append(nxt)
                res = dfs(nxt, depth + 1, vis | (1 << nxt))
                if res is not None:
                    return res
                path.pop()
        return None
    return dfs(u, 0, 1 << u)

def build_layered_cert(w, L, e0, bfs_mode=False, forb=(4, 8)):
    es = [e0]
    for i in range(1, L - 1):
        ei = 3 * w - es[-1]
        if ei < 3 or ei > w * w:
            return None, {"status": "INFEAS"}
        es.append(ei)
    if es[0] < 3 or es[0] > w * w:
        return None, {"status": "INFEAS"}
    if bfs_mode:
        for i in range(1, L - 1):
            if es[i - 1] < w or es[i - 1] > 3 * w:
                return None, {"status": "INFEAS"}

    N = w * L
    adj = [set() for _ in range(N)]
    deg = [0] * N
    stats = {"nodes": 0, "kills": 0}

    def assign_v(i, v_idx, max_mask, rem_u, rem_edges):
        if v_idx == w:
            if rem_edges != 0 or any(r != 0 for r in rem_u):
                return ("DEAD",)
            return solve_layer(i + 1)
        v = (i + 1) * w + v_idx
        rem_v = w - v_idx
        min_d = 1 if bfs_mode else 0
        if rem_edges < min_d * rem_v or rem_edges > 3 * rem_v:
            return ("DEAD",)

        kills = []
        children = []
        for mask in range(max_mask, -1, -1):
            pc = mask.bit_count()
            if pc < min_d or pc > 3 or pc > rem_edges:
                continue
            if rem_edges - pc > 3 * (rem_v - 1) or rem_edges - pc < min_d * (rem_v - 1):
                continue
            if any(((mask >> b) & 1) and rem_u[b] == 0 for b in range(w)):
                continue

            added = []
            kill_cyc = None
            for b in range(w):
                if (mask >> b) & 1:
                    u = i * w + b
                    cyc = find_forb_cycle(adj, u, v, forb)
                    if cyc is not None:
                        kill_cyc = cyc
                        break
                    adj[u].add(v); adj[v].add(u)
                    deg[u] += 1; deg[v] += 1
                    rem_u[b] -= 1
                    added.append(b)
            if kill_cyc is not None:
                stats["kills"] += 1
                kills.append((mask, kill_cyc))
            else:
                sub = assign_v(i, v_idx + 1, mask, rem_u, rem_edges - pc)
                if sub is None:
                    for b in added:
                        u = i * w + b
                        adj[u].remove(v); adj[v].remove(u)
                        deg[u] -= 1; deg[v] -= 1; rem_u[b] += 1
                    return None
                children.append((mask, sub))
            for b in added:
                u = i * w + b
                adj[u].remove(v); adj[v].remove(u)
                deg[u] -= 1; deg[v] -= 1; rem_u[b] += 1
        stats["nodes"] += 1
        return ("BRANCH", kills, children)

    def solve_layer(i):
        if i == L - 1:
            return None
        max_mask = (1 << w) - 1
        if i == 0:
            def gen(idx, rem, maxd, cur):
                if idx == w:
                    if rem == 0:
                        yield cur
                    return
                for d in range(min(maxd, rem, w), -1, -1):
                    if rem - d <= 3 * (w - idx - 1):
                        yield from gen(idx + 1, rem - d, d, cur + [d])
            d_children = []
            for dseq in gen(0, es[0], 3, []):
                sub = assign_v(0, 0, max_mask, list(dseq), es[0])
                if sub is None:
                    return None
                d_children.append((dseq, sub))
            return ("ROOT", d_children)
        else:
            rem_u = [3 - deg[i * w + b] for b in range(w)]
            if any(r < 0 or r > w for r in rem_u) or sum(rem_u) != es[i]:
                return ("DEAD",)
            return assign_v(i, 0, max_mask, rem_u, es[i])

    t0 = time.time()
    cert = solve_layer(0)
    dt = round(time.time() - t0, 3)
    if cert is None:
        return None, {"status": "SAT", "seconds": dt}
    stats["status"] = "UNSAT"
    stats["seconds"] = dt
    return cert, stats

def cert_to_lean(node):
    tag = node[0]
    if tag == "DEAD":
        return ".dead"
    elif tag == "BRANCH":
        _, kills, children = node
        k_str = "[" + ", ".join(f"({m}, {cyc})" for m, cyc in kills) + "]"
        c_str = "[" + ", ".join(f"({m}, {cert_to_lean(sub)})" for m, sub in children) + "]"
        return f".branch {k_str} {c_str}"
    elif tag == "ROOT":
        _, d_children = node
        dc_str = "[" + ", ".join(f"({dseq}, {cert_to_lean(sub)})" for dseq, sub in d_children) + "]"
        return f".root {dc_str}"
    raise ValueError(tag)

def main():
    out_lean = sys.argv[1]
    out_json = sys.argv[2]
    results = {}

    for w, e0 in [(3, 3), (4, 4)]:
        cert, st = build_layered_cert(w, 5, e0, bfs_mode=True, forb=(4,))
        assert cert is None and st["status"] == "SAT", f"Control test failed for w={w}, e0={e0}"
        results[f"control_c4_only_w{w}_e{e0}"] = st

    w3_certs = {}
    for e0 in [3, 4, 5, 6]:
        cert, st = build_layered_cert(3, 5, e0, bfs_mode=False, forb=(4, 8))
        assert cert is not None, f"Expected UNSAT for w=3, e0={e0}"
        w3_certs[e0] = cert
        results[f"w3_L5_bfs0_e{e0}"] = st
        print(f"w=3 L=5 bfs=False e0={e0}: UNSAT nodes={st['nodes']} kills={st['kills']} t={st['seconds']}s")

    w4_e4_cert = None
    for e0 in [4, 5, 6, 7, 8]:
        cert, st = build_layered_cert(4, 5, e0, bfs_mode=True, forb=(4, 8))
        assert cert is not None, f"Expected UNSAT for w=4, bfs=True, e0={e0}"
        results[f"w4_L5_bfs1_e{e0}"] = st
        print(f"w=4 L=5 bfs=True  e0={e0}: UNSAT nodes={st['nodes']} kills={st['kills']} t={st['seconds']}s")
        if e0 == 4:
            w4_e4_cert = cert

    lean_src = f"""import Wave14Agent5Branch1WallBreak

namespace E64Wave14Agent5

def w3e3Cert : LayeredCert := {cert_to_lean(w3_certs[3])}
def w3e4Cert : LayeredCert := {cert_to_lean(w3_certs[4])}
def w3e5Cert : LayeredCert := {cert_to_lean(w3_certs[5])}
def w3e6Cert : LayeredCert := {cert_to_lean(w3_certs[6])}

set_option maxHeartbeats 2000000 in
theorem width3_e3_no_c4_c8_free : IsEmpty (CanonicalLayeredTube 3 5 false 3) := by
  refine ⟨fun G => ?_⟩
  have h : checkRootCert 3 5 false 3 w3e3Cert = true := by rfl
  exact checkRootCert_sound 3 5 false 3 G w3e3Cert (by omega) (by omega) h

set_option maxHeartbeats 2000000 in
theorem width3_e4_no_c4_c8_free : IsEmpty (CanonicalLayeredTube 3 5 false 4) := by
  refine ⟨fun G => ?_⟩
  have h : checkRootCert 3 5 false 4 w3e4Cert = true := by rfl
  exact checkRootCert_sound 3 5 false 4 G w3e4Cert (by omega) (by omega) h

set_option maxHeartbeats 2000000 in
theorem width3_e5_no_c4_c8_free : IsEmpty (CanonicalLayeredTube 3 5 false 5) := by
  refine ⟨fun G => ?_⟩
  have h : checkRootCert 3 5 false 5 w3e5Cert = true := by rfl
  exact checkRootCert_sound 3 5 false 5 G w3e5Cert (by omega) (by omega) h

set_option maxHeartbeats 2000000 in
theorem width3_e6_no_c4_c8_free : IsEmpty (CanonicalLayeredTube 3 5 false 6) := by
  refine ⟨fun G => ?_⟩
  have h : checkRootCert 3 5 false 6 w3e6Cert = true := by rfl
  exact checkRootCert_sound 3 5 false 6 G w3e6Cert (by omega) (by omega) h

/-- Complete Width-3 Bipartite Layered-Lobe Obstruction (`{{C_4, C_8}}`-free alone):
NO `{{C_4, C_8}}`-free bipartite 3-regular 3-edge-connected 5-layer tube of width 3 exists
for ANY feasible boundary cut `e0` (`3 ≤ e0 ≤ 6`). -/
theorem width3_all_cuts_no_c4_c8_free (e0 : ℕ) (he_lo : 3 ≤ e0) (he_hi : e0 ≤ 6) :
    IsEmpty (CanonicalLayeredTube 3 5 false e0) := by
  interval_cases e0
  · exact width3_e3_no_c4_c8_free
  · exact width3_e4_no_c4_c8_free
  · exact width3_e5_no_c4_c8_free
  · exact width3_e6_no_c4_c8_free

def w4e4Cert : LayeredCert := {cert_to_lean(w4_e4_cert)}

set_option maxHeartbeats 6000000 in
/-- Kernel-verified Width-4 BFS-Layered Tube Obstruction (`e0 = 4`, 860 nodes, `{{C_4, C_8}}`-free). -/
theorem width4_bfs_e4_no_c4_c8_free : IsEmpty (CanonicalLayeredTube 4 5 true 4) := by
  refine ⟨fun G => ?_⟩
  have h : checkRootCert 4 5 true 4 w4e4Cert = true := by rfl
  exact checkRootCert_sound 4 5 true 4 G w4e4Cert (by omega) (by omega) h

end E64Wave14Agent5
"""
    with open(out_lean, "w") as f:
        f.write(lean_src)
    with open(out_json, "w") as f:
        json.dump(results, f, indent=2)
    print(f"Wrote {out_lean} ({len(lean_src)} bytes) and {out_json}")

if __name__ == "__main__":
    main()
