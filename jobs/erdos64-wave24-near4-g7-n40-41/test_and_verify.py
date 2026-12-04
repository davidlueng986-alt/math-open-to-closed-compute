#!/usr/bin/env python3
"""Independent unit, differential, and positive SAT control verification suite for near4_g7_w24_siege.cpp."""
import os
import re
import subprocess
from collections import deque

BIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "near4_g7_w24_siege")


def parse_edges(output: str):
    m = re.search(r"WITNESS_EDGES:(.*)", output)
    if not m:
        return None
    pairs = re.findall(r"\((\d+),(\d+)\)", m.group(1))
    return [(int(u), int(v)) for u, v in pairs]


def has_cycle_len(adj, n, L):
    if L > n:
        return False
    for s in range(n):
        def dfs(u, depth, vis):
            if depth == L - 1:
                return s in adj[u]
            rem = L - 1 - depth
            if rem == 1:
                for w in adj[u]:
                    if w > s and not (vis & (1 << w)) and s in adj[w]:
                        return True
                return False
            for w in adj[u]:
                if w > s and not (vis & (1 << w)):
                    if dfs(w, depth + 1, vis | (1 << w)):
                        return True
            return False

        for v in adj[s]:
            if v > s:
                if dfs(v, 1, (1 << s) | (1 << v)):
                    return True
    return False


def verify_witness_independent(n, edges, relax_level, max_def=4):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid edge ({u},{v})"
        assert v not in adj[u], f"Duplicate edge ({u},{v})"
        adj[u].add(v)
        adj[v].add(u)

    vis = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in vis:
                vis.add(w)
                q.append(w)
    assert len(vis) == n, f"Disconnected: reached {len(vis)}/{n}"

    d2 = [i for i in range(n) if len(adj[i]) == 2]
    for i in range(n):
        assert len(adj[i]) in (2, 3), f"Vertex {i} has deg {len(adj[i])}"
    assert len(d2) <= max_def, f"|D2|={len(d2)} > {max_def}"
    assert (len(d2) % 2) == (n % 2), f"Parity violation: n={n}, |D2|={len(d2)}"
    d2_set = set(d2)
    for u in d2:
        assert not (adj[u] & d2_set), f"D2 not independent at {u}"

    for L in (3, 4, 5, 6):
        assert not has_cycle_len(adj, n, L), f"Forbidden C_{L} found!"

    c8 = has_cycle_len(adj, n, 8)
    if relax_level <= 1:
        assert not c8, "Forbidden C_8 found in relax<=1 witness!"

    c16 = has_cycle_len(adj, n, 16)
    c32 = has_cycle_len(adj, n, 32) if (not c16 and n >= 32) else False
    return {
        "n": n,
        "edges": len(edges),
        "d2_count": len(d2),
        "c8": c8,
        "c16": c16,
        "c32": c32,
    }


def run_cmd(args):
    res = subprocess.run([BIN] + args, capture_output=True, text=True, check=True)
    return res.stdout


def main():
    print("=== 1. EXACT UNSAT REGRESSION TESTS (n=29..33) ===")
    for n in (29, 30, 31, 32, 33):
        out = run_cmd(["--n", str(n), "--split", "8"])
        line = out.strip().splitlines()[0]
        print(" ", line)
        assert "status=UNSAT" in line, f"Unexpected SAT at n={n}!"

    print("\n=== 2. DIFFERENTIAL C_16 ORACLE VERIFICATION (20,000 edge checks at n=39) ===")
    out_c16 = run_cmd(["--n", "39", "--self-test-c16"]).strip()
    print(" ", out_c16)
    assert "mismatches=0" in out_c16 and "checks=20000" in out_c16, f"C16 self-test failed: {out_c16}"

    print("\n=== 3. POSITIVE SAT CONTROL TESTS (--relax 1 at n=35,37,38,39,40,41 & --relax 2 at n=40,41) ===")
    controls = [
        (35, 1, ["--n", "35", "--relax", "1", "--split", "8", "--shard-idx", "0", "--shard-total", "8"]),
        (37, 1, ["--n", "37", "--relax", "1", "--split", "10", "--shard-idx", "100", "--shard-total", "512"]),
        (38, 1, ["--n", "38", "--relax", "1", "--split", "10", "--shard-idx", "250", "--shard-total", "512"]),
        (39, 1, ["--n", "39", "--relax", "1", "--split", "10", "--shard-idx", "100", "--shard-total", "512"]),
        (40, 1, ["--n", "40", "--relax", "1", "--split", "10", "--shard-idx", "500", "--shard-total", "512"]),
        (41, 1, ["--n", "41", "--relax", "1", "--split", "12", "--shard-idx", "8500", "--shard-total", "20000"]),
        (40, 2, ["--n", "40", "--relax", "2", "--split", "6"]),
        (41, 2, ["--n", "41", "--relax", "2", "--split", "6"]),
    ]
    for n, rel, args in controls:
        out = run_cmd(args)
        header = out.strip().splitlines()[0]
        assert "status=SAT" in header, f"Control failed (not SAT): {header}"
        edges = parse_edges(out)
        assert edges is not None, "Missing WITNESS_EDGES"
        info = verify_witness_independent(n, edges, rel)
        print(
            f"  PASS control n={n} relax={rel}: |E|={info['edges']} |D2|={info['d2_count']} "
            f"C8={info['c8']} C16={info['c16']} C32={info['c32']} | {header}"
        )
        if rel == 1:
            assert info["c16"] or info["c32"], "Unexpectedly C16/C32-free!"

    print("\n=== 4. SHARD PARTITION INVARIANT CHECK (n=31 across 4 shards & n=35 across 8 shards) ===")
    for n_test, split_d, n_shards in [(31, 8, 4), (35, 10, 8)]:
        full_out = run_cmd(["--n", str(n_test), "--split", str(split_d)])
        full_nodes = int(re.search(r"nodes=(\d+)", full_out).group(1))
        full_c16 = int(re.search(r"c16_pruned=(\d+)", full_out).group(1))
        shard_nodes = 0
        shard_c16 = 0
        for s in range(n_shards):
            sout = run_cmd(["--n", str(n_test), "--split", str(split_d), "--shard-idx", str(s), "--shard-total", str(n_shards)])
            assert "status=UNSAT" in sout
            shard_nodes += int(re.search(r"nodes=(\d+)", sout).group(1))
            shard_c16 += int(re.search(r"c16_pruned=(\d+)", sout).group(1))
        print(
            f"  PASS {n_shards}-shard partition at n={n_test}: full_nodes={full_nodes}, "
            f"sum_shards_incl_prefix={shard_nodes}, full_c16={full_c16}, sum_shards_c16={shard_c16}"
        )
        assert shard_nodes >= full_nodes
        assert shard_c16 >= full_c16

    print("\nALL INDEPENDENT TESTS PASSED!")


if __name__ == "__main__":
    main()
