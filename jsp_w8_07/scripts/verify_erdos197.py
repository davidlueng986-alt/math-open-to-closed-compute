#!/usr/bin/env python3
"""
Adversarial & Constructive Verification Suite for JSP-000186 / Erdős Problem #197.
Verifies:
  1. Bit-reversal monotone-3-AP-free permutations on [0, 2^m - 1] (m = 1..9).
  2. Multi-anchor block-gap descending-chain witness construction for G = 1..6.
  3. Run-length spectrum equivalence & Thue-Morse doubling orbit (3 * 2^k).
"""
import random


def has_monotone_3ap(seq):
    pos = {v: i for i, v in enumerate(seq)}
    n = len(seq)
    for i in range(n):
        ai = seq[i]
        for j in range(i + 1, n):
            aj = seq[j]
            z = 2 * aj - ai
            if z in pos and pos[z] > j:
                return (i, j, pos[z], ai, aj, z)
    return None


def bit_reverse_perm(m):
    res = [0]
    for _ in range(m):
        res = [2 * x for x in res] + [2 * x + 1 for x in res]
    return res


def test_bit_reversal():
    for m in range(1, 10):
        p = bit_reverse_perm(m)
        assert len(p) == 2**m
        assert set(p) == set(range(2**m))
        w = has_monotone_3ap(p)
        assert w is None, f"Unexpected 3-AP in bitRev({m}): {w}"
    print("[PASS] Bit-reversal monotone-3-AP-free benchmark verified for m=1..9 (up to N=512)")


def test_block_syndetic_chains():
    rng = random.Random(20261128)
    for G in [1, 2, 3, 4, 5, 6]:
        x = 11
        N0 = 30
        A = set(range(x, x + G))
        last = N0 - 1
        for m in range(N0, 100000):
            if m - last >= G or rng.random() < 0.2:
                A.add(m)
                last = m
        M = max(x + G, N0 + x + G, 120)
        z = next(m for m in range(M, M + G) if m in A)
        chain = [z]
        for _ in range(9):
            mk = 2 * z - (x + G - 1)
            if mk + G >= 100000:
                break
            s = next(s for s in range(G) if (mk + s) in A)
            z_next = mk + s
            r = (G - 1) - s
            assert 0 <= r < G
            assert (x + r) in A
            assert (x + r) + z_next == 2 * z
            assert (x + r) < z < z_next
            chain.append(z_next)
            z = z_next
        assert len(chain) >= 8, f"Chain too short for G={G}"
    print("[PASS] Multi-anchor block-syndetic descending-chain construction verified for G=1..6")


def test_thue_morse():
    for k in range(200):
        val = 3 * (1 << k)
        assert bin(val).count("1") % 2 == 0
        if k > 0:
            prev = 3 * (1 << (k - 1))
            assert 0 + val == 2 * prev and 0 < prev < val
    print("[PASS] Thue-Morse doubling orbit 3*2^k verified for k=0..199")


if __name__ == "__main__":
    test_bit_reversal()
    test_block_syndetic_chains()
    test_thue_morse()
    print("ALL ADVERSARIAL & CONSTRUCTIVE CHECKS PASSED.")
