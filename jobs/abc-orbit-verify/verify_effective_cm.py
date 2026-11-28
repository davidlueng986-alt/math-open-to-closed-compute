#!/usr/bin/env python3
"""Exact checks for orbit-to-S-integral and orbit-to-elliptic-point identities."""
from fractions import Fraction
from math import gcd, isqrt, prod
import json


def kernel_decomposition(value, exponent):
    """Return K, w with value = K * w**exponent and K exponent-free."""
    n = value
    kernel = root = 1
    p = 2
    while p * p <= n:
        valuation = 0
        while n % p == 0:
            n //= p
            valuation += 1
        quotient, remainder = divmod(valuation, exponent)
        kernel *= p**remainder
        root *= p**quotient
        p += 1 if p == 2 else 2
    return kernel * n, root


def iterates(a, b, through):
    d, c = a - b, a + b
    result = [(d, c)]
    for _ in range(through):
        d, c = 2*d*d - c*c, c*c
        result.append((d, c))
    return result


def count_points(p, twist):
    rhs = lambda x: (x**3 - 8*twist*x*x + 8*twist*twist*x) % p
    return 1 + sum(y*y % p == rhs(x) for x in range(p) for y in range(p))


def valuation(n, p):
    assert n != 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def double_x(numerator, denominator):
    a, b = numerator, denominator
    top = (a*a - 8*b*b)**2
    bottom = 4*a*b*(a*a - 8*a*b + 8*b*b)
    assert top and bottom
    d = gcd(top, bottom)
    return top//d, bottom//d


def verify_height_gap():
    """Check the bounded-height part of the global canonical-height gap."""
    counts = {1: 0, 2: 0}
    for a in range(-32, 33):
        for b in range(1, 33):
            if not a or gcd(a, b) != 1:
                continue
            x, y = a, b
            for k in (1, 2):
                x, y = double_x(x, y)
                if max(abs(x), abs(y))**3 >= 2**(14 + 3*4**(k-1)):
                    counts[k] += 1
                    break
            else:
                raise AssertionError((a, b))
    assert 33**12 > 2**59
    # These two inequalities verify the logarithmic tail cutoff at j=5.
    assert 3**5 < 2**8
    assert 3**224 > 2**162 * 123**27
    return counts


def multiply_mod(n, P, a, b, p):
    Q = None
    for _ in range(n):
        if Q is None:
            Q = P
            continue
        if P is None:
            return None
        x, y = Q
        xx, yy = P
        if x == xx and (y+yy) % p == 0:
            Q = None
            continue
        if x == xx:
            slope = (3*x*x + 2*a*x + b) * pow(2*y, -1, p) % p
        else:
            slope = (yy-y) * pow(xx-x, -1, p) % p
        x_out = (slope*slope - a - x - xx) % p
        Q = x_out, (slope*(x-x_out) - y) % p
    return Q


def verify_early_primitivity():
    states = iterates(1, 2, 4)
    # The canonical-height comparison leaves only these prime divisors of n.
    witnesses = {2: {3: 5, 5: 79}, 3: {3: 5, 5: 79}, 4: {3: 5, 5: 29, 7: 13}}
    rows = []
    for j, checks in witnesses.items():
        old_d, C = states[j-2]
        d = states[j][0]
        kernel, w = kernel_decomposition(abs(d), 2)
        t = kernel if d > 0 else -kernel
        assert t % 3 == 2
        u, v = Fraction(8*t*old_d**2, C**2), Fraction(8*t*t*old_d*w, C**3)
        for n, p in checks.items():
            assert all(p % q for q in range(2, isqrt(p)+1))
            assert gcd(2*t*C, p) == 1
            a, b = -8*t % p, 8*t*t % p
            points = [None] + [(x, y) for x in range(p) for y in range(p)
                               if (y*y-x**3-a*x*x-b*x) % p == 0]
            U = u.numerator * pow(u.denominator, -1, p) % p
            V = v.numerator * pow(v.denominator, -1, p) % p
            assert (U, V) in points
            image = {multiply_mod(n, P, a, b, p) for P in points}
            assert (U, V) not in image
            rows.append({'index': j, 'twist': t, 'divisor': n, 'good_prime': p,
                         'group_size': len(points), 'image_size': len(image)})
    return rows


def verify():
    point_counts = {p: [count_points(p, t) for t in range(1, p)] for p in (3, 5, 7)}
    assert point_counts == {3: [6, 2], 5: [6]*4, 7: [8]*6}
    for p in (5, 7):
        assert all((8*x**4 - 8*x*x + 1) % p for x in range(p))

    cubes_and_higher = square_twists = 0
    for c0 in range(3, 18, 2):
        for a in range(1, (c0+1)//2):
            b = c0-a
            if gcd(a, b) != 1:
                continue
            states = iterates(a, b, 3)
            n = c0
            seed_primes = []
            for p in range(2, c0 + 1):
                if n % p == 0:
                    seed_primes.append(p)
                    while n % p == 0:
                        n //= p
            seed_rad = prod(seed_primes)
            for j in (1, 2, 3):
                d, c = states[j]
                prev_d, prev_c = states[j-1]
                assert c == c0**(2**j)
                assert gcd(d, c0) == gcd(prev_d, prev_c) == 1
                for m in (3, 4, 5, 6, 7):
                    k, w = kernel_decomposition(abs(d), m)
                    sign = 1 if d > 0 else -1
                    r = -(2**j) % m
                    twist_kernel, twist_root = kernel_decomposition(c0**r, m)
                    x = Fraction(prev_d, prev_c)
                    y = Fraction(w*twist_root, c0**((2**j+r)//m))
                    assert abs(d) == k*w**m
                    assert twist_kernel <= seed_rad**(m-1)
                    assert 2*x*x-1 == sign*k*twist_kernel*y**m
                    cubes_and_higher += 1

                if j < 2:
                    continue
                old_d, C = states[j-2]
                k, w = kernel_decomposition(abs(d), 2)
                t = k if d > 0 else -k
                X = Fraction(old_d**2, C*C)
                Y = Fraction(old_d*w, C**3)
                u, v = 8*t*X, 8*t*t*Y
                assert X.denominator == C*C
                assert 8*X**3 - 8*X*X + X == t*Y*Y
                assert v*v == u**3 - 8*t*u*u + 8*t*t*u
                assert v != 0 and gcd(t, 35*c0) == 1
                for p in seed_primes:
                    assert valuation(u.denominator, p) == 2*valuation(C, p)
                    assert valuation(v.denominator, p) == 3*valuation(C, p)
                square_twists += 1

    selected = []
    for j, (d, _) in enumerate(iterates(1, 2, 8)):
        if j == 0:
            continue
        assert d % 3 == 2
        if j in (2, 3):
            k, w = kernel_decomposition(abs(d), 2)
            t = k if d > 0 else -k
            assert t % 3 == 2
            selected.append({'index': j, 'signed_twist': t, 'square_factor_root': w})
    return {
        'c0_domain': 'odd 3..17, 0<a<b, gcd(a,b)=1',
        'superelliptic_identities': cubes_and_higher,
        'signed_square_kernel_elliptic_identities': square_twists,
        'good_reduction_counts_by_nonzero_twist_residue': point_counts,
        'seed_1_2_3_examples': selected,
        'small_rational_x_height_certificates_by_doublings': verify_height_gap(),
        'early_index_primitivity_witnesses': verify_early_primitivity(),
        'scope': 'Exact finite checks used by the written all-index primitivity proof.',
    }


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
