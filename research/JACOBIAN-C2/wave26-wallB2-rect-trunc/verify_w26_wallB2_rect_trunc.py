"""
Wave 26 Track W26-06 (Core Wall B2):
Two-Sided Rectangle Confinement [0, aA] x [0, bA] & Corner (0, 0) Truncation
for V = x^a y^b (a > b >= 1, gcd(a, b) = 1, all k >= 2, specifically k >= 6).

100% exact SymPy / rational / integer arithmetic (ZERO floats).
"""

import sympy as sp
from math import isqrt
from sympy import symbols, Rational, Integer, Poly, diff, expand, simplify, igcd

x, y, c = symbols('x y c')


def jacobian(f, g):
    return expand(diff(f, x) * diff(g, y) - diff(f, y) * diff(g, x))


print("=== W26-06 EXACT ZERO-FLOAT VERIFICATION SUITE (WALL B2: RECTANGLE CONFINEMENT & 4-EDGE TRUNCATION) ===")

# ----------------------------------------------------------------------
# 1. Theorem 1 & 2: Logarithmic Jacobian Identity for (b,-a) and (-b,a) faces
# ----------------------------------------------------------------------
print("\n[1] Verifying exact logarithmic-Jacobian identity on (b,-a) and (-b,a) faces...")
for (a_v, b_v) in [(2, 1), (3, 1), (3, 2), (5, 2)]:
    V_expr = x**a_v * y**b_v
    V_sym = symbols('V_sym')
    phi_fn = sp.Function('phi')(V_sym)
    psi_fn = sp.Function('psi')(V_sym)
    # Test on explicit (i1, j1) and (i2, j2)
    i1, j1, i2, j2 = Integer(3), Integer(1), Integer(2), Integer(2)
    F_expr = x**i1 * y**j1 * phi_fn.subs(V_sym, V_expr)
    G_expr = x**i2 * y**j2 * psi_fn.subs(V_sym, V_expr)
    J_FG = simplify(diff(F_expr, x) * diff(G_expr, y) - diff(F_expr, y) * diff(G_expr, x))
    M1 = b_v * i1 - a_v * j1
    M2 = b_v * i2 - a_v * j2
    expected = x**(i1 + i2 - 1) * y**(j1 + j2 - 1) * (
        (i1 * j2 - i2 * j1) * phi_fn * psi_fn
        + M1 * V_sym * phi_fn * diff(psi_fn, V_sym)
        - M2 * V_sym * diff(phi_fn, V_sym) * psi_fn
    )
    assert simplify(J_FG - expected.subs(V_sym, V_expr)) == 0, f"Log-Jacobian failed for {(a_v, b_v)}"
    # Verify Case 2 of Theorem 4: J(phi(V), x*y*psi(V)) = (a - b)*V*phi'(V)*psi(V) (divisible by V!)
    J_diag = simplify(
        diff(phi_fn.subs(V_sym, V_expr), x) * diff(x * y * psi_fn.subs(V_sym, V_expr), y)
        - diff(phi_fn.subs(V_sym, V_expr), y) * diff(x * y * psi_fn.subs(V_sym, V_expr), x)
    )
    expected_diag = ((a_v - b_v) * V_sym * diff(phi_fn, V_sym) * psi_fn).subs(V_sym, V_expr)
    assert simplify(J_diag - expected_diag) == 0, f"Upper-diagonal obstruction identity failed for {(a_v, b_v)}"
print("[PASS] 1/6: Exact (b,-a) & (-b,a) Jacobian identities and V-divisibility obstruction verified.")

# ----------------------------------------------------------------------
# 2. Theorem 2: Exact Corner (0,0) & (1,0)/(0,1) Derivative Compatibility
# ----------------------------------------------------------------------
print("\n[2] Verifying exact corner (0,0), (1,0), (0,1) compatibility identities...")
p00, p10, p01, p20, p11, p02 = symbols('p00 p10 p01 p20 p11 p02')
q00, q10, q01, q20, q11, q02 = symbols('q00 q10 q01 q20 q11 q02')
P_loc = p00 + p10*x + p01*y + p20*x**2 + p11*x*y + p02*y**2
Q_loc = q00 + q10*x + q01*y + q20*x**2 + q11*x*y + q02*y**2
J_loc = Poly(jacobian(P_loc, Q_loc), x, y)
assert J_loc.coeff_monomial((0, 0)) == p10*q01 - p01*q10
assert J_loc.coeff_monomial((1, 0)) == 2*p20*q01 + p10*q11 - p11*q10 - 2*p01*q20
assert J_loc.coeff_monomial((0, 1)) == p11*q01 + 2*p10*q02 - 2*p02*q10 - p01*q11
print("[PASS] 2/6: Corner (0,0), (1,0), and (0,1) compatibility identities verified.")

# ----------------------------------------------------------------------
# 3. Theorem 3, 4 & 5: Exact Strip-Truncation DOF Formula E_s - V_s = s^2 - (a+b)(A+B)
#    and Upper-Left Homothety / Bottom Approximate-Root Lock across Target Cases
# ----------------------------------------------------------------------
print("\n[3] Verifying exact strip-depth crossover s* and boundary locks for V=x^2y (k=6,7,8) & V=x^3y (k=6)...")
targets = [
    (2, 1, 1, 2, 3),
    (2, 1, 2, 2, 3),
    (2, 1, 4, 2, 3),
    (2, 1, 6, 2, 3),
    (2, 1, 7, 2, 3),
    (2, 1, 8, 2, 3),
    (3, 1, 1, 2, 3),
    (3, 1, 2, 2, 3),
    (3, 1, 6, 2, 3),
]
summary_rows = []
for (a_v, b_v, k_v, r_v, e_v) in targets:
    assert a_v > b_v >= 1 and igcd(a_v, b_v) == 1 and igcd(r_v, e_v) == 1
    A_v, B_v = k_v * r_v, k_v * e_v
    D_v = (a_v + b_v) * k_v
    # Verify exact identity E_s - V_s == s^2 - (a+b)*(A+B) for ALL 1 <= s <= b*A
    for s in range(1, b_v * A_v + 1):
        vP = (a_v * A_v + 1) * (b_v * A_v + 1) - (a_v * A_v - s) * (b_v * A_v - s) - 1
        vQ = (a_v * B_v + 1) * (b_v * B_v + 1) - (a_v * B_v - s) * (b_v * B_v - s) - 1
        V_s = vP + vQ
        E_s = (a_v * (A_v + B_v)) * (b_v * (A_v + B_v)) - (a_v * (A_v + B_v) - s) * (b_v * (A_v + B_v) - s)
        assert E_s - V_s == s**2 - (a_v + b_v) * (A_v + B_v), f"Identity failed at {(a_v,b_v,k_v,s)}"
    # Compute exact s* = isqrt((a+b)*(A+B)) + 1 (if <= b*A)
    thresh = (a_v + b_v) * (A_v + B_v)
    s_star_val = isqrt(thresh) + 1
    fits_in_rect = (s_star_val <= b_v * A_v)
    ul_hom = ((a_v - b_v - 1) * r_v <= e_v)
    bot_lock_P = max(0, a_v * A_v - (r_v - 1) * D_v)
    bot_lock_Q = max(0, a_v * B_v - (e_v - 1) * D_v)
    shell_surplus = (a_v + b_v) * k_v * (r_v + e_v + 1) - 9
    summary_rows.append((a_v, b_v, k_v, A_v, B_v, (a_v+b_v)*k_v, ul_hom, bot_lock_P, bot_lock_Q, shell_surplus, s_star_val, fits_in_rect))
    print(f"  V=x^{a_v}y^{b_v}, k={k_v}, (A,B)=({A_v},{B_v}), gcd={(a_v+b_v)*k_v}: "
          f"UL_hom={ul_hom}, bot_lock=({bot_lock_P},{bot_lock_Q}), "
          f"s1_surplus=+{shell_surplus}, s*={s_star_val} (<=bA={b_v*A_v}: {fits_in_rect})")
print("[PASS] 3/6: Exact strip-truncation identity E_s - V_s = s^2 - (a+b)(A+B) verified across all target cases.")

# ----------------------------------------------------------------------
# 4. Explicit Universal 4-Edge Polynomial Boundary Survivor Family (All k >= 2, b >= 1, r=2, e=3)
# ----------------------------------------------------------------------
print("\n[4] Verifying explicit 4-edge polynomial boundary survivors at V=x^2y (k=6,7,8) & V=x^3y (k=6)...")
h0_s = x + x**2
l0_s = x**3
h1_s = Rational(8, 3) * x
l1_s = 1 - 2*x + 4*x**2
f0_s = y**2
g0_s = y - Rational(4, 3)*y**2 + y**3
f1_s = expand(1 + Rational(8, 3)*y + Rational(1, 18)*y*diff(f0_s, y))
g1_s = expand(-Rational(37, 18)*y + 4*y**2 + Rational(1, 18)*y*diff(g0_s, y))
assert expand(diff(h0_s, x)*l1_s - h1_s*diff(l0_s, x) - 1) == 0
assert expand(f1_s*diff(g0_s, y) - diff(f0_s, y)*g1_s - 1) == 0

for (a_v, b_v, k_v) in [(2, 1, 2), (2, 1, 6), (2, 1, 7), (2, 1, 8), (3, 1, 2), (3, 1, 6)]:
    A_v, B_v = 2 * k_v, 3 * k_v
    V_expr = x**a_v * y**b_v
    P_surv = expand(V_expr**A_v + f0_s + x*f1_s + h0_s + y*h1_s - (x + Rational(8, 3)*x*y))
    Q_surv = expand(V_expr**B_v + g0_s + x*g1_s + l0_s + y*l1_s - (y - 2*x*y))
    p_pl = Poly(P_surv, x, y)
    q_pl = Poly(Q_surv, x, y)
    # Rectangle confinement
    assert all(0 <= i <= a_v*A_v and 0 <= j <= b_v*A_v for (i, j) in p_pl.monoms())
    assert all(0 <= i <= a_v*B_v and 0 <= j <= b_v*B_v for (i, j) in q_pl.monoms())
    # Top & right edges are exact V^A, V^B
    assert [m for m in p_pl.monoms() if m[1] == b_v*A_v] == [(a_v*A_v, b_v*A_v)]
    assert [m for m in p_pl.monoms() if m[0] == a_v*A_v] == [(a_v*A_v, b_v*A_v)]
    # Left, bottom, corner J == 1
    J_surv = jacobian(P_surv, Q_surv)
    assert expand(J_surv.subs(x, 0) - 1) == 0
    assert expand(J_surv.subs(y, 0) - 1) == 0
    assert J_surv.subs({x: 0, y: 0}) == 1
    # Lower-right (b,-a) and upper-left (-b,a) homotheties
    MP = max(b_v*i - a_v*j for (i, j) in p_pl.monoms())
    MQ = max(b_v*i - a_v*j for (i, j) in q_pl.monoms())
    WP = max(-b_v*i + a_v*j for (i, j) in p_pl.monoms())
    WQ = max(-b_v*i + a_v*j for (i, j) in q_pl.monoms())
    assert MP == 2 * b_v and MQ == 3 * b_v and MP * 3 == MQ * 2
    assert WP == 2 * a_v and WQ == 3 * a_v and WP * 3 == WQ * 2 and WP + WQ > a_v - b_v
    # Verify J_surv != 1 globally (interior cross-terms survive!)
    assert expand(J_surv - 1) != 0
print("[PASS] 4/6: Explicit 4-edge polynomial boundary survivors verified for V=x^2y (k=2,6,7,8) & V=x^3y (k=2,6).")

# ----------------------------------------------------------------------
# 5. Mandatory 4-Way Control-System Sanity Tests
# ----------------------------------------------------------------------
print("\n[5] Running 4-Way Control-System Sanity Tests...")

# Control 1: Laurent CE_2: P_m = (x^{2m+1} y)^2 + x^{-m}, Q_m = -2/(3m)*((x^{2m+1} y)^3 + 3/2 * x^{m+1} y)
for m_v in [1, 2, 3]:
    a_m, b_m = 2*m_v + 1, 1
    Pm = (x**a_m * y)**2 + x**(-m_v)
    Qm = -Rational(2, 3*m_v) * ((x**a_m * y)**3 + Rational(3, 2) * x**(m_v + 1) * y)
    assert simplify(diff(Pm, x)*diff(Qm, y) - diff(Pm, y)*diff(Qm, x) - 1) == 0
    # Verify exact escape mechanisms:
    # (i) x-exponent -m < 0 leaks outside [0, aA]x[0, bA]
    # (ii) w_down = (1, -a_m) has M_P = 0, M_Q = 0 (escapes Theorem 3!)
    p_exps = [(2*a_m, 2), (-m_v, 0)]
    q_exps = [(3*a_m, 3), (m_v + 1, 1)]
    assert min(i for (i, j) in p_exps) == -m_v < 0
    assert max(b_m*i - a_m*j for (i, j) in p_exps) == 0
    assert max(b_m*i - a_m*j for (i, j) in q_exps) == 0
    # (iii) Upper-left edge w = (-2, 5m+2) hits w(Pm)+w(Qm) = 5m == q - p (escapes Theorem 4 because q = 5m+2 > 4m+2 = aA!)
    p_w, q_w = 2, 5*m_v + 2
    wP = max(-p_w*i + q_w*j for (i, j) in p_exps)
    wQ = max(-p_w*i + q_w*j for (i, j) in q_exps)
    assert wP == 2*m_v and wQ == 3*m_v and wP + wQ == q_w - p_w and q_w > 2*a_m
print("  [CONTROL 1 PASS] Laurent CE_2 (m=1,2,3): J=1 exact; cleanly escapes via x=-m<0, M_P=M_Q=0, q=5m+2>aA.")

# Control 2: Char-p Frobenius: P = x + (x^2 y)^{2p}, Q = y + (x^2 y)^{3p} in F_p[x, y]
for p_val in [2, 3, 5]:
    P_fp = x + (x**2 * y)**(2 * p_val)
    Q_fp = y + (x**2 * y)**(3 * p_val)
    J_fp = jacobian(P_fp, Q_fp)
    assert Poly(J_fp - 1, x, y, modulus=p_val) == 0
    # Verify exact escape: rectangle-confined in [0, 4p]x[0, 2p] and [0, 6p]x[0, 3p],
    # yet M_P = 1, M_Q = 0 (escapes Theorem 3!) and W_P = 0, W_Q = 2 (escapes Theorem 4!)
    p_mon = Poly(P_fp, x, y).monoms()
    q_mon = Poly(Q_fp, x, y).monoms()
    assert all(0 <= i <= 4*p_val and 0 <= j <= 2*p_val for (i, j) in p_mon)
    assert all(0 <= i <= 6*p_val and 0 <= j <= 3*p_val for (i, j) in q_mon)
    assert max(i - 2*j for (i, j) in p_mon) == 1 and max(i - 2*j for (i, j) in q_mon) == 0
    assert max(-i + 2*j for (i, j) in p_mon) == 0 and max(-i + 2*j for (i, j) in q_mon) == 2
print("  [CONTROL 2 PASS] Char-p Frobenius (p=2,3,5): J=1 mod p inside rectangle; cleanly escapes Thms 3 & 4 mod p.")

# Control 3: Tame Polynomial Automorphism Control (single-factor top form, b=0)
P_tame = x + y**2
Q_tame = y + (x + y**2)**2
J_tame = jacobian(P_tame, Q_tame)
assert J_tame == 1
assert expand(J_tame.subs(x, 0) - 1) == 0
assert expand(J_tame.subs(y, 0) - 1) == 0
assert J_tame.subs({x: 0, y: 0}) == 1
print("  [CONTROL 3 PASS] Tame automorphism (x+y^2, y+(x+y^2)^2): J=1 exact; satisfies Thm 2, escapes b>=1.")

# Control 4: Balanced s=2 Top Form (V = x*y, a=b=1) vs Unbalanced (a > b >= 1)
p_s, q_s = symbols('p_s q_s')
assert simplify(diff(x*y, x)*diff(x**p_s*y**q_s, y) - diff(x*y, y)*diff(x**p_s*y**q_s, x)).subs(q_s, p_s) == 0
for (a_v, b_v, N_v) in [(2, 1, 3), (3, 1, 2), (3, 2, 4)]:
    V_e = x**a_v * y**b_v
    F_e = x**(a_v*N_v + 1) * y**(b_v*N_v + 1)
    assert expand(jacobian(V_e, F_e) - (a_v - b_v) * V_e**(N_v + 1)) == 0
print("  [CONTROL 4 PASS] Balanced V=xy collapses (a-b=0) vs Unbalanced V=x^a y^b (a-b>0) defect witness verified.")

# ----------------------------------------------------------------------
# 6. Bonus Check: Exact Upper-Left Dicritical Window for V = x^3 y at (r,e) = (2,3), k = 6
# ----------------------------------------------------------------------
print("\n[6] Checking upper-left dicritical window for V=x^3y, (r,e)=(2,3), k=6...")
dicrit_pairs = []
for p_w in range(1, 13):
    for q_w in range(3*p_w + 1, 37):
        if igcd(p_w, q_w) == 1 and 30*(q_w - 3*p_w) <= q_w - p_w:
            dicrit_pairs.append((p_w, q_w, q_w - 3*p_w, q_w - p_w))
print(f"  V=x^3y, k=6, (r,e)=(2,3): primitive (-p,q) with (A+B)(qb-pa) <= q-p and q<=aA: {dicrit_pairs}")
assert dicrit_pairs == [], f"Unexpected dicritical pairs: {dicrit_pairs}"
print("[PASS] 6/6: SURPRISE DISCOVERY! Even for V=x^3y, (r,e)=(2,3), k=6, ZERO primitive (-p,q) exist in the dicritical window!")
print("\n=== ALL 6/6 W26-06 EXACT ZERO-FLOAT VERIFICATIONS PASSED 100% ===")
