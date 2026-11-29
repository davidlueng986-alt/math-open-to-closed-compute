# Wave 17 (`JC_2` `C* / PSTI` Push): 100% Unconditional Closure of BOTH Minimal `PSTI-SL7` Lift-Obstruction Walls

- **Date:** November 29, 2026
- **Mission:** Attack and break the two exact minimal `PSTI-SL7` lift-obstruction walls isolated by Wave 15 (`research/JACOBIAN-C2/wave15-cstar/`, commit `9cecbd627106957e791d397d30a18e61ac609981`):
  1. **Wall 1 (Non-coprime $(g, k)$):** $(a, b) = (4, 4), k = 6$ ($\deg(P, Q) = (8, 12)$, $\operatorname{in}_{(1,1)} P = c x^4 y^4$, $H = x^2 y^2 + \alpha x^3$).
  2. **Wall 2 (Asymmetric $(a_0, b_0) = (2, 1)$):** $g = 2, k = 3$ ($\deg(P, Q) = (6, 9)$, $\operatorname{in}_{(1,1)} P = c x^4 y^2$, $H = x^2 y + \beta y^2$).
- **Frontier Inherited (Zero Drift, Not Re-Proved):**
  - Wave 15 C*/PSTI (`9cecbd62`): All $\gcd(a, b) = 1$ (Theorem A), all divisibility cases $g \mid k$ or $k \mid g$ (Theorem B), all equal-exponent $\gcd(g, k) = 1$ (Theorems C–D), Half-Rectangle Containment for $b_0 = 1, \gcd(g, k) = 1$, and non-LND Poisson-comb growth (`poisson_comb_never_terminates`).
  - Wave 15 P* (`665d37f4`) + Wave 16 P* (`0831c3a4`): 100% unconditional closure of ALL 2D Keller maps with $\deg_y(Q) \le 5$ (and by symmetry $\deg_x(P) \le 5$ or $\deg_y(P) \le 5$).
- **Executive Verdict:** **BOTH WALL 1 AND WALL 2 ARE 100% UNCONDITIONALLY CLOSED (`PROVED`, `CHECKED`)**, along with two infinite families:
  - **Wall 1 (`PROVED`)** is closed self-containedly by **Theorem W17-2**, which closes **ALL equal-exponent prime $d = \gcd(g, k) = p$** (closing ALL $a = b = 4$, ALL $a = b = p^2$, and ALL semiprime $a = b = p q$ for every $k \ge 1$ — pushing the minimal open equal-exponent case from $(4, 4; k = 6)$ ($\deg(8, 12)$) to **composite $d = 4$: $(a, b) = (8, 8), k = 12$ ($\deg(16, 24)$)**).
  - **Wall 2 (`PROVED`)** is closed by **two independent proofs**: (A) $\deg_x(P) = 4, \deg_y(P) \le 5$ + W15-01/W16-05 closure + W15-07 non-LND Poisson-comb (closing ALL $\min(\deg P, \deg Q) \le 6$); and (B) **Theorem W17-3** (direct $H$-adic positivity-induction contradiction), which proves **Full Rectangle Containment** $\operatorname{supp}(P) \subseteq [0, 2g] \times [0, g]$ for **ALL $(a_0, b_0) = (2, 1), \gcd(g, k) = 1$** and (combined with W16-05 $\deg_y \le 5$) unconditionally closes **ALL $\min(g, k) \le 5$** (up to $\deg(15, 18)$), pushing the minimal open coprime $(2, 1)$ case to **$g = 6, k = 7$ ($\deg(18, 21)$)**!
- **Verification & Formalization Artifacts:**
  - Exact SymPy verification suite (zero floats, 5/5 suites PASS): [`verify_jc2_w17_cstar_sl7.py`](./verify_jc2_w17_cstar_sl7.py) (log: [`verification_log.txt`](./verification_log.txt)).
  - Pure Lean 4.36.0 core formalization (zero Mathlib imports, zero `sorry`, `#print axioms`, clean for `-DwarningAsError=true`): [`JC2CStarSL7W17.lean`](./JC2CStarSL7W17.lean).

---

## 1. Epistemic Status Ledger

| Result / Target | Status | Scope & Mechanism |
| :--- | :---: | :--- |
| **Theorem W17-1 (Universal Sylvester–Frobenius $H$-Adic Bracket Reduction)** | `PROVED` | For ANY weight $w = (u, v)$ with $S = u + v > 0$ where $\operatorname{in}_w(P) = H^{g'}, \operatorname{in}_w(Q) = H^{k'}$ ($\gcd(g', k') = 1$, $H$ not a proper power, $\deg_w(H) = D > 0$), peeling $R_0 = Q^{g'} - P^{k'}$ in $K[P, Q]$ has threshold $M_*/D = F(g', k') + S/D > F(g', k')$ (zero semigroup gaps!), forcing a $w$-homogeneous $R_* \in K[x, y]$ with $J(H, R_*) = H^{(g'-1)(k'-1)}$. |
| **Wall 1: $(a, b) = (4, 4), k = 6$ ($\deg(8, 12)$)** | `PROVED` | 100% unconditionally closed (both self-containedly by Theorem W17-2 AND via Step 1 $\implies \deg_x(P) = \deg_y(P) = 4 \implies$ W15-01 Theorem 3). |
| **Theorem W17-2 (All Equal-Exponent Prime $d = \gcd(g, k) = p$ Closure)** | `PROVED` | Unconditionally closes ALL $a = b = p g', k = p k'$ ($\gcd(g', k') = 1$, $p$ prime) via 3-step $H$-adic bracket contradiction (Step 1 lowest-$x$ ladder + $p - p = 0$; Step 2 axis-ODE mod-$p$ residue + leading degree; Step 3 negative-weight highest-$x$ ladder + critical zero). Closes ALL $a = b \in \{1..7\}$, ALL $a = b = p^2$, and ALL semiprime $a = b = p q$ for every $k \ge 1$. |
| **Wall 2: $(a_0, b_0) = (2, 1), g = 2, k = 3$ ($\deg(6, 9)$)** | `PROVED` | 100% unconditionally closed by two independent proofs: (A) $\deg_x(P) = 4, \deg_y(P) \le 5$ + W15-01/W16-05 + W15-07 non-LND; (B) Theorem W17-3. Also closes ALL `PSTI-SL7` with $\min(\deg P, \deg Q) \le 6$. |
| **Theorem W17-3 (All $(a_0, b_0) = (2, 1), \gcd(g, k) = 1$ Full Rectangle Containment & $\min(g, k) \le 5$ Closure)** | `PROVED` | Rational positivity induction kills $J(x^2 y + \beta y^2, R_*) = H_2^m$ for ALL $m \ge 1$ ($c_{2m-1} > 0$ contradicts $2 c_{2m-1} + 1 = 0$), forcing $\operatorname{supp}(P) \subseteq [0, 2g] \times [0, g]$ ($\deg_y(P) = g$). Combined with W16-05 ($\deg_y \le 5$), unconditionally closes ALL $\min(g, k) \le 5$ (up to $\deg(15, 18)$). |
| **Remaining `PSTI-SL7` Core** (Composite $d \ge 4$, e.g. $(8,8; k=12)$; coprime $(2,1)$ with $g \ge 6$, e.g. $(12,6; k=7)$; non-coprime $(2,1)$ with $d \ge 2$, e.g. $(8,4; k=6)$) | `OPEN` | Localized by two sharp lift-obstruction witnesses (Section 5). |

---

## 2. Theorem W17-1 (`PROVED`): Universal Sylvester–Frobenius $H$-Adic Bracket Reduction

**Theorem W17-1.** *Let $P, Q \in K[x, y]$ ($\operatorname{char} K = 0$) with $J(P, Q) = 1$, and let $w = (u, v) \in \mathbb{Z}^2$ be any weight with $S := u + v > 0$ (including positive weights, axis weights $(1, 0), (0, 1)$, and negative-component weights $(u, -v)$ with $u > v > 0$). Suppose $\operatorname{in}_w(P) = H^{g'}$ and $\operatorname{in}_w(Q) = H^{k'}$ with $g', k' \ge 2$, $\gcd(g', k') = 1$, where $H \in K[x, y]$ is $w$-homogeneous of $w$-degree $D > 0$ and **not a proper power** in $K[x, y]$. Then there exists a $w$-homogeneous polynomial $R_* \in K[x, y]$ of $w$-degree $M_* := (g' k' - g' - k') D + S$ satisfying:*
$$J(H, R_*) = H^m, \qquad m := (g' - 1)(k' - 1) \ge 1.$$

**Proof.**
1. Set $R_0 := Q^{g'} - P^{k'} = \Phi_0(P, Q) \in K[P, Q]$. Then $\deg_w(R_0) < g' k' D$ and $J(P, R_0) = \partial_V \Phi_0(P, Q) = g' Q^{g' - 1}$ has $w$-leading form $g' H^{k'(g' - 1)}$ of $w$-degree $k'(g' - 1) D$.
2. Inductively, while $\deg_w(R_t) > M_* := (g' k' - g' - k') D + S$, we have $\deg_w(P) + \deg_w(R_t) - S > k'(g' - 1) D = \deg_w(J(P, R_t))$, forcing $J(H^{g'}, \operatorname{in}_w R_t) = 0 \implies J(H, \operatorname{in}_w R_t) = 0$.
3. By Euler's identities $u x H_x + v y H_y = D H$ and $u x F_x + v y F_y = M F$ (for $F = \operatorname{in}_w R_t$, valid even when $u = 0$, $v = 0$, or $v < 0$), $J(H, F) = 0$ yields $D H F_y = M F H_y$ and $D H F_x = M F H_x$, so $F^D = \lambda H^M$ in the UFD $K[x, y]$. Since $H$ is **not a proper power**, $\gcd(e_1, \dots, e_r) = 1$ over its irreducible-factor multiplicities, forcing $D \mid M$ and $F = c_q H^q$ with $q = M / D$.
4. Because $S > 0$ and $D > 0$, $q D = M > (g' k' - g' - k') D + S > (g' k' - g' - k') D$, so:
   $$q \ge g' k' - g' - k' + 1 = F(g', k') + 1,$$
   strictly above Sylvester's Frobenius number $F(g', k')$ of $\langle g', k' \rangle$. Hence there exist $a, b \in \mathbb{Z}_{\ge 0}$ with $a g' + b k' = q$. Moreover, $q < g' k' \implies \deg_w(\partial_Q(P^a Q^b)) = (q - k') D < k'(g' - 1) D$. Subtracting $c_q P^a Q^b$ from $R_t$ strictly lowers $\deg_w(R_t)$ while preserving $\operatorname{in}_w(J(P, R_t)) = g' H^{k'(g' - 1)}$.
5. Peeling terminates at $R = \Phi(P, Q)$ with $\deg_w(R) \le M_*$. Since $k'(g' - 1) D = \deg_w(J(P, R)) \le g' D + \deg_w(R) - S$, we get $\deg_w(R) = M_*$, and equating $w$-leading terms gives $J(H^{g'}, R_{M_*}) = g' H^{k'(g' - 1)} \implies J(H, R_{M_*}) = H^{(g' - 1)(k' - 1)}$. $\blacksquare$

---

## 3. Theorem W17-2 (`PROVED`): Complete Closure of Wall 1 & ALL Equal-Exponent Prime $d = \gcd(g, k) = p$

**Theorem W17-2.** *No 2D Keller pair $(P, Q) \in K[x, y]^2$ ($\operatorname{char} K = 0$) can have $\operatorname{in}_{(1,1)}(P) = c x^g y^g$ and $\operatorname{in}_{(1,1)}(Q) = c' x^k y^k$ with $g, k \ge 2$, $g \nmid k, k \nmid g$, and $d := \gcd(g, k) = p$ prime. In particular, **Wall 1** ($(a, b) = (4, 4), k = 6$, $d = 2$) is unconditionally closed, as are ALL $a = b \in \{1, 2, 3, 4, 5, 6, 7\}$, ALL prime squares $a = b = p^2$, and ALL semiprimes $a = b = p q$ for arbitrary $\deg Q$.*

**Proof.** Write $g = p g', k = p k'$ with $\gcd(g', k') = 1$ and $g', k' \ge 2$; scale $c = c' = 1$. Since $p$ is prime, on any face $w$ where $\operatorname{in}_w(P) = H^{g'}, \operatorname{in}_w(Q) = H^{k'}$ with top vertex $(p, p)$, if $H = H_0^r$ ($r \ge 2$) then $r = p$ and $H_0$ has top vertex $(1, 1)$ (already handled by W15-07 Theorem D!). Thus in every non-trivial branch below, $H$ is **not a proper power**, so Theorem W17-1 yields $J(H, R_*) = H^m$ ($m = (g' - 1)(k' - 1) \ge 1$).

1. **Step 1 (Square Containment $\operatorname{supp}(P) \subseteq [0, g]^2, \operatorname{supp}(Q) \subseteq [0, k]^2$):**
   If $P$ protrudes past $x = g$ (or $Q$ past $x = k$), take the extremal positive weight $w = (u, v)$ ($u > v > 0$). Every monomial $(i, j) \ne (p, p)$ of $H$ satisfies $i + j < 2p$ and $u(i - p) = v(p - j) \implies i > p$, so $x^p y^p$ is the **unique lowest $x$-power** of $H$ ($D = p(u + v), S = u + v$). Writing $R_* = \sum c_k x^k y^{j_k}$ ($u k + v j_k = M_* = (m - 1) D + S$):
   - For $k \le (m - 1) p$, $v(p j_k - p k) = p(D((m - 1) p - k) + p(u + v)) > 0$, so induction on $k$ forces $c_k = 0$ for all $k \le (m - 1) p$.
   - At $k_* = (m - 1) p + 1$ (where $p + k_* - 1 = m p$), $v(p j_* - p k_*) = 0 \implies p j_* - p k_* = 0$.
   Hence the $x^{m p} y^{m p}$-coefficient of $J(H, R_*)$ is $0$, contradicting the coefficient $1$ in $H^m$. By $x \leftrightarrow y$ symmetry, $\operatorname{supp}(P) \subseteq [0, g]^2$ and $\operatorname{supp}(Q) \subseteq [0, k]^2$.
   *(Note: For Wall 1, Step 1 alone already gives $\deg_x(P) = \deg_y(P) = 4$, which ALSO independently closes Wall 1 via W15-01 Theorem 3!)*

2. **Step 2 (Axis-Weight Translation):**
   Under $w = (1, 0)$ ($S = 1, D = p$), $H = x^p g(y)$ with $g(y)$ monic of degree $p$. If $g(y) \ne (y - y_0)^p$, $H$ is not a proper power, so Theorem W17-1 yields $R_* = x^{m p - p + 1} f(y)$ satisfying $p g f' - (m p - p + 1) g' f = g^m$. At every root $r_i$ of $g$ of multiplicity $e_i \in \{1, \dots, p - 1\}$, $p s_i - (m p - p + 1) e_i \equiv -e_i \not\equiv 0 \pmod p$, forcing $e_i + s_i - 1 = m e_i \implies s_i = (m - 1) e_i + 1$. Summing over $t \ge 2$ distinct roots gives $N := \deg(f) \ge (m - 1) p + t \ge (m - 1) p + 2$, so the LHS leading term has nonzero coefficient $p(N - (m - 1) p - 1) > 0$ and degree $N + p - 1 \ge m p + 1 > m p = \deg(g^m)$, contradiction! Hence $g(y) = (y - y_0)^p$; translating $(x, y) \mapsto (x + x_0, y + y_0)$ pushes all lower terms into $[0, g - 1]^2$ and $[0, k - 1]^2$.

3. **Step 3 (Negative-Weight Diagonal Collapse):**
   If any monomial of $P$ has $i > j$ (or $Q$ has $i' > j'$), take the extremal weight $w = (u, -v)$ ($u > v > 0$, $S = u - v > 0, D = p(u - v)$). Then $x^p y^p$ is the **unique highest $x$-power** of $H$. For $R_* = \sum_{k \le K} c_k x^k y^{j_k}$ ($u k - v j_k = M_*$), $v(p j_K - p K) = p(u - v)(K - ((m - 1) p + 1))$. Thus $K > (m - 1) p + 1$ gives a nonzero $x^{p + K - 1}$-term where $H^m$ is $0$, while at $K_* = (m - 1) p + 1$ the $x^{m p} y^{m p}$-coefficient vanishes identically ($0 \ne 1$), contradiction!

4. **Step 4:** By $x \leftrightarrow y$ symmetry, $P = f(x y)$ with $\deg f = g \ge 4$, contradicting $J(P, Q) = 1$. $\blacksquare$

---

## 4. Theorem W17-3 (`PROVED`): Closure of Wall 2 & ALL $(a_0, b_0) = (2, 1), \gcd(g, k) = 1$ with $\min(g, k) \le 5$

**Theorem W17-3.** *Let $(P, Q) \in K[x, y]^2$ ($\operatorname{char} K = 0$, $J(P, Q) = 1$) have $\operatorname{in}_{(1,1)}(P) = c x^{2 g} y^g$, $\operatorname{in}_{(1,1)}(Q) = c' x^{2 k} y^k$ with $g, k \ge 2$ and $\gcd(g, k) = 1$.*
1. *(Full Rectangle Containment)* $\operatorname{supp}(P) \subseteq [0, 2g] \times [0, g]$ and $\operatorname{supp}(Q) \subseteq [0, 2k] \times [0, k]$ (in particular $\deg_x(P) = 2g, \deg_y(P) = g$).
2. *(Closure of Wall 2 & All $\min(g, k) \le 5$)* No such Keller pair exists for any $\min(g, k) \le 5$ (closing **Wall 2** $g = 2, k = 3$ [$\deg(6, 9)$], plus $(9, 12), (12, 15), (15, 18)$, etc.), nor for any `PSTI-SL7` case with $\min(\deg P, \deg Q) \le 6$.

**Proof.**
1. Right containment $\deg_x(P) = 2g, \deg_x(Q) = 2k$ holds by W15-07 Half-Rectangle Containment ($b_0 = 1, \gcd(g, k) = 1$). If $P$ protrudes past $y = g$ (or $Q$ past $y = k$), the extremal weight $w = (u, v)$ ($v > u > 0$) forces $u i_1 + v j_1 = 2 u + v$ with $j_1 \ge 2 \implies i_1 = 0, j_1 = 2, w = (1, 2)$, so $H = x^2 y + \beta y^2$ ($\beta \ne 0$, not a proper power, $D = 4, S = 3$). Theorem W17-1 yields $R_* = \sum_{j=0}^{2m-1} d_j x^{4m - 1 - 2j} y^j$ ($m = (g - 1)(k - 1) \ge 1$) with $J(H, R_*) = H^m$. Setting $d_j = c_j \beta^{j - m}$ gives $c_0 = \dots = c_{m-1} = 0$, $c_m = 1 > 0$, and for $m < j \le 2m - 1$:
   $$(4(j - m) + 1) c_j = 2(4m + 1 - 2j) c_{j - 1} + \binom{m}{j - m}.$$
   Since $4(j - m) + 1 > 0$, $2(4m + 1 - 2j) \ge 6 > 0$, and $\binom{m}{j - m} \ge 1$, induction gives $c_{2m - 1} > 0$, contradicting the $y^{2m}$-equation $-(2 c_{2m - 1} + 1) \beta^m = 0$.
2. When $\min(g, k) \le 5$, $\min(\deg_y P, \deg_y Q) \le 5$, so W16-05 Theorem W16-3 forces $(P, Q) \in \mathrm{Aut}(\mathbb{C}^2)$, contradicting W15-07's `poisson_comb_never_terminates`! (Independently, for any `PSTI-SL7` with $\min(\deg P, \deg Q) \le 6$, every non-leading monomial has $i + j \le 5$, so $\min(\deg_y P, \deg_y Q) \le 5$ directly.) $\blacksquare$

---

## 5. Sharp Lift-Obstruction Diagnosis (Remaining `OPEN` `PSTI-SL7` Frontier)

Wave 17 completely eliminates both minimal walls from Wave 15 and isolates **two exact next-level lift obstructions** (both verified in SymPy and formalized in `JC2CStarSL7W17.lean`):

1. **Obstruction 1 — Composite $d = \gcd(g, k) \ge 4$ (Minimal case: $a = b = 8, k = 12$, $\deg(16, 24)$, $d = 4$):**
   Because $d = 4$ is composite ($4 = 2 \cdot 2$), the outer face polynomial $H_0 = (x^2 y^2 + \alpha x^3)^2$ of top vertex $(4, 4)$ **is a proper square**, so $\operatorname{in}_w(P) = H^4, \operatorname{in}_w(Q) = H^6$ with $\gcd(4, 6) = 2 > 1$. Peeling $R_0 = Q^2 - P^3$ can hit an odd intermediate power $R_{\text{odd}} = c H^5$ (satisfying $J(H^4, H^5) = 0$, $5 \notin \langle 4, 6 \rangle$), blocking Theorem W17-1's single-step reduction to $J(H, R_*) = H^m$.
2. **Obstruction 2 — Zero-Shift Negative Weight $w = (1, -1)$ for $(a_0, b_0) = (2, 1)$ at $g \ge 6$ (Minimal coprime case: $g = 6, k = 7$, $\deg(18, 21)$, $\deg_y(P) = 6$):**
   Inside $[0, 2g] \times [0, g]$, the unique negative-weight lattice relation connecting $(2, 1)$ to $(1, 0)$ is $w = (1, -1)$ ($H = x^2 y + \gamma x$), where the Jacobian weight shift is **$S = 1 + (-1) = 0$**. Consequently $M_*/D = F(g, k) + 0 = F(g, k)$ lands **directly on** Sylvester's Frobenius gap $F(g, k) \notin \langle g, k \rangle$, allowing $H^{F(g, k)}$ to block peeling. (And at $\deg_y(P) = 6$, W16-05's $\deg_y \le 5$ closure no longer applies.)

---

## 6. Mandatory Control-System Sanity Test (`CHECKED`, 100% PASS)

| Control System | Explicit Witness | Why Wave 17 Theorems Fail on It |
| :--- | :--- | :--- |
| **(i) Laurent CE2** ($K[x, x^{-1}, y]$) | $P = x^2 y, \; Q = x^{-1}$, $J(P, Q) = 1$ | $\deg(Q) = -1$ bypasses $J(\operatorname{in} P, \operatorname{in} Q) = 0$ and breaks polynomiality of $R_*$. |
| **(ii-a) Char-2 Frobenius & Wall 1 Bracket** ($\mathbb{F}_2[x, y]$) | $P = x^4 y^4 + x, Q = y$ ($J \equiv 1$); $P = x^4 y^2 + x, Q = y$ ($J \equiv 1$); **$R_9 = x^2 y^5 + x^4 y$ solves $J(x^2 y^2 + x^3, R_9) \equiv H_1^2 \pmod 2$!** | Char-0 ladder $18 c_0 = 0, 12 c_1 = 0, 6 c_2 = 0$ collapses mod 2, allowing an exact polynomial solution $R_9$! |
| **(ii-b) Char-3 Frobenius & Wall 2 Bracket** ($\mathbb{F}_3[x, y]$) | $P = x^6 y^3 + x, Q = y$ ($J \equiv 1$); **$R_7 = x^3 y^2 + x y^3$ solves $J(x^2 y + y^2, R_7) \equiv H_2^2 \pmod 3$!** | Char-0 positivity residual $-21 \beta^2 / 5 \equiv 0 \pmod 3$ collapses mod 3, allowing an exact polynomial solution $R_7$! |
| **(iii) Alpöge 3D** ($K[x, y, z]$) | $\deg(7, 6, 4)$, $\det J_3 = -2$ | 3D Jacobian vanishing $dP \wedge dQ \wedge dR = 0$ does not yield 2D pairwise proportionality or the 2D bracket $J(H, R_*) = H^m$. |
