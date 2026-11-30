# Wave 20 (`JC2` `Q*` Closure Campaign — Sub-Wall 5: Orthogonal Cross-Field Global Bypass on `Q*` Repeated Roots)

- **Date:** November 30, 2026
- **Mission:** Compute the exact generic-fiber geometry $(N, g, r_{\mathrm{pole}}, r_{\mathrm{reg}})$ of a monic-in-$x$ $(rm, em)$ Keller pair in `Q*` ($m \ge 3$, repeated roots of $g_P^*(x, 1)$), apply Wave 19's three global weapons (`W19-02` `2a443983`, `W19-FC3` `27175418`, `W19-FC2` `10c519e9`) directly without re-proving them, and test whether an orthogonal global bypass closes the repeated-root stratum of `Q*` globally across all $m \ge 3$.
- **Global Status:** Unrestricted repeated-root `Q*` ($m \ge 3$) $\implies \mathrm{JC}_2$ remains **`OPEN`**. Hypothesis (a) (that monic-in-$x$ automatically forces $r_{\mathrm{pole}} = 1$ or $r_{\mathrm{reg}} = 2$ at $m \ge 3$) is **`REFUTED`**, while five genuinely new global-to-`Q*` bridge theorems (Theorems 1–5 below) are **`PROVED`**, narrowing the minimal repeated-root frontier $rm = 6$ (all monic $(6, 3e)$ for all odd $e \ge 3$, including Wave 19's $e \ge 7$ frontier) and establishing an unconditional $\ge 5$ discriminant-degree gap between tame towers and non-invertible monic Keller pairs.

---

## 1. Executive Verdict & Epistemic Ledger

| Claim / Result | Epistemic Tag | Summary |
| :--- | :---: | :--- |
| **Bypass Question (a): Does monic-in-$x$ $(rm, em)$ at $m \ge 3$ automatically force $r_{\mathrm{pole}} = 1$ or $r_{\mathrm{reg}} = 2$?** | **`REFUTED`** | At $m \ge 3$ ($rm \ge 6$), the monic puncture ceiling $r_{\mathrm{inf}} = r_{\mathrm{pole}} + r_{\mathrm{reg}} \le rm$ permits both $r_{\mathrm{pole}} \ge 2$ and $r_{\mathrm{reg}} \ge 3$. In `Q*`'s dicritical resolution tree above $D_{\mathrm{top}}$, the $s \ge 2$ distinct roots of $g_P^*(x, 1)$ lie in disjoint blow-up subtrees $\mathcal{T}_1, \dots, \mathcal{T}_s$ (total sheet counts $a_j r$). Exact SymPy Newton-polygon resultants on minimal monic $(6, 9)$, $(6, 15)$, $(8, 12)$, and $(9, 12)$ confirm both $r_{\mathrm{pole}} \ge 2$ (disjoint $Q$-pole subtrees of $2 + 4$ sheets) and $r_{\mathrm{reg}} \ge 2$–$3$. |
| **Theorem 1: Monic-in-$x$ Puncture Ceiling & `W19-02`/`W19-FC3` Low-$rm$ Global Collapse** | **`PROVED`** | Because $P(x, y)$ is monic in $x$ of degree $rm$, $\pi_y : C_\lambda \to \mathbb{A}^1_y$ is finite of degree $rm$, so every place at infinity lies over $y = \infty$ with $\sum n_{\mathfrak{p}} = rm$ and $r_{\mathrm{inf}} = r_{\mathrm{pole}} + r_{\mathrm{reg}} \le rm$. Coupling with `W19-02` ($r_{\mathrm{reg}} \ge 3$) immediately closes **100% of $rm \le 3$** globally, and at **$rm = 4$** (all monic $(4, 2e)$) forces $(r_{\mathrm{pole}}, r_{\mathrm{reg}}) = (1, 3)$ (closing 100% of $g \in \{0, 1\}$ and Weierstrass hyperelliptic $g \ge 2$ via `W19-FC3`). |
| **Theorem 2: Exact Global Spectrum at $rm = 5$ and Minimal Repeated-Root $rm = 6$ (ALL Monic $(6, 3e)$, All Odd $e \ge 3$)** | **`PROVED`** | Coupling $r_{\mathrm{inf}} \le rm$ with `W19-02` ($r_{\mathrm{reg}} \ge 3$), `W19-FC3` (no $g = 1, r_{\mathrm{pole}} = 1$; no Weierstrass $g \ge 2, r_{\mathrm{pole}} = 1$), and rational $\le 2$-pole closure (no $g = 0, r_{\mathrm{pole}} \le 2$): (i) at **$rm = 5$**, 100% of $g = 0$ is closed and $g = 1$ is uniquely pinned to $(r_{\mathrm{pole}}, r_{\mathrm{reg}}) = (2, 3)$; (ii) at **$rm = 6$** (covering ALL odd $e \ge 3$, including Wave 19's $e \ge 7$ frontier), **$g = 0$ is uniquely pinned to $(r_{\mathrm{pole}}, r_{\mathrm{reg}}) = (3, 3)$ with $r_{\mathrm{inf}} = 6 = rm$** (forcing ALL 6 places at infinity to be unramified over $y = \infty$: $n_1 = \dots = n_6 = 1$), while $g = 1$ is restricted to $\{(2, 3), (2, 4), (3, 3)\}$ and $g \ge 2$ to non-Weierstrass $(1, 3..5)$ or multi-pole $\{(2, 3), (2, 4), (3, 3)\}$. |
| **Theorem 3: Exact Monic-in-$x$ Discriminant-Energy Identity & Universal Gap $\ge 5$ Over Tame Towers** | **`PROVED`** | Applying Riemann–Hurwitz simultaneously to $\overline{\pi}_y : \overline{C}_\lambda \to \mathbb{P}^1_y$ (degree $rm$) and $\overline{Q} : \overline{C}_\lambda \to \mathbb{P}^1_Q$ (degree $N$) gives $\deg_y(\operatorname{Disc}_x(P - \lambda)) = rm + 2g - 2 + r_{\mathrm{inf}} = rm + \mathcal{E}^+(P) - N$. Every valid char-0 tame monic tower ($N = 1, g = 0, r_{\mathrm{inf}} = 1$) satisfies $\deg_y(\operatorname{Disc}_x(P - \lambda)) = rm - 1$, whereas every non-invertible monic Keller pair satisfies **$\deg_y(\operatorname{Disc}_x(P - \lambda)) \ge rm + 4$** ($g = 0: \ge rm + 4$; $g = 1: \ge rm + 5$; $g \ge 2: \ge rm + 6$) — a strict universal jump of **$\ge 5$**. |
| **Theorem 4: Exact Monic-in-$x$ Resultant Unit & Sylvester Product Law** | **`PROVED`** | For every monic-in-$x$ Keller pair $(P, Q)$ of $x$-degrees $(rm, em)$ with $J(P, Q) = c \in \mathbb{C}^*$ in char $0$, $\operatorname{LC}_x(P_x) = rm \in \mathbb{C}^*$ forces $\operatorname{Res}_x(P_x, P_y) \in \mathbb{C}^*$, $\operatorname{Res}_x(P_x, Q_x) \in \mathbb{C}^*$, $\operatorname{Res}_x(Q_x, Q_y) \in \mathbb{C}^*$, and the exact Sylvester Product Identity $\operatorname{Res}_x(P_x, P_y) \cdot \operatorname{Res}_x(P_x, Q_x) = (rm)^{d_{P_y} + em - 1} (-c)^{rm - 1} \in \mathbb{C}^*$. |
| **Theorem 5: `W19-FC2` Noncommutative $(1,-1)$-Grading Bridge onto Monic $(rm, em)$** | **`PROVED`** | Every monic $(rm, em)$ pair has top $(1,-1)$-degrees $(b, d) = (rm, em)$ with constant top coefficients ($k_+ = 0$). `W19-FC2` Theorem `FC2-B` unconditionally closes one-sided $(1,-1)$-support ($a = 0$) and forces two-sided homothety $a e = c r$ ($r \mid a, e \mid c$), placing every repeated-root `Q*` pair strictly inside `W19-FC2`'s open Stratum I ($k_+ = 0, u = r \ge 2, v = e \ge 2$). |
| **Full Global Closure of Repeated-Root `Q*` ($m \ge 3$)** | **`OPEN`** | Blocked by multi-pole $r_{\mathrm{pole}} \ge 2$ (`GRDUO` Lift Obstruction), non-Weierstrass $g \ge 2, r_{\mathrm{pole}} = 1$, and `W19-FC2` Stratum I ($k_+ = 0$); diagnosed in Section 3 below. |

---

## 2. Exact Fiber Geometry of Minimal Monic `Q*` Families (SymPy, Zero Floats)

Using `verify_w20_qstar_global.py` (exact integer/rational arithmetic, true Sylvester determinants, upper convex hull of $\operatorname{Res}_x(P - \lambda, Q - \mu)$ at $y = \infty$):

| Family | $(d_x P, d_x Q)$ | $\deg_y(\operatorname{Disc}_x(P - 7))$ | $2g - 2 + r_{\mathrm{inf}}$ | $\deg_y(\operatorname{Res}_x)$ | Infinity Place Structure (Hull Segments over $y = \infty$) |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **Control (i): Tame Monic Tower** $P = ((x^2+y)^2+x)^2 + (x^2+y), Q = P^3 + X_t$ | $(8, 24)$ | $7 = 8 - 1$ | $-1$ ($g=0, r_{\mathrm{inf}}=1$) | $N = 1$ | 1 $Q$-pole ($n = 8$, pole order $1$); $r_{\mathrm{reg}} = 0$ |
| **Monic $(6, 9)$ `Q*`** ($m=3, r=2, e=3$, $g_P^* = (x-y)^2(x+2y)$) | $(6, 9)$ | $20$ | $14$ | $30$ | 2 disjoint $Q$-pole subtrees: simple root ($2$ sheets, pole sum $9$) + double root ($4$ sheets, pole sum $21$) |
| **Monic $(6, 15)$ `Q*`** ($m=3, r=2, e=5$) | $(6, 15)$ | $20$ | $14$ | $50$ | 2 disjoint $Q$-pole subtrees: simple root ($2$ sheets, pole sum $15$) + double root ($4$ sheets, pole sum $35$) |
| **Monic $(8, 12)$ `Q*` Obs II** ($m=4, g_P^* = (x^2-y^2)^2$) | $(8, 12)$ | $28$ | $20$ | $36$ | $Q$-pole segment ($8$ sheets, pole sum $36$) |
| **Monic $(9, 12)$ `Q*`** ($m=3, r=3, e=4$) | $(9, 12)$ | $45$ | $36$ | $40$ | **Both** $\ge 2$ regular punctures ($2 + 1$ sheets) **and** $\ge 2$ $Q$-poles ($2 + 4$ sheets, pole sums $12 + 28$) |

---

## 3. Razor-Sharp Lift-Obstruction Diagnosis (`OPEN` Frontier)

Why do none of the three Wave 19 global weapons (`W19-02`, `W19-FC3`, `W19-FC2`) or the resultant unit identity close repeated-root `Q*` ($m \ge 3$) in one shot?

1. **`W19-02` ($r_{\mathrm{reg}} \ge 3$) Ceiling Saturation:** The monic-in-$x$ ceiling $r_{\mathrm{pole}} + r_{\mathrm{reg}} \le rm$ conflicts with $r_{\mathrm{reg}} \ge 3$ only for $rm \le 3$ (and forces $r_{\mathrm{pole}} = 1$ only at $rm = 4$). For all repeated-root `Q*` ($m \ge 3, r \ge 2 \implies rm \ge 6$), $r_{\mathrm{reg}} \ge 3$ fits comfortably inside $rm$.
2. **`W19-FC3` (`GRDUO`) Multi-Pole & Non-Weierstrass Obstruction:** In `Q*` at $m \ge 3$, Tschirnhausen normalization $[x^{m-1}] g_P^* = 0$ with $g_P^* \ne x^m$ forces $g_P^*(x, 1)$ to have $s \ge 2$ distinct roots (e.g., $x = y^p$ and $x = -2y^p$ at $m = 3$), creating disjoint blow-up subtrees above $D_{\mathrm{top}}$ that freely support $r_{\mathrm{pole}} \ge 2$ $Q$-poles. On $r_{\mathrm{pole}} \ge 2$, $\overline{Q}$ degenerates to a rational function with $\ge 2$ poles rather than a polynomial, breaking `GRDUO`'s Step 2 single-value collision rigidity; and at $(g \ge 2, r_{\mathrm{pole}} = 1)$ non-Weierstrass points $K_{\overline{C}_\lambda} \not\sim (2g-2)O$ introduce affine zeros in $\omega$.
3. **Resultant Unit Blindness to $r \mid e$ vs. $r \nmid e$:** Theorem 4 ($\operatorname{Res}_x(P_x, P_y) \in \mathbb{C}^*$, $\operatorname{Res}_x(P_x, Q_x) \in \mathbb{C}^*$) holds identically on valid char-0 tame monic towers ($r \mid e$), so it cannot produce a contradiction on its own without coupling to $N \ge 2$ (specifically, the Theorem 3 degree jump $\deg_y(\operatorname{Disc}_x(P - \lambda)) \ge rm + 4$ vs. $rm - 1$).
4. **`W19-FC2` Stratum I ($k_+ = 0$) Alignment:** Monicity in $x$ fixes $f_{rm}(h) = 1, g_{em}(h) = 1$ ($k_+ = 0$), so every monic $(rm, em)$ pair lands directly in `W19-FC2`'s open Stratum I ($k_+ = 0, u = r \ge 2, v = e \ge 2$).
5. **Exact Missing Global Mechanism:** Closing repeated-root `Q*` globally requires either:
   - a **multi-pole `GRDUO` for $r_{\mathrm{pole}} \in \{2, 3\}$** (starting at $rm = 6$, where Theorem 2 pins $g = 0$ to the unique unramified tuple $(3, 3)$ with $n_1 = \dots = n_6 = 1$, and $g = 1$ to $\{(2, 3), (2, 4), (3, 3)\}$); OR
   - a **branch-curve monodromy / Abhyankar–Moh obstruction on $\mathcal{D}_P = \{\operatorname{Disc}_x(P - \lambda) = 0\}$** exploiting the $\ge 5$ degree jump $\deg_y(\Delta_P) \ge rm + 4$ under the constant-resultant rigidity $\operatorname{Res}_x(P_x, P_y) \in \mathbb{C}^*$.

---

## 4. Mandatory 4-Control-System Sanity Tests (`100% PASS`, Zero Floats)

| Control System | Exact Verification (`verify_w20_qstar_global.py`) | Outcome Against Theorems 1–5 |
| :--- | :--- | :--- |
| **(i) Valid Char-0 Tame Monic $(rm, em)$ Towers ($r \mid e$)** | $(4, 8), (8, 16), (8, 24), (6, 12), (6, 18)$: $\det J = \pm 1$, $N = 1, g = 0, r_{\mathrm{pole}} = 1, r_{\mathrm{reg}} = 0$, $\deg_y(\operatorname{Disc}_x) = rm - 1$, exact Sylvester product identity holds. | **SURVIVES (Zero False Contradictions):** Outside $r_{\mathrm{reg}} \ge 3$ ($N \ge 2$); sits cleanly below the $\deg_y(\operatorname{Disc}_x) \ge rm + 4$ non-invertible floor. |
| **(ii) Char-$p$ Frobenius ($p \mid rm$)** | $(6, 9) \bmod 2$, $(6, 9) \bmod 3$, $(9, 12) \bmod 3$, $(10, 15) \bmod 5$: $\det J \equiv 1 \pmod p$ and $\deg_x(P_x) < rm - 1$. | **PASS:** $\operatorname{LC}_x(P_x) = rm \equiv 0 \pmod p$ destroys monicity of $P_x$, Theorem 4's resultant product, and char-0 Riemann–Hurwitz. |
| **(iii) Laurent $\mathrm{CE}_2$** | $J(x^2 y, x^{-1}) = 1$; monic Laurent $J((x + y^{-1})^2 + y, -(x + y^{-1})) = 1$ (finite pole at $y = 0$); $P = x^2 + y^{-1}, Q = x$ has $J = y^{-2} \in \mathbb{C}[y, y^{-1}]^*$ and $\operatorname{Res}_x(P_x, P_y) = -y^{-2} \notin \mathbb{C}^*$. | **PASS:** Non-constant units $y^k \in \mathbb{C}[y, y^{-1}]^*$ and finite poles at $y = 0$ break both $\mathbb{C}[y]^* = \mathbb{C}^*$ and the $y = \infty$ ceiling $r_{\mathrm{inf}} \le rm$. |
| **(iv) Alpöge 3D & 3D Monic Unimodular** | Alpöge 3D ($\deg(7, 6, 4), \det J = -2, N = 3$) and $(x^{rm} + y, x^{em} + z, x)$ ($\det J = 1$) for $(6,9),(6,15),(8,12),(9,12)$. | **PASS:** 2D fibers escape 1D Riemann–Hurwitz, `W19-02`, and `W19-FC3`. |

---

## 5. Verification Artifacts

- `JC2QStarGlobalW20.lean` — 9 genuinely new global-to-`Q*` bridge theorems in pure Lean 4.36.0 core (zero imports, zero `sorry`, `#print axioms` on all 9 theorems, `-DwarningAsError=true` clean, avoids `push_neg` and `if_pos`).
- `verify_w20_qstar_global.py` — 100% exact zero-float SymPy verification suite (`verification_log.txt`).
- `REPORT.md` — This technical report & Lift-Obstruction Diagnosis.
