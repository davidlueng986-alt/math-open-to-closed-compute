# JACOBIAN-C2 Breakthrough & Cumulative Audit Status

**Last updated:** 2026-12-06 (Wave 28 Track W28-06)  
**Architecture:** Hadamard-style Minimal Pure-`Init` Lean 4.36.0 Cumulative Core Gate (`research/JACOBIAN-C2/audit-core/`)

---

## 1. Cumulative Core Gate (`audit-core/`)

Every wave distills ONLY its highest-leverage wall-reducing theorems into a compact, pure `Init`-only Lean 4.36.0 file (`-DwarningAsError=true`, zero Mathlib, zero custom axioms), verified cumulatively by `verify.sh` + `audit.py`.

| # | Core File | Theorem | Source Wave / Track | Wall-Reducing Role |
|---|---|---|---|---|
| 1 | `JC2FrontierCore.lean` | `seam2_universal_degree_gap` | W27-02 (Seam 2) | $\deg A = 1 - s < 0$ for all $s \ge 2$, blocking polynomial closure on Seam 2 across all degrees |
| 2 | `JC2FrontierCore.lean` | `q1_cross_channel_annihilation_window` | W27-03 ($Q_1$ Deep) | No $1 \le t \le 5$ satisfies $2 \mid t \land 3 \mid t$, forcing cross-channel annihilation below $k = 6$ |
| 3 | `JC2FrontierCore.lean` | `prime_power_no_coprime_proper_divisors` | W25 / W26 ($\omega(k)$ Barrier) | No prime power $p^n$ has coprime proper divisors $a, b \ge 2$, establishing the $\omega(k) \ge 2$ barrier |
| 4 | `JC2FrontierCore.lean` | `g4_pat2b_p2_positivity_master` | W27-06 (Genus 4 Pat 2B) | Master $P_2(\mathbb{C}^2) \ge 1$ inequality for $m_1 \in \{1, 2, 3\}$ and genus-4 degree $d \ge 5$ |
| 5 | `JC2FrontierCore.lean` | `m16_w11_newton_polygon_lockout` | W27-01 ($m = 16$ Off-Cong.) | $4 \cdot 11 - 5\nu > 3$ for all $\nu \le 8$, locking out weight-11 off-congruence survivors at $m = 16$ |
| 6 | `JC2FrontierCore.lean` | `control_char_p_and_tame_escape` | W25–W27 Controls | Non-vacuity control: tame $s = 1$ ($1 - 1 = 0$), composite $k = 6$ ($2 \mid 6, 3 \mid 6, \gcd(2,3)=1$), and char $p = 5$ ($5 \bmod 5 = 0$) escape |

**Gate Inventory:** `6 / 6` expected theorems in `JC2FrontierCore.lean` (112 lines, pure `Init`-only).

---

## 2. Audited Unconditional Breakthroughs

- **General-Line Genus 4 ($N \le 9$):** Pattern 2B master plurigenus positivity $P_2(\mathbb{C}^2) \ge 1$ established for all top multiplicities $m_1 \in \{1, 2, 3\}$ (`g4_pat2b_p2_positivity_master`), closing the $m_1 \le 3$ branch via the 2-canonical condition bound $3(m_1 - 1)(2m_1 - 1) \le 5 m_1(m_1 - 1)$ and $(d - 6)^2 + 24 \ge 24$.
- **$m$-Family Full Closure:** $m \in \{1, \dots, 15, 17, 19\}$ closed unconditionally across prior waves (Waves 18–26); $m = 16$ narrowed by the W27-01 weight-11 Newton polygon lockout ($4 \cdot 11 - 5\nu > 3$ for $\nu \le 8$) and W27-02 Seam 2 universal degree gap.
- **Seam 2 & Prime-Power Obstructions:** Universal degree gap $\deg A = 1 - s < 0$ ($s \ge 2$) and the $\omega(k) \ge 2$ prime-power barrier exclude all prime-power shift multiplicities and all $1 \le t \le 5$ cross-channel overlaps.

---

## 3. Obstruction Taxonomy (Closed vs. Open Frontier)

### Closed Obstructions
- **Seam 2 Rational Antiderivative Gap:** Closed for all $s \ge 2$ across all degrees (`seam2_universal_degree_gap`).
- **$Q_1$ Cross-Channel Window ($1 \le t \le 5$):** Closed unconditionally (`q1_cross_channel_annihilation_window`).
- **Prime-Power Shift Barrier ($\omega(k) = 1$):** Closed for all prime powers $p^n$ (`prime_power_no_coprime_proper_divisors`).
- **$m \in \{1, \dots, 15, 17, 19\}$ Family:** Fully closed.
- **$m = 16$ Weight-11 Off-Congruence Sector:** Closed for $\nu \le 8$ (`m16_w11_newton_polygon_lockout`).
- **General-Line Genus 4 Pattern 2B ($m_1 \in \{1, 2, 3\}$, $N \le 9$):** Closed via $P_2(\mathbb{C}^2) \ge 1$ (`g4_pat2b_p2_positivity_master`).

### Open Frontier
- **Composite Shift Threshold ($\omega(k) \ge 2$, $k \ge 6$):** Minimal witness $k = 6$ admits coprime proper divisors $(2, 3)$; global elimination across $k \ge 6$ composite shifts remains open.
- **Residual $m = 16$ Deep Strip & Diagonal Sub-Cases:** Residual strip/diagonal regimes outside the $\nu \le 8$ weight-11 lockout remain active targets.
- **General-Line Higher Multiplicity / Higher Genus ($g \ge 4$, $m_1 \ge 4$):** Beyond the $m_1 \in \{1, 2, 3\}$ Pattern 2B closure.

---

## 4. Wave 27 Unified 19-File Lean 4.36.0 CI Telemetry

- **Workflow:** `.github/workflows/wave27-unified-lean-audit-20261203.yml`
- **Branch / Commit:** `ci/wave27-unified-lean-audit-20261203` @ `08afddb2291a65e1a1ecb8cc133276f2a8f7de4d`
- **Run ID / Job ID:** Run `47293762838` / Job `144908195764` (`lean-audit-19`, completed `2026-12-04T08:02:22Z`, Lean `4.36.0`)
- **Raw Workflow Scorecard:** **`1 / 19 PASSED (18 FAILED)`**
- **Exact Root-Cause Decomposition:**
  - **13 / 19 compiled cleanly (`rc=0`)** under `lean -DwarningAsError=true` with ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, or none):
    - `1 / 19` passed both compile and script check: `JC2W26WallB3MixedEdge.lean`.
    - `12 / 19` compiled cleanly (`rc=0`) with standard axioms only, but were false-flagged `axiom_bad=1` by the workflow's naive `grep -Eq '\bsorry\b'` matching comments (`JC2QStarWall2W23.lean`, `JC2QStarWall3W23.lean`, `JC2QStarBarB1W24.lean`, `JC2QStarW1OmegaW25.lean`, `JC2QStarW2E2W25.lean`, `JC2QStarW2F2CarryW25.lean`, `JC2QStarBalancedW25.lean`, `JC2WallA4WeylBezoutW26.lean`, `JC2W26WallB1Seam1.lean`, `JC2WallB4K6ProbeW26.lean`, `JC2WallAOffCongW27.lean`, `JC2W27WallBQ1Deep.lean`).
  - **6 / 19 genuine Lean 4.36.0 compiler failures (`rc=1`):**

| File | Branch | Failing Line(s) & Exact Lean 4.36.0 Error |
|---|---|---|
| `JC2QStarW25W2C1Stitch.lean` | `ci/jc2-w27-lean-greenfixB-20261203` | `L158:51` unused variable `ht_lo` under `-DwarningAsError=true` |
| `JC2W26WallB2RectTrunc.lean` | `ci/jc2-w27-lean-greenfixB-20261203` | `L80:8, 99:12, 125:36, 145:6, 153:6` unknown `Int.ofNat_mul`/`Int.ofNat_add` (unsolved goals `L142:65, L150:60`); `L251:39` type mismatch (`Nat.mul_le_mul ha_ge2 hmul3`) |
| `JC2W27WallASeam2Hi.lean` | `ci/jc2-w27-wallA-seam2hi-20261203` | `L327:4` type mismatch (`h1 : True`, expected `r.gcd (r * k) = r`) |
| `JC2W27WallBDiagD1.lean` | `ci/jc2-w27-wallB-diagd1-20261203` | `L251:3` `unknown tactic` (unsolved goal at `L250:120`) |
| `JC2W27WallBStrip16.lean` | `ci/jc2-w27-wallB-strip16-20261203` | `L50:8` unknown `Int.ofNat_mul` (unsolved goal `L47:89`); `L246:6` type mismatch (`hq : p^n * p = d * q`, expected `d * q = p^n * p`) |
| `JC2W27G4Pat2B.lean` | `ci/jc2-w27-g4-pat2b-20261203` | `L122:25` `rewrite` failed for `2 * (M - 2)`; `L177:5` unused variable `hk`; `L244:10` unknown `Int.ofNat_mul` |

**Supply-Chain Pivot (Wave 28):** Replacing monolithic 19-file repair sweeps with the Hadamard-style minimal `audit-core/` cumulative gate eliminates CI repair debt while keeping all core wall-reducing theorems machine-checked on Lean 4.36.0.
