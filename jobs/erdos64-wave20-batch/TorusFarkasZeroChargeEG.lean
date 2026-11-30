/-
  TorusFarkasZeroChargeEG.lean
  ==============================================================================
  Pure Lean 4 Core (`Init` only — zero external imports, zero `sorry`,
  zero custom `axiom`, zero floating-point arithmetic).
  Audited & staged for Wave 20 Lean 4.36.0 `-DwarningAsError=true` batch CI.

  Erdős Problem #64 (Erdős–Gyárfás Conjecture) — W11-E4 Theorems D & E:
  Closed-form integer Farkas infeasibility proofs for cubic torus discharging:
    (a) Base Farkas zero-charge closure (Theorem D):
          5·f_7 + ∑_{L ≥ 9} (5(L - 6) - ⌊L/2⌋)·f_L ≤ 0
          ⟹ f_7 = 0 ∧ ∀ L ≥ 9, f_L = 0.
    (b) Relay-patched Farkas zero-charge closure incorporating the (6, t = 1)
        relay patch (Theorem D', cleared of denominator 2 in pure Nat):
          2·f_7 + ∑_{L ≥ 9} (5(L - 6) - (L + ⌊L/2⌋)/2)·f_L ≤ 0
          ⟺ 4·f_7 + ∑_{L ≥ 9} (10(L - 6) - L - ⌊L/2⌋)·f_L ≤ 0
          ⟹ f_7 = 0 ∧ ∀ L ≥ 9, f_L = 0.
    (c) Strict negativity of uniform relay final charge for L_2 ≥ 26 (Theorem E):
          4(6 - L_2) + 4⌊L_2/2⌋ + 2⌈L_2/2⌉ < 0   (holds for all L_2 ≥ 25,
          with sharp boundary value 0 at L_2 = 24).
-/

namespace TorusFarkasZeroChargeEG

/-! ## 1. Finite-Range Summation Helper (Pure `Nat`) -/

/-- Sum of `g L` over `L ∈ [9, 9 + n]`. -/
def sumFrom9 (g : Nat → Nat) : Nat → Nat
  | 0     => g 9
  | n + 1 => sumFrom9 g n + g (9 + (n + 1))

theorem sumFrom9_eq_zero_imp (g : Nat → Nat) (n : Nat)
    (h : sumFrom9 g n = 0) :
    ∀ L : Nat, 9 ≤ L → L ≤ 9 + n → g L = 0 := by
  induction n with
  | zero =>
    intro L hlo hhi
    have hL : L = 9 := by omega
    rw [hL]
    exact h
  | succ k ih =>
    have hprev : sumFrom9 g k = 0 := by
      unfold sumFrom9 at h
      omega
    have hlast : g (9 + (k + 1)) = 0 := by
      unfold sumFrom9 at h
      omega
    intro L hlo hhi
    cases Classical.em (L = 9 + (k + 1)) with
    | inl heq =>
      rw [heq]
      exact hlast
    | inr hne =>
      exact ih hprev L hlo (by omega)

theorem nat_mul_eq_zero_right {w x : Nat} (hw : 0 < w) (h : w * x = 0) : x = 0 := by
  cases x with
  | zero => rfl
  | succ k =>
    have hpos : 0 < w * (k + 1) := Nat.mul_pos hw (Nat.succ_pos k)
    omega

/-! ## 2. Part (a): Base Farkas Zero-Charge Closure (Theorem D) -/

/-- Base Farkas weight `w_base(L) = 5(L - 6) - ⌊L/2⌋` for `L ≥ 9`. -/
def wBase (L : Nat) : Nat :=
  5 * (L - 6) - L / 2

theorem wBase_pos (L : Nat) (hL : 9 ≤ L) : 0 < wBase L := by
  unfold wBase
  omega

theorem wBase_ge_11 (L : Nat) (hL : 9 ≤ L) : 11 ≤ wBase L := by
  unfold wBase
  omega

/-- **Theorem D (Base Farkas Zero-Charge Closure)**:
    For any nonnegative face counts `f : Nat → Nat` supported on `[0, 9 + n]`,
      `5·f_7 + ∑_{L=9}^{9+n} (5(L - 6) - ⌊L/2⌋)·f_L ≤ 0`
    implies `f_7 = 0` and `f_L = 0` for all `9 ≤ L ≤ 9 + n`. -/
theorem farkas_base_zero_charge (f : Nat → Nat) (n : Nat)
    (hle : 5 * f 7 + sumFrom9 (fun L => wBase L * f L) n ≤ 0) :
    f 7 = 0 ∧ ∀ L : Nat, 9 ≤ L → L ≤ 9 + n → f L = 0 := by
  have hf7_mul : 5 * f 7 = 0 := by omega
  have hsum0 : sumFrom9 (fun L => wBase L * f L) n = 0 := by omega
  refine ⟨by omega, ?_⟩
  intro L hlo hhi
  have hterm : wBase L * f L = 0 := sumFrom9_eq_zero_imp (fun L => wBase L * f L) n hsum0 L hlo hhi
  exact nat_mul_eq_zero_right (wBase_pos L hlo) hterm

/-! ## 3. Part (b): Relay-Patched Farkas Zero-Charge Closure (Theorem D') -/

/-- Doubled relay-patched Farkas weight `w_relay(L) = 10(L - 6) - L - ⌊L/2⌋`
    (clearing the denominator 2 in `5(L - 6) - (L + ⌊L/2⌋)/2`). -/
def wRelay (L : Nat) : Nat :=
  10 * (L - 6) - L - L / 2

theorem wRelay_pos (L : Nat) (hL : 9 ≤ L) : 0 < wRelay L := by
  unfold wRelay
  omega

theorem wRelay_ge_17 (L : Nat) (hL : 9 ≤ L) : 17 ≤ wRelay L := by
  unfold wRelay
  omega

/-- **Theorem D' (Relay-Patched Farkas Zero-Charge Closure)**:
    Incorporating the `(6, t = 1)` relay patch, the cleared integer inequality
      `4·f_7 + ∑_{L=9}^{9+n} (10(L - 6) - L - ⌊L/2⌋)·f_L ≤ 0`
    (equivalent to `2·f_7 + ∑_{L ≥ 9} (5(L - 6) - (L + ⌊L/2⌋)/2)·f_L ≤ 0`)
    implies `f_7 = 0` and `f_L = 0` for all `9 ≤ L ≤ 9 + n`. -/
theorem farkas_relay_zero_charge (f : Nat → Nat) (n : Nat)
    (hle : 4 * f 7 + sumFrom9 (fun L => wRelay L * f L) n ≤ 0) :
    f 7 = 0 ∧ ∀ L : Nat, 9 ≤ L → L ≤ 9 + n → f L = 0 := by
  have hf7_mul : 4 * f 7 = 0 := by omega
  have hsum0 : sumFrom9 (fun L => wRelay L * f L) n = 0 := by omega
  refine ⟨by omega, ?_⟩
  intro L hlo hhi
  have hterm : wRelay L * f L = 0 := sumFrom9_eq_zero_imp (fun L => wRelay L * f L) n hsum0 L hlo hhi
  exact nat_mul_eq_zero_right (wRelay_pos L hlo) hterm

/-! ## 4. Part (c): Uniform Relay Final Charge Strictly Negative for `L_2 ≥ 26` (Theorem E) -/

/-- Exact integer uniform-relay final charge:
    `Φ(L_2) = 4(6 - L_2) + 4⌊L_2/2⌋ + 2⌈L_2/2⌉`. -/
def relayFinalCharge (L2 : Nat) : Int :=
  4 * (6 - (L2 : Int)) + 4 * ((L2 / 2 : Nat) : Int) + 2 * (((L2 + 1) / 2 : Nat) : Int)

/-- Sharp boundary check: `Φ(24) = 0`, `Φ(25) = -2`, `Φ(26) = -2`, `Φ(27) = -4`. -/
theorem relayFinalCharge_boundary :
    relayFinalCharge 24 = 0 ∧
    relayFinalCharge 25 = -2 ∧
    relayFinalCharge 26 = -2 ∧
    relayFinalCharge 27 = -4 := by
  decide

/-- **Theorem E (Sharp Form)**: For all `L_2 ≥ 25`, `Φ(L_2) < 0`. -/
theorem relay_final_charge_neg_ge_25 (L2 : Nat) (hL : 25 ≤ L2) :
    relayFinalCharge L2 < 0 := by
  unfold relayFinalCharge
  omega

/-- **Theorem E (`L_2 ≥ 26` Form)**:
    For all `L_2 ≥ 26`, the uniform relay final charge satisfies
    `4(6 - L_2) + 4⌊L_2/2⌋ + 2⌈L_2/2⌉ < 0` (in fact `≤ -2`). -/
theorem relay_final_charge_neg_ge_26 (L2 : Nat) (hL : 26 ≤ L2) :
    relayFinalCharge L2 < 0 :=
  relay_final_charge_neg_ge_25 L2 (by omega)

end TorusFarkasZeroChargeEG
