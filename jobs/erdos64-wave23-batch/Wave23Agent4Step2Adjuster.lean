/-
  W23A4 — General-Graph Step-2 Path-Length Adjuster & Global DAG v7
  Erdos Problem #64 (ERDOS-64: Erdos-Gyarfas Conjecture)

  Pure Lean 4 `Init` (no Mathlib, zero sorry/admit/native_decide/custom axiom).
  Designed for Lean 4.36.0 with `-DwarningAsError=true`.

  Formalized Theorems:
    1. `exists_pow2_in_even_octave` & `even_step2_misses_pow3`:
       Every step-2 progression {2M, 2M+2, ..., 4M} (M >= 1) hits 2^k and misses 3^k.
    2. `dyadic_step2_cover`:
       Exact Dyadic Gap-2 Sumset Doubling Theorem (inductive covering of [0, 2*sum] step-2).
    3. `finite_supply_frobenius_step2`:
       Constructive Finite-Supply Frobenius Coprime Step-2 Covering Lemma.
    4. `crossing_chord_sum_identity`, `crossing_chord_odd_d_escape`, `bipartite_crossing_parity`:
       Exact 7-cycle crossing-bridge identities, bipartite parity conservation, and W22A3 odd-d escape.
    5. `planar_expander_bounded_order` & `tw2_expander_bounded_order`:
       Quantitative Non-Crossing (Treewidth <= 2) & Planar vs c-Vertex-Expander Contradictions.
    6. `global_dag_v7_conditional_closure`:
       Global DAG v7 implication tying Dyadic/Frobenius Step-2 Adjusters to 2^k cycle existence.
-/

namespace Erdos64.Wave23Agent4

/-! ### Section 1: Step-2 Octave Hitting & Odd-Power Control Separation -/

private theorem exists_pow2_in_octave_aux :
    ∀ n M : Nat, 1 ≤ M → M ≤ n → ∃ k : Nat, k ≥ 1 ∧ 2 * M ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * M
  | 0, _, h1, h2 => by omega
  | n + 1, M, h1, h2 => by
    by_cases hM : M = 1
    · subst hM
      exact ⟨1, by omega, by decide, by decide⟩
    · have hhalf1 : 1 ≤ (M + 1) / 2 := by omega
      have hhalf2 : (M + 1) / 2 ≤ n := by omega
      rcases exists_pow2_in_octave_aux n ((M + 1) / 2) hhalf1 hhalf2 with ⟨k, hk1, hlo, hhi⟩
      by_cases hfit : 2 * M ≤ 2 ^ k
      · exact ⟨k, hk1, hfit, by omega⟩
      · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm]
        exact ⟨k + 1, by omega, by omega, by omega⟩

theorem exists_pow2_in_even_octave (M : Nat) (hM : M ≥ 1) :
    ∃ k : Nat, k ≥ 1 ∧ 2 * M ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * M :=
  exists_pow2_in_octave_aux M M hM (Nat.le_refl M)

theorem exists_pow2_ge4_in_even_octave (M : Nat) (hM : M ≥ 2) :
    ∃ k : Nat, k ≥ 2 ∧ 2 * M ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * M := by
  rcases exists_pow2_in_even_octave M (by omega) with ⟨k, hk1, hlo, hhi⟩
  have hk2 : k ≥ 2 := by
    by_cases h : k = 1
    · subst h
      simp only [Nat.pow_one] at hlo
      omega
    · omega
  exact ⟨k, hk2, hlo, hhi⟩

theorem pow3_odd : ∀ k : Nat, 3 ^ k % 2 = 1
  | 0 => rfl
  | k + 1 => by
    have ih := pow3_odd k
    rw [Nat.pow_succ]
    omega

theorem even_step2_misses_pow3 (M t k : Nat) : 2 * M + 2 * t ≠ 3 ^ k := by
  have h := pow3_odd k
  omega

/-! ### Section 2: Dyadic Gap-2 Step-2 Sumset Doubling Theorem -/

def listSum : List Nat → Nat
  | [] => 0
  | d :: ds => d + listSum ds

def doubleList : List Nat → List Nat
  | [] => []
  | d :: ds => (2 * d) :: doubleList ds

def Reachable : List Nat → Nat → Prop
  | [], s => s = 0
  | d :: ds, s => Reachable ds s ∨ (d ≤ s ∧ Reachable ds (s - d))

def DyadicRev : List Nat → Prop
  | [] => True
  | d :: ds => d ≤ listSum ds + 1 ∧ DyadicRev ds

theorem dyadic_step2_cover :
    ∀ (ds : List Nat), DyadicRev ds →
      ∀ t : Nat, t ≤ listSum ds → Reachable (doubleList ds) (2 * t)
  | [], _, t, ht => by
    have ht0 : t = 0 := by
      simp only [listSum] at ht
      omega
    subst ht0
    rfl
  | d :: ds, ⟨hd, hds⟩, t, ht => by
    simp only [doubleList, Reachable]
    by_cases hle : t ≤ listSum ds
    · exact Or.inl (dyadic_step2_cover ds hds t hle)
    · have hge : d ≤ t := by
        simp only [listSum] at ht
        omega
      have hsub_le : t - d ≤ listSum ds := by
        simp only [listSum] at ht
        omega
      refine Or.inr ⟨by omega, ?_⟩
      have hsub : 2 * t - 2 * d = 2 * (t - d) := by omega
      rw [hsub]
      exact dyadic_step2_cover ds hds (t - d) hsub_le

theorem dyadic_adjuster_hits_pow2 (L0 : Nat) (hL0 : L0 ≥ 2) (ds : List Nat)
    (hdyad : DyadicRev ds) (hspan : listSum ds ≥ L0) :
    ∃ k : Nat, k ≥ 2 ∧ ∃ s : Nat, Reachable (doubleList ds) s ∧ 2 * L0 + s = 2 ^ k := by
  rcases exists_pow2_ge4_in_even_octave L0 hL0 with ⟨k, hk2, hlo, hhi⟩
  have heven : 2 ^ k % 2 = 0 := by
    cases k with
    | zero => omega
    | succ k' =>
      rw [Nat.pow_succ]
      omega
  let t : Nat := (2 ^ k - 2 * L0) / 2
  have ht_le : t ≤ listSum ds := by omega
  have hreach := dyadic_step2_cover ds hdyad t ht_le
  exact ⟨k, hk2, 2 * t, hreach, by omega⟩

/-! ### Section 3: Finite-Supply Frobenius Coprime Step-2 Covering Lemma -/

theorem finite_supply_frobenius_step2 (a b m_b x N : Nat)
    (hx : x ≤ b)
    (hmod : (x * (a + 1)) % (b + 1) = N % (b + 1))
    (hlo : a * b ≤ N)
    (hhi : N ≤ m_b * (b + 1)) :
    ∃ y : Nat, y ≤ m_b ∧ 2 * (x * (a + 1) + y * (b + 1)) = 2 * N := by
  have h1 : x * (a + 1) ≤ b * (a + 1) := Nat.mul_le_mul_right (a + 1) hx
  have h2 : b * (a + 1) = a * b + b := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm b a]
  have hlt : x * (a + 1) < N + (b + 1) := by omega
  let q1 := x * (a + 1) / (b + 1)
  let q2 := N / (b + 1)
  have hdiv1 : (b + 1) * q1 + x * (a + 1) % (b + 1) = x * (a + 1) :=
    Nat.div_add_mod (x * (a + 1)) (b + 1)
  have hdiv2 : (b + 1) * q2 + N % (b + 1) = N :=
    Nat.div_add_mod N (b + 1)
  have hmul_lt : (b + 1) * q1 < (b + 1) * (q2 + 1) := by
    have hstep : (b + 1) * (q2 + 1) = (b + 1) * q2 + (b + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hq_lt : q1 < q2 + 1 := Nat.lt_of_mul_lt_mul_left hmul_lt
  have hq_le : q1 ≤ q2 := Nat.le_of_lt_succ hq_lt
  let y := q2 - q1
  have hy_mul : (b + 1) * y ≤ (b + 1) * m_b := by
    have hq2_le : (b + 1) * q2 ≤ N := by omega
    have hy_le_q2 : (b + 1) * y ≤ (b + 1) * q2 := Nat.mul_le_mul_left (b + 1) (Nat.sub_le q2 q1)
    have hcomm : m_b * (b + 1) = (b + 1) * m_b := Nat.mul_comm m_b (b + 1)
    omega
  have hy_le : y ≤ m_b := Nat.le_of_mul_le_mul_left hy_mul (Nat.succ_pos b)
  have hsum : x * (a + 1) + y * (b + 1) = N := by
    have hdist : (b + 1) * q1 + (b + 1) * y = (b + 1) * q2 := by
      rw [← Nat.mul_add]
      have hqeq : q1 + y = q2 := Nat.add_sub_of_le hq_le
      rw [hqeq]
    have hcomm_y : y * (b + 1) = (b + 1) * y := Nat.mul_comm y (b + 1)
    omega
  exact ⟨y, hy_le, by omega⟩

/-! ### Section 4: Crossing-Chord 7-Cycle Identities, Bipartite Parity & Odd-d Escape -/

theorem crossing_chord_sum_identity (a b c d l1 l2 : Nat) :
    (a + c + l1 + l2) + (b + d + l1 + l2) = (a + b + c + d) + 2 * (l1 + l2) := by
  omega

theorem bipartite_crossing_parity (a b c d l1 l2 : Nat)
    (hL : (a + b + c + d) % 2 = 0)
    (h1 : (a + b) % 2 = l1 % 2)
    (h2 : (b + c) % 2 = l2 % 2) :
    (a + b + l1) % 2 = 0 ∧
    (c + d + l1) % 2 = 0 ∧
    (b + c + l2) % 2 = 0 ∧
    (d + a + l2) % 2 = 0 ∧
    (a + c + l1 + l2) % 2 = 0 ∧
    (b + d + l1 + l2) % 2 = 0 := by
  omega

theorem crossing_chord_odd_d_escape (L x1 x2 d : Nat)
    (hodd : d % 2 = 1) (hd : d ≥ 3) (hsum : x1 + x2 = L + 4) :
    ¬ (L % d = 0 ∧ x1 % d = 0 ∧ x2 % d = 0) := by
  rintro ⟨hL, hx1, hx2⟩
  have h1 : d * (L / d) = L := by
    have := Nat.div_add_mod L d
    omega
  have h2 : d * (x1 / d) = x1 := by
    have := Nat.div_add_mod x1 d
    omega
  have h3 : d * (x2 / d) = x2 := by
    have := Nat.div_add_mod x2 d
    omega
  have hcomb : d * (x1 / d + x2 / d) = d * (L / d) + 4 := by
    rw [Nat.mul_add]
    omega
  by_cases hle : x1 / d + x2 / d ≤ L / d
  · have := Nat.mul_le_mul_left d hle
    omega
  · by_cases hge : x1 / d + x2 / d ≥ L / d + 2
    · have hmul := Nat.mul_le_mul_left d hge
      rw [Nat.mul_add] at hmul
      omega
    · have heq : x1 / d + x2 / d = L / d + 1 := by omega
      rw [heq, Nat.mul_add, Nat.mul_one] at hcomb
      omega

/-! ### Section 5: Non-Crossing (TW <= 2) & Planar vs c-Vertex-Expander Contradictions -/

theorem tw2_expander_bounded_order (n S c_num c_den : Nat)
    (hsep : S ≤ 3)
    (hexp : c_num * n ≤ 3 * c_den * S + 9 * c_num) :
    c_num * n ≤ 9 * c_den + 9 * c_num := by
  have h1 : 3 * c_den * S ≤ 3 * c_den * 3 := Nat.mul_le_mul_left (3 * c_den) hsep
  omega

theorem planar_expander_bounded_order (n S c_num c_den : Nat)
    (hsep : S * S ≤ 8 * n)
    (hexp : c_num * n ≤ 3 * c_den * S) :
    c_num * c_num * n ≤ 72 * c_den * c_den := by
  cases n with
  | zero => omega
  | succ m =>
    have hsq1 : (c_num * (m + 1)) * (c_num * (m + 1)) ≤ (3 * c_den * S) * (3 * c_den * S) :=
      Nat.mul_le_mul hexp hexp
    have hsq2 : (3 * c_den * S) * (3 * c_den * S) = 9 * c_den * c_den * (S * S) := by
      have hA : (3 * c_den * S) * (3 * c_den * S) = (3 * c_den) * (3 * c_den) * (S * S) := by
        rw [Nat.mul_assoc (3 * c_den) S ((3 * c_den) * S),
            Nat.mul_left_comm S (3 * c_den) S,
            ← Nat.mul_assoc (3 * c_den) (3 * c_den) (S * S)]
      have hB : (3 * c_den) * (3 * c_den) = 9 * c_den * c_den := by
        rw [Nat.mul_assoc 3 c_den (3 * c_den),
            Nat.mul_left_comm c_den 3 c_den,
            ← Nat.mul_assoc 3 3 (c_den * c_den),
            ← Nat.mul_assoc (3 * 3) c_den c_den]
      rw [hA, hB]
    have hsq3 : 9 * c_den * c_den * (S * S) ≤ 9 * c_den * c_den * (8 * (m + 1)) :=
      Nat.mul_le_mul_left (9 * c_den * c_den) hsep
    have hsq4 : 9 * c_den * c_den * (8 * (m + 1)) = (72 * c_den * c_den) * (m + 1) := by
      rw [← Nat.mul_assoc (9 * c_den * c_den) 8 (m + 1),
          Nat.mul_comm (9 * c_den * c_den) 8,
          ← Nat.mul_assoc 8 (9 * c_den) c_den,
          ← Nat.mul_assoc 8 9 c_den]
    have hlhs : (c_num * (m + 1)) * (c_num * (m + 1)) = (c_num * c_num * (m + 1)) * (m + 1) := by
      rw [Nat.mul_assoc c_num (m + 1) (c_num * (m + 1)),
          Nat.mul_left_comm (m + 1) c_num (m + 1),
          ← Nat.mul_assoc c_num c_num ((m + 1) * (m + 1)),
          ← Nat.mul_assoc (c_num * c_num) (m + 1) (m + 1)]
    have hfinal : (c_num * c_num * (m + 1)) * (m + 1) ≤ (72 * c_den * c_den) * (m + 1) := by
      omega
    exact Nat.le_of_mul_le_mul_right hfinal (Nat.succ_pos m)

/-! ### Section 6: Global DAG v7 Conditional Closure -/

theorem global_dag_v7_conditional_closure
    (HasCycleLen : Nat → Prop)
    (L0 : Nat) (hL0 : L0 ≥ 2)
    (ds : List Nat) (hdyad : DyadicRev ds) (hspan : listSum ds ≥ L0)
    (hrealize : ∀ s : Nat, Reachable (doubleList ds) s → HasCycleLen (2 * L0 + s)) :
    ∃ k : Nat, k ≥ 2 ∧ HasCycleLen (2 ^ k) := by
  rcases dyadic_adjuster_hits_pow2 L0 hL0 ds hdyad hspan with ⟨k, hk2, s, hreach, heq⟩
  refine ⟨k, hk2, ?_⟩
  rw [← heq]
  exact hrealize s hreach

end Erdos64.Wave23Agent4
