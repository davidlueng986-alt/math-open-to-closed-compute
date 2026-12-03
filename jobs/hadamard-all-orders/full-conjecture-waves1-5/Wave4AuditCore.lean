/-
Wave4AuditCore.lean
Pure Lean 4.36.0 core (Init only, zero Mathlib imports, -DwarningAsError=true).
Core wall-reducing lemmas from Wave 4:
  1. Exact Sparse-Flip Trace Obstruction: H_ij * S_ij in {0, -1} => tr(H^T S + S^T H) = -2 * nnz(S).
  2. Exact Submatrix Deletion Spectral Bound: tr(AA^T) = Delta*N - tr(B^T B) = tr(D^T D) = s^2,
     forcing min eigenvalue <= s^2 / Delta (and <= s when Delta >= s > 0).
  3. Exact 4-Block Parity Separation on Even Length v = 4k + 2.
-/

namespace Wave4AuditCore

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  match a, b with
  | Int.ofNat m, Int.ofNat n =>
    change (0 : Int) ≤ ((m : Nat) : Int) * ((n : Nat) : Int)
    have hmul : ((m : Nat) : Int) * ((n : Nat) : Int) = ((m * n : Nat) : Int) := rfl
    rw [hmul]
    omega
  | Int.negSucc _, _ => omega
  | _, Int.negSucc _ => omega

/-! ### 1. Exact Sparse-Flip Trace Obstruction -/

def traceSym : List (Int × Int) → Int
  | [] => 0
  | (h, s) :: rest => 2 * (h * s) + traceSym rest

def nnzFlips : List (Int × Int) → Int
  | [] => 0
  | (h, s) :: rest => (if h * s = -1 then 1 else 0) + nnzFlips rest

theorem sparse_flip_trace_neg (es : List (Int × Int))
    (hvalid : ∀ p ∈ es, p.1 * p.2 = 0 ∨ p.1 * p.2 = -1) :
    traceSym es = -2 * nnzFlips es := by
  induction es with
  | nil =>
    simp [traceSym, nnzFlips]
  | cons p rest ih =>
    rcases p with ⟨h, s⟩
    have hp : h * s = 0 ∨ h * s = -1 := hvalid (h, s) (by simp)
    have hrest : traceSym rest = -2 * nnzFlips rest :=
      ih (fun q hq => hvalid q (by simp [hq]))
    simp only [traceSym, nnzFlips]
    rcases hp with h0 | hm1
    · rw [h0, hrest]
      simp only [show ((0 : Int) = -1) ↔ False by decide, ite_false]
      omega
    · rw [hm1, hrest]
      simp only [show ((-1 : Int) = -1) ↔ True by decide, ite_true]
      omega

/-! ### 2. Exact Submatrix Deletion Spectral Bound Core -/

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

private theorem listSum_ge_mul (xs : List Int) (m : Int)
    (hge : ∀ x ∈ xs, m ≤ x) :
    (xs.length : Int) * m ≤ listSum xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
    have hx : m ≤ x := hge x (by simp)
    have hr : (rest.length : Int) * m ≤ listSum rest :=
      ih (fun y hy => hge y (by simp [hy]))
    simp only [listSum, List.length_cons]
    have hlen : ((rest.length + 1 : Nat) : Int) * m = m + (rest.length : Int) * m := by
      have hof : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [hof, Int.add_mul, Int.one_mul]
      omega
    omega

theorem submatrix_deletion_spectral_bound (lams : List Int) (N tr_BB tr_DD s : Int)
    (hBD : tr_BB + tr_DD = (lams.length : Int) * N)
    (hAB : listSum lams + tr_BB = (lams.length : Int) * N)
    (hDD : tr_DD = s * s) :
    listSum lams = s * s ∧
    (∀ m : Int, (∀ x ∈ lams, m ≤ x) → (lams.length : Int) * m ≤ s * s) := by
  have hsum : listSum lams = s * s := by omega
  refine ⟨hsum, ?_⟩
  intro m hge
  have hlb := listSum_ge_mul lams m hge
  omega

theorem submatrix_deletion_exists_le_s (lams : List Int) (s : Int)
    (hs : 0 < s) (hDelta : s ≤ (lams.length : Int))
    (hsum : listSum lams = s * s) :
    ¬ (∀ x ∈ lams, s < x) := by
  intro hall
  have hge : ∀ x ∈ lams, s + 1 ≤ x := fun x hx => by have := hall x hx; omega
  have hlb : (lams.length : Int) * (s + 1) ≤ listSum lams := listSum_ge_mul lams (s + 1) hge
  have hdiff : ((lams.length : Int) - s) * (s + 1) = (lams.length : Int) * (s + 1) - s * (s + 1) :=
    Int.sub_mul (lams.length : Int) s (s + 1)
  have hnn : 0 ≤ ((lams.length : Int) - s) * (s + 1) :=
    int_mul_nonneg (by omega) (by omega)
  have hss : s * (s + 1) = s * s + s := by
    rw [Int.mul_add, Int.mul_one]
  omega

/-! ### 3. Exact 4-Block Parity Separation on Even Length v = 4k + 2 -/

theorem even_4k_plus_2_paf_parity_separation (p1 p2 p3 p4 : Int)
    (h1 : p1 % 4 = 2) (h2 : p2 % 4 = 2) (h3 : p3 % 4 = 2) (h4 : p4 % 4 = 2) :
    (p1 + p2 + p3 + p4) % 4 = 0 ∧ (p1 + p2 + p3 + p4) % 4 ≠ (-2 : Int) % 4 := by
  omega

end Wave4AuditCore

#print axioms Wave4AuditCore.sparse_flip_trace_neg
#print axioms Wave4AuditCore.submatrix_deletion_spectral_bound
#print axioms Wave4AuditCore.submatrix_deletion_exists_le_s
#print axioms Wave4AuditCore.even_4k_plus_2_paf_parity_separation
