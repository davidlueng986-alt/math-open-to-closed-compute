import Mathlib

/-!
# Erdős Problem #64 (Wave 10 Agent 7):
# Unconditional Zero-Girth-Restriction Closure of All Metabelian 3-Involution
# Cubic Cayley Graphs & Non-Metabelian Centralizer-Product / Hexagonal Closures

Unconditional Lean 4.36.0 formalization compiled with `-DwarningAsError=true`,
zero unfinished goals, kernel-verified decidability only, standard foundations only.

Main results (valid for ALL groups `G` — finite OR infinite, ZERO girth restriction):
1. `metabelian_cay3Inv_has_pow2_cycle`: Every 3-involution cubic Cayley graph
   `Cay3Inv G x y z` of ANY metabelian group `G` (`G'' = 1`) contains a genuine
   simple cycle of length `4`, `8`, or `16`.
2. `hasPow2_of_xyxzyz_eq_one` / `hasPow2_of_comm_y_xz`: For ANY group `G`
   (not even solvable!), if `y` commutes with `x * z` (equivalently `x * y * x = z * y * z`),
   then `Cay3Inv G x y z` contains a genuine simple cycle of length `4`, `8`, or `16`.
3. `hasPow2_of_xyz_sq_eq_one` / `hasPow2_of_comm_xy_yz`: For ANY group `G`
   (not even solvable!), if `(x * y * z) ^ 2 = 1` (equivalently `x * y` commutes with `y * z`),
   then `Cay3Inv G x y z` contains a genuine simple cycle of length `4`, `8`, or `16`.
4. Seven additional non-metabelian short-relation closures (`xyz = 1`, `xyxz = 1`,
   `xyxyz = 1`, `xyxyxyz = 1`, `xyxzxyz = 1`, `xyxyzxz = 1`, and dihedral `xyxyxz = 1`).
-/

namespace E64Wave10Agent7

/-! ## Section 1: Genuine Simple Cycles & 3-Involution Cubic Cayley Graphs -/

/-- A simple cycle in a simple graph `G`: a duplicate-free list of at least 3 vertices
with cyclic adjacency. -/
structure SimpleCycle {V : Type*} (G : SimpleGraph V) where
  verts : List V
  hlen : 3 ≤ verts.length
  hnodup : verts.Nodup
  hadj : ∀ (i : ℕ) (hi : i < verts.length),
    G.Adj verts[i] (verts[(i + 1) % verts.length]'(Nat.mod_lt _ (by omega)))

/-- The Erdős–Gyárfás property: `G` contains a simple cycle of length `2^k` for some `k ≥ 2`. -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (C : SimpleCycle G) (k : ℕ), 2 ≤ k ∧ C.verts.length = 2 ^ k

/-- The 3-involution Cayley graph on a group `G` with involution generators `x, y, z`. -/
def Cay3Inv (G : Type*) [Group G] (x y z : G)
    (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) : SimpleGraph G where
  Adj u v := u ≠ v ∧ (v = u * x ∨ v = u * y ∨ v = u * z)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, rfl | rfl | rfl⟩
    · exact ⟨hne.symm, Or.inl (by rw [mul_assoc, hx, mul_one])⟩
    · exact ⟨hne.symm, Or.inr (Or.inl (by rw [mul_assoc, hy, mul_one]))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (by rw [mul_assoc, hz, mul_one]))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Bundled hypothesis for three distinct non-identity involutions in a group `G`. -/
structure InvTriple {G : Type*} [Group G] (x y z : G) : Prop where
  hx : x * x = 1
  hy : y * y = 1
  hz : z * z = 1
  hx1 : x ≠ 1
  hy1 : y ≠ 1
  hz1 : z ≠ 1
  hxy : x ≠ y
  hxz : x ≠ z
  hyz : y ≠ z

private theorem inv_eq_self_of_mul_self {G : Type*} [Group G] {a : G} (ha : a * a = 1) :
    a⁻¹ = a := by
  have h : a⁻¹ * (a * a) = a⁻¹ * 1 := congrArg (a⁻¹ * ·) ha
  simpa [mul_assoc] using h.symm

private theorem mul_self_mul {G : Type*} [Group G] {a b : G} (ha : a * a = 1) :
    a * (a * b) = b := by
  rw [← mul_assoc, ha, one_mul]

/-- Conditional multiplication without `ite`/`Decidable` overhead. -/
def condMul {G : Type*} [Group G] (b : Bool) (g : G) : G :=
  match b with
  | true => g
  | false => 1

/-- **Theorem 1 (`S_3` Symmetry — Swap `x` and `y`)**. -/
theorem hasPow2_swap_xy {G : Type*} [Group G] {x y z : G}
    (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1)
    (h : HasPow2Cycle (Cay3Inv G y x z hy hx hz)) :
    HasPow2Cycle (Cay3Inv G x y z hx hy hz) := by
  rcases h with ⟨C, k, hk, hlen⟩
  refine ⟨⟨C.verts, C.hlen, C.hnodup, ?_⟩, k, hk, hlen⟩
  intro i hi
  rcases C.hadj i hi with ⟨hne, h1 | h2 | h3⟩
  · exact ⟨hne, Or.inr (Or.inl h1)⟩
  · exact ⟨hne, Or.inl h2⟩
  · exact ⟨hne, Or.inr (Or.inr h3)⟩

/-- **Theorem 2 (`S_3` Symmetry — Swap `y` and `z`)**. -/
theorem hasPow2_swap_yz {G : Type*} [Group G] {x y z : G}
    (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1)
    (h : HasPow2Cycle (Cay3Inv G x z y hx hz hy)) :
    HasPow2Cycle (Cay3Inv G x y z hx hy hz) := by
  rcases h with ⟨C, k, hk, hlen⟩
  refine ⟨⟨C.verts, C.hlen, C.hnodup, ?_⟩, k, hk, hlen⟩
  intro i hi
  rcases C.hadj i hi with ⟨hne, h1 | h2 | h3⟩
  · exact ⟨hne, Or.inl h1⟩
  · exact ⟨hne, Or.inr (Or.inr h2)⟩
  · exact ⟨hne, Or.inr (Or.inl h3)⟩

/-- **Theorem 3 (`S_3` Symmetry — Swap `x` and `z`)**. -/
theorem hasPow2_swap_xz {G : Type*} [Group G] {x y z : G}
    (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1)
    (h : HasPow2Cycle (Cay3Inv G z y x hz hy hx)) :
    HasPow2Cycle (Cay3Inv G x y z hx hy hz) := by
  rcases h with ⟨C, k, hk, hlen⟩
  refine ⟨⟨C.verts, C.hlen, C.hnodup, ?_⟩, k, hk, hlen⟩
  intro i hi
  rcases C.hadj i hi with ⟨hne, h1 | h2 | h3⟩
  · exact ⟨hne, Or.inr (Or.inr h1)⟩
  · exact ⟨hne, Or.inr (Or.inl h2)⟩
  · exact ⟨hne, Or.inl h3⟩

/-! ## Section 2: Symbolic Alphabet, Word-to-Cycle Engine & Minimal-Collision Principle -/

/-- Formal 3-letter alphabet for involution generators `{X, Y, Z}`. -/
inductive Sym3
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- Evaluate a `Sym3` letter in a group `G`. -/
def evalSym {G : Type*} (x y z : G) : Sym3 → G
  | .X => x
  | .Y => y
  | .Z => z

/-- Evaluate a `List Sym3` word as a product in `G`. -/
def evalWord {G : Type*} [Group G] (x y z : G) (w : List Sym3) : G :=
  (w.map (evalSym x y z)).prod

/-- Cyclic rotation of a list by `i` positions. -/
def cycRot {α : Type*} (w : List α) (i : ℕ) : List α :=
  w.drop i ++ w.take i

/-- Cyclic subword of length `d` starting at index `i`. -/
def cycSub {α : Type*} (w : List α) (i d : ℕ) : List α :=
  (cycRot w i).take d

/-- Prefix products of a word `w` in `G` (length `w.length`, starting at `1`). -/
def prefixProds {G : Type*} [Group G] (x y z : G) (w : List Sym3) : List G :=
  List.ofFn (fun i : Fin w.length => evalWord x y z (w.take i.val))

private theorem evalWord_append {G : Type*} [Group G] (x y z : G) (u v : List Sym3) :
    evalWord x y z (u ++ v) = evalWord x y z u * evalWord x y z v := by
  simp [evalWord, List.map_append, List.prod_append]

private theorem evalWord_cons {G : Type*} [Group G] (x y z : G) (a : Sym3) (w : List Sym3) :
    evalWord x y z (a :: w) = evalSym x y z a * evalWord x y z w := by
  simp [evalWord]

private theorem evalWord_take_succ {G : Type*} [Group G] (x y z : G) (w : List Sym3)
    (i : ℕ) (hi : i < w.length) :
    evalWord x y z (w.take (i + 1)) = evalWord x y z (w.take i) * evalSym x y z w[i] := by
  rw [List.take_succ_eq_append_getElem hi, evalWord_append]
  simp [evalWord]

private theorem evalSym_ne_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (a : Sym3) : evalSym x y z a ≠ 1 := by
  cases a
  · exact T.hx1
  · exact T.hy1
  · exact T.hz1

private theorem evalSym_mul_self {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (a : Sym3) : evalSym x y z a * evalSym x y z a = 1 := by
  cases a
  · exact T.hx
  · exact T.hy
  · exact T.hz

private theorem evalSym_inj {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    {a b : Sym3} (h : evalSym x y z a = evalSym x y z b) : a = b := by
  cases a <;> cases b <;> simp [evalSym] at h ⊢
  · exact absurd h T.hxy
  · exact absurd h T.hxz
  · exact absurd h.symm T.hxy
  · exact absurd h T.hyz
  · exact absurd h.symm T.hxz
  · exact absurd h.symm T.hyz

private theorem evalWord_reverse {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (w : List Sym3) : evalWord x y z w.reverse = (evalWord x y z w)⁻¹ := by
  induction w with
  | nil => simp [evalWord]
  | cons a t ih =>
    rw [List.reverse_cons, evalWord_append, ih]
    simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
               mul_one, mul_inv_rev, inv_eq_self_of_mul_self (evalSym_mul_self T a)]

private theorem evalWord_cycRot_eq_one {G : Type*} [Group G] {x y z : G}
    (w : List Sym3) (hw : evalWord x y z w = 1) (i : ℕ) :
    evalWord x y z (cycRot w i) = 1 := by
  have hsplit : evalWord x y z (w.take i) * evalWord x y z (w.drop i) = 1 := by
    rw [← evalWord_append, List.take_append_drop, hw]
  have h1 : evalWord x y z (w.drop i) = (evalWord x y z (w.take i))⁻¹ :=
    eq_inv_of_mul_eq_one_right hsplit
  rw [cycRot, evalWord_append, h1, inv_mul_cancel]

/-- **Theorem 4 (Word-to-SimpleCycle Engine)**: If a word `w` of length `≥ 3` satisfies
`evalWord x y z w = 1` and its prefix products are duplicate-free, then `Cay3Inv G x y z`
contains a genuine `SimpleCycle` of length `w.length`. -/
theorem simpleCycle_of_word {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (w : List Sym3) (hlen : 3 ≤ w.length) (hprod : evalWord x y z w = 1)
    (hnd : (prefixProds x y z w).Nodup) :
    ∃ C : SimpleCycle (Cay3Inv G x y z T.hx T.hy T.hz), C.verts.length = w.length := by
  have hplen : (prefixProds x y z w).length = w.length := by simp [prefixProds]
  refine ⟨⟨prefixProds x y z w, by omega, hnd, ?_⟩, hplen⟩
  intro i hi
  have hi' : i < w.length := by omega
  have hget_i : (prefixProds x y z w)[i] = evalWord x y z (w.take i) := by
    simp [prefixProds]
  have hstep : (prefixProds x y z w)[(i + 1) % (prefixProds x y z w).length]'(Nat.mod_lt _ (by omega)) =
      evalWord x y z (w.take i) * evalSym x y z w[i] := by
    have hget_m : ∀ (m : ℕ) (hm : m < (prefixProds x y z w).length),
        (prefixProds x y z w)[m] = evalWord x y z (w.take m) := by
      intro m _; simp [prefixProds]
    rw [hget_m]
    by_cases hlt : i + 1 < w.length
    · have hmod : (i + 1) % (prefixProds x y z w).length = i + 1 := by
        rw [hplen]; exact Nat.mod_eq_of_lt hlt
      rw [hmod]
      exact evalWord_take_succ x y z w i hi'
    · have heq : i + 1 = w.length := by omega
      have hmod : (i + 1) % (prefixProds x y z w).length = 0 := by
        rw [hplen, heq, Nat.mod_self]
      rw [hmod]
      have h0 : evalWord x y z (w.take 0) = 1 := by simp [evalWord]
      rw [h0, ← evalWord_take_succ x y z w i hi', heq, List.take_length, hprod]
  rw [hget_i, hstep]
  refine ⟨?_, ?_⟩
  · intro heq
    have h1 : evalSym x y z w[i] = 1 := by
      have : evalWord x y z (w.take i) * 1 = evalWord x y z (w.take i) * evalSym x y z w[i] := by
        simpa using heq
      exact (mul_left_cancel this).symm
    exact evalSym_ne_one T w[i] h1
  · cases w[i]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- A word `w` is cyclically reduced if no two cyclically adjacent letters are equal. -/
def isCycReduced (w : List Sym3) : Bool :=
  (List.finRange w.length).all (fun i =>
    w[i.val] != (w[(i.val + 1) % w.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))

private theorem cycSub_length {α : Type*} (w : List α) (i d : ℕ) (hd : d ≤ w.length) :
    (cycSub w i d).length = d := by
  have hrot : (cycRot w i).length = w.length := by
    simp only [cycRot, List.length_append, List.length_drop, List.length_take]
    omega
  simp only [cycSub, List.length_take, hrot]
  omega

private theorem cycSub_eq_drop_take {α : Type*} (w : List α) {i j : ℕ}
    (hj : j ≤ w.length) :
    cycSub w i (j - i) = (w.drop i).take (j - i) := by
  have hlen : j - i ≤ (w.drop i).length := by simp; omega
  simp only [cycSub, cycRot, List.take_append_of_le_length hlen]

private theorem evalWord_take_sub_of_eq {G : Type*} [Group G] {x y z : G}
    (w : List Sym3) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length)
    (heq : evalWord x y z (w.take i) = evalWord x y z (w.take j)) :
    evalWord x y z (cycSub w i (j - i)) = 1 := by
  have hsplit : w.take j = w.take i ++ (w.drop i).take (j - i) := by
    have h1 : w.take j = (w.take i ++ w.drop i).take j := by rw [List.take_append_drop]
    rw [h1, List.take_append]
    have hti : (w.take i).length = i := by simp; omega
    rw [hti, List.take_of_length_le (by simp; omega)]
  rw [hsplit, evalWord_append] at heq
  have h1 : evalWord x y z ((w.drop i).take (j - i)) = 1 := by
    have : evalWord x y z (w.take i) * 1 =
        evalWord x y z (w.take i) * evalWord x y z ((w.drop i).take (j - i)) := by
      simpa using heq
    exact (mul_left_cancel this).symm
  rw [cycSub_eq_drop_take w hj]
  exact h1

private theorem getElem_cycRot {α : Type*} (w : List α) {r m : ℕ}
    (hr : r < w.length) (hm : m < w.length) :
    (cycRot w r)[m]'(by simp [cycRot]; omega) = w[(r + m) % w.length]'(Nat.mod_lt _ (by omega)) := by
  simp only [cycRot]
  have hdl : (w.drop r).length = w.length - r := List.length_drop
  by_cases hlt : m < (w.drop r).length
  · rw [List.getElem_append_left hlt, List.getElem_drop]
    have hrl : r + m < w.length := by omega
    simp [Nat.mod_eq_of_lt hrl]
  · rw [List.getElem_append_right (by omega), List.getElem_take]
    have hsub_eq : (r + m) % w.length = m - (w.drop r).length := by
      rw [hdl, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [hsub_eq]

private theorem evalWord_comp_cycSub {G : Type*} [Group G] {x y z : G}
    (w : List Sym3) (hw : evalWord x y z w = 1) {i d : ℕ}
    (hi : i < w.length) (hd : d ≤ w.length)
    (hsub : evalWord x y z (cycSub w i d) = 1) :
    evalWord x y z (cycSub w ((i + d) % w.length) (w.length - d)) = 1 := by
  have hrot_eq : cycRot w ((i + d) % w.length) =
      (cycRot w i).drop d ++ (cycRot w i).take d := by
    apply List.ext_getElem
    · simp only [cycRot, List.length_append, List.length_drop, List.length_take]
      omega
    · intro k hk1 _
      have hlen_rot : (cycRot w i).length = w.length := by
        simp only [cycRot, List.length_append, List.length_drop, List.length_take]; omega
      have hk : k < w.length := by
        simp only [cycRot, List.length_append, List.length_drop, List.length_take] at hk1; omega
      have hid : (i + d) % w.length < w.length := Nat.mod_lt _ (by omega)
      rw [getElem_cycRot w hid hk]
      have hdl : ((cycRot w i).drop d).length = w.length - d := by
        rw [List.length_drop, hlen_rot]
      by_cases hkd : k < ((cycRot w i).drop d).length
      · rw [List.getElem_append_left hkd, List.getElem_drop, getElem_cycRot w hi (by omega)]
        congr 1
        rw [Nat.mod_add_mod, Nat.add_assoc]
      · rw [List.getElem_append_right (by omega), List.getElem_take,
            getElem_cycRot w hi (by omega)]
        congr 1
        rw [hdl]
        have h1 : (i + d) % w.length + k ≡ i + d + k [MOD w.length] :=
          Nat.ModEq.add_right k (Nat.mod_modEq (i + d) w.length)
        have h2 : i + (k - (w.length - d)) + w.length = i + d + k := by omega
        rw [Nat.ModEq] at h1
        rw [h1, ← h2, Nat.add_mod_right]
  have h1 : evalWord x y z (cycRot w i) = 1 := evalWord_cycRot_eq_one w hw i
  have h2 : evalWord x y z (cycSub w i d) * evalWord x y z ((cycRot w i).drop d) = 1 := by
    rw [← evalWord_append, cycSub, List.take_append_drop, h1]
  rw [hsub, one_mul] at h2
  have hlen_drop : ((cycRot w i).drop d).length = w.length - d := by
    simp only [List.length_drop, cycRot, List.length_append, List.length_take]; omega
  rw [cycSub, hrot_eq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact h2

private theorem cycSub_sub_eq {α : Type*} (w : List α) {i d a b : ℕ}
    (hi : i < w.length) (hd : d ≤ w.length) (hab : a ≤ b) (hb : b ≤ d) :
    ((cycSub w i d).drop a).take (b - a) = cycSub w ((i + a) % w.length) (b - a) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, cycSub_length w i d hd,
      cycSub_length w ((i + a) % w.length) (b - a) (by omega)]
    omega
  · intro k _ hk2
    have hk : k < b - a := by
      rw [cycSub_length w ((i + a) % w.length) (b - a) (by omega)] at hk2; exact hk2
    have hia : (i + a) % w.length < w.length := Nat.mod_lt _ (by omega)
    rw [List.getElem_take, List.getElem_drop]
    simp only [cycSub, List.getElem_take]
    rw [getElem_cycRot w hi (by omega), getElem_cycRot w hia (by omega)]
    congr 1
    rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem cycSub_len1_ne_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (w : List Sym3) (hw_pos : 0 < w.length) (i : ℕ) :
    evalWord x y z (cycSub w i 1) ≠ 1 := by
  have hlen : (cycSub w i 1).length = 1 := cycSub_length w i 1 (by omega)
  cases hcs : cycSub w i 1 with
  | nil => simp [hcs] at hlen
  | cons a t =>
    cases t with
    | nil =>
      simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact evalSym_ne_one T a
    | cons _ _ => simp [hcs] at hlen

private theorem cycSub_len2_ne_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (w : List Sym3) (hw2 : 2 ≤ w.length) (hred : isCycReduced w = true) (i : ℕ) (hi : i < w.length) :
    evalWord x y z (cycSub w i 2) ≠ 1 := by
  have hlen : (cycSub w i 2).length = 2 := cycSub_length w i 2 hw2
  have hget : ∀ (m : ℕ) (hm : m < 2),
      (cycSub w i 2)[m]'(by omega) = w[(i + m) % w.length]'(Nat.mod_lt _ (by omega)) := by
    intro m hm
    simp only [cycSub, List.getElem_take]
    exact getElem_cycRot w hi (by omega)
  have hi1_lt : (i + 1) % w.length < w.length := Nat.mod_lt _ (by omega)
  have hne_sym : w[i] ≠ w[(i + 1) % w.length]'hi1_lt := by
    simp only [isCycReduced, List.all_eq_true] at hred
    have := hred ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)
    simpa using this
  cases hcs : cycSub w i 2 with
  | nil => simp [hcs] at hlen
  | cons a t =>
    cases t with
    | nil => simp [hcs] at hlen
    | cons b t' =>
      cases t' with
      | nil =>
        have ha : a = w[i] := by
          have := hget 0 (by omega)
          simp only [hcs, List.getElem_cons_zero, Nat.add_zero, Nat.mod_eq_of_lt hi] at this
          exact this
        have hb : b = w[(i + 1) % w.length]'hi1_lt := by
          have := hget 1 (by omega)
          simp only [hcs, List.getElem_cons_succ, List.getElem_cons_zero] at this
          exact this
        simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        intro hmul
        have heq_sym : evalSym x y z a = evalSym x y z b := by
          have h1 : evalSym x y z a * evalSym x y z b * evalSym x y z b = 1 * evalSym x y z b :=
            congrArg (· * evalSym x y z b) hmul
          rw [mul_assoc, evalSym_mul_self T b, mul_one, one_mul] at h1
          exact h1
        have hab : a = b := evalSym_inj T heq_sym
        exact hne_sym (ha ▸ hb ▸ hab)
      | cons _ _ => simp [hcs] at hlen

private theorem nodup_of_minimal_cycSub {G : Type*} [Group G] {x y z : G}
    (w : List Sym3) {i d : ℕ} (hi : i < w.length) (hd : d ≤ w.length)
    (hmin : ∀ d' : ℕ, 1 ≤ d' → d' < d → ∀ j < w.length, evalWord x y z (cycSub w j d') ≠ 1) :
    (prefixProds x y z (cycSub w i d)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  by_contra hne
  have hlen : (cycSub w i d).length = d := cycSub_length w i d hd
  have hplen : (prefixProds x y z (cycSub w i d)).length = d := by simp [prefixProds, hlen]
  have ha : a.val < d := by omega
  have hb : b.val < d := by omega
  have heq : evalWord x y z ((cycSub w i d).take a.val) =
      evalWord x y z ((cycSub w i d).take b.val) := by
    simpa [prefixProds] using hab
  by_cases hlt : a.val < b.val
  · have h1 := evalWord_take_sub_of_eq (cycSub w i d) (by omega) (by omega) heq
    rw [cycSub_eq_drop_take (cycSub w i d) (by omega),
        cycSub_sub_eq w hi hd (by omega) (by omega)] at h1
    exact hmin (b.val - a.val) (by omega) (by omega) ((i + a.val) % w.length)
      (Nat.mod_lt _ (by omega)) h1
  · have h1 := evalWord_take_sub_of_eq (cycSub w i d) (by omega) (by omega) heq.symm
    rw [cycSub_eq_drop_take (cycSub w i d) (by omega),
        cycSub_sub_eq w hi hd (by omega) (by omega)] at h1
    exact hmin (a.val - b.val) (by omega) (by omega) ((i + b.val) % w.length)
      (Nat.mod_lt _ (by omega)) h1

/-- **Theorem 5 (Length-8 Minimal-Collision Principle)**: For any cyclically reduced word `w`
of length `8` with `evalWord x y z w = 1`, EITHER `Cay3Inv G x y z` has a `C_4` or `C_8`,
OR some length-3 cyclic subword of `w` equals `1`. -/
theorem hasPow2_of_word_len8 {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (w : List Sym3) (hlen : w.length = 8) (hred : isCycReduced w = true)
    (hprod : evalWord x y z w = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) ∨
    ∃ i < 8, evalWord x y z (cycSub w i 3) = 1 := by
  classical
  by_cases hnd : (prefixProds x y z w).Nodup
  · left
    rcases simpleCycle_of_word T w (by omega) hprod hnd with ⟨C, hClen⟩
    exact ⟨C, 3, by omega, by omega⟩
  · have hex : ∃ d, 1 ≤ d ∧ d ≤ 4 ∧ ∃ i < 8, evalWord x y z (cycSub w i d) = 1 := by
      rw [List.nodup_iff_injective_getElem, Function.Injective] at hnd
      simp only [not_forall] at hnd
      rcases hnd with ⟨a, b, hab, hne⟩
      have hplen : (prefixProds x y z w).length = 8 := by simp [prefixProds, hlen]
      have ha : a.val < 8 := by omega
      have hb : b.val < 8 := by omega
      have heq : evalWord x y z (w.take a.val) = evalWord x y z (w.take b.val) := by
        simpa [prefixProds] using hab
      suffices ∀ (p q : ℕ), p < q → q < 8 →
          evalWord x y z (w.take p) = evalWord x y z (w.take q) →
          ∃ d, 1 ≤ d ∧ d ≤ 4 ∧ ∃ i < 8, evalWord x y z (cycSub w i d) = 1 by
        by_cases hlt : a.val < b.val
        · exact this a.val b.val hlt hb heq
        · exact this b.val a.val (by omega) ha heq.symm
      intro p q hpq hq hpq_eq
      have hsub := evalWord_take_sub_of_eq w (by omega) (by omega) hpq_eq
      by_cases hle4 : q - p ≤ 4
      · exact ⟨q - p, by omega, hle4, p, by omega, hsub⟩
      · have hcomp := evalWord_comp_cycSub w hprod (by omega) (by omega) hsub
        rw [hlen] at hcomp
        exact ⟨8 - (q - p), by omega, by omega, (p + (q - p)) % 8, Nat.mod_lt _ (by omega), hcomp⟩
    set d := Nat.find hex with hd_def
    have hd_spec : 1 ≤ d ∧ d ≤ 4 ∧ ∃ i < 8, evalWord x y z (cycSub w i d) = 1 :=
      Nat.find_spec hex
    rcases hd_spec with ⟨hd1, hd4, i, hi8, hsub⟩
    have hmin : ∀ d' : ℕ, 1 ≤ d' → d' < d → ∀ j < w.length, evalWord x y z (cycSub w j d') ≠ 1 := by
      intro d' hd'1 hd'lt j hj hcontra
      exact Nat.find_min hex (hd_def ▸ hd'lt) ⟨hd'1, by omega, j, by omega, hcontra⟩
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd_cases with hd_eq | hd_eq | hd_eq | hd_eq
    · exfalso; rw [hd_eq] at hsub; exact cycSub_len1_ne_one T w (by omega) i hsub
    · exfalso; rw [hd_eq] at hsub; exact cycSub_len2_ne_one T w (by omega) hred i (by omega) hsub
    · right; rw [hd_eq] at hsub; exact ⟨i, hi8, hsub⟩
    · left
      have hnd4 := nodup_of_minimal_cycSub (i := i) (d := d) w (by omega) (by omega) hmin
      have hlen4 : (cycSub w i d).length = 4 := by rw [cycSub_length w i d (by omega), hd_eq]
      rcases simpleCycle_of_word T (cycSub w i d) (by omega) hsub hnd4 with ⟨C, hClen⟩
      exact ⟨C, 2, le_rfl, by omega⟩

/-- **Theorem 6 (Length-16 Minimal-Collision Principle)**: For any cyclically reduced word `w`
of length `16` with `evalWord x y z w = 1`, EITHER `Cay3Inv G x y z` has a `C_4`, `C_8`, or `C_16`,
OR some cyclic subword of length `d ∈ {3, 5, 6, 7}` equals `1`. -/
theorem hasPow2_of_word_len16 {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (w : List Sym3) (hlen : w.length = 16) (hred : isCycReduced w = true)
    (hprod : evalWord x y z w = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) ∨
    ∃ i < 16, ∃ d : ℕ, (d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7) ∧ evalWord x y z (cycSub w i d) = 1 := by
  classical
  by_cases hnd : (prefixProds x y z w).Nodup
  · left
    rcases simpleCycle_of_word T w (by omega) hprod hnd with ⟨C, hClen⟩
    exact ⟨C, 4, by omega, by omega⟩
  · have hex : ∃ d, 1 ≤ d ∧ d ≤ 8 ∧ ∃ i < 16, evalWord x y z (cycSub w i d) = 1 := by
      rw [List.nodup_iff_injective_getElem, Function.Injective] at hnd
      simp only [not_forall] at hnd
      rcases hnd with ⟨a, b, hab, hne⟩
      have hplen : (prefixProds x y z w).length = 16 := by simp [prefixProds, hlen]
      have ha : a.val < 16 := by omega
      have hb : b.val < 16 := by omega
      have heq : evalWord x y z (w.take a.val) = evalWord x y z (w.take b.val) := by
        simpa [prefixProds] using hab
      suffices ∀ (p q : ℕ), p < q → q < 16 →
          evalWord x y z (w.take p) = evalWord x y z (w.take q) →
          ∃ d, 1 ≤ d ∧ d ≤ 8 ∧ ∃ i < 16, evalWord x y z (cycSub w i d) = 1 by
        by_cases hlt : a.val < b.val
        · exact this a.val b.val hlt hb heq
        · exact this b.val a.val (by omega) ha heq.symm
      intro p q hpq hq hpq_eq
      have hsub := evalWord_take_sub_of_eq w (by omega) (by omega) hpq_eq
      by_cases hle8 : q - p ≤ 8
      · exact ⟨q - p, by omega, hle8, p, by omega, hsub⟩
      · have hcomp := evalWord_comp_cycSub w hprod (by omega) (by omega) hsub
        rw [hlen] at hcomp
        exact ⟨16 - (q - p), by omega, by omega, (p + (q - p)) % 16, Nat.mod_lt _ (by omega), hcomp⟩
    set d := Nat.find hex with hd_def
    have hd_spec : 1 ≤ d ∧ d ≤ 8 ∧ ∃ i < 16, evalWord x y z (cycSub w i d) = 1 :=
      Nat.find_spec hex
    rcases hd_spec with ⟨hd1, hd8, i, hi16, hsub⟩
    have hmin : ∀ d' : ℕ, 1 ≤ d' → d' < d → ∀ j < w.length, evalWord x y z (cycSub w j d') ≠ 1 := by
      intro d' hd'1 hd'lt j hj hcontra
      exact Nat.find_min hex (hd_def ▸ hd'lt) ⟨hd'1, by omega, j, by omega, hcontra⟩
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ (d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7) := by omega
    rcases hd_cases with hd_eq | hd_eq | hd_eq | hd_eq | hd_rem
    · exfalso; rw [hd_eq] at hsub; exact cycSub_len1_ne_one T w (by omega) i hsub
    · exfalso; rw [hd_eq] at hsub; exact cycSub_len2_ne_one T w (by omega) hred i (by omega) hsub
    · left
      have hnd4 := nodup_of_minimal_cycSub (i := i) (d := d) w (by omega) (by omega) hmin
      have hlen4 : (cycSub w i d).length = 4 := by rw [cycSub_length w i d (by omega), hd_eq]
      rcases simpleCycle_of_word T (cycSub w i d) (by omega) hsub hnd4 with ⟨C, hClen⟩
      exact ⟨C, 2, le_rfl, by omega⟩
    · left
      have hnd8 := nodup_of_minimal_cycSub (i := i) (d := d) w (by omega) (by omega) hmin
      have hlen8 : (cycSub w i d).length = 8 := by rw [cycSub_length w i d (by omega), hd_eq]
      rcases simpleCycle_of_word T (cycSub w i d) (by omega) hsub hnd8 with ⟨C, hClen⟩
      exact ⟨C, 3, by omega, by omega⟩
    · right; exact ⟨i, hi16, d, hd_rem, hsub⟩

/-! ## Section 3: Power-of-2 Product Order Closures (`(x*y)^2,4,8 = 1`) -/

/-- **Theorem 7 (Order-2 Product Closure)**: `(x * y) ^ 2 = 1` unconditionally yields a `C_4`. -/
theorem hasPow2_of_sq_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (h : (x * y) ^ 2 = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  let w : List Sym3 := [.X, .Y, .X, .Y]
  have hprod : evalWord x y z w = 1 := by
    simpa [w, evalWord, evalSym, pow_two, mul_assoc] using h
  have hxy_ne : x * y ≠ 1 := by
    intro h1
    have : x = y := by
      have h2 := congrArg (· * y) h1
      simpa [mul_assoc, T.hy] using h2
    exact T.hxy this
  have hxyx_eq : x * (y * x) = y := by
    have h2 : x * y * x * y = 1 := by simpa [pow_two, mul_assoc] using h
    have h3 := congrArg (· * y) h2
    simpa [mul_assoc, T.hy] using h3
  have hnd : (prefixProds x y z w).Nodup := by
    have hp : prefixProds x y z w = [1, x, x * y, y] := by
      simp [prefixProds, w, List.ofFn_succ, evalWord, evalSym, hxyx_eq]
    rw [hp]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
               List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨T.hx1.symm, hxy_ne.symm, T.hy1.symm⟩, ⟨?_, T.hxy⟩, ?_⟩
    · intro h1; exact T.hy1 (by simpa using h1.symm)
    · intro h1; exact T.hx1 (by simpa using h1)
  rcases simpleCycle_of_word T w (by decide) hprod hnd with ⟨C, hClen⟩
  exact ⟨C, 2, le_rfl, by simpa [w] using hClen⟩

/-- **Theorem 8 (Order-4 Product Closure)**: `(x * y) ^ 4 = 1` unconditionally yields `C_4` or `C_8`. -/
theorem hasPow2_of_pow4_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (h : (x * y) ^ 4 = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  let w : List Sym3 := [.X, .Y, .X, .Y, .X, .Y, .X, .Y]
  have hprod : evalWord x y z w = 1 := by
    simpa [w, evalWord, evalSym, pow_succ, mul_assoc] using h
  rcases hasPow2_of_word_len8 T w rfl (by decide) hprod with hpow | ⟨i, hi8, hsub⟩
  · exact hpow
  · have h3 : x * (y * x) = 1 ∨ y * (x * y) = 1 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [w, cycSub, cycRot, evalWord, evalSym] at hsub
      · left; exact hsub
      · right; exact hsub
      · left; exact hsub
      · right; exact hsub
      · left; exact hsub
      · right; exact hsub
      · left; exact hsub
      · right; exact hsub
    exfalso
    rcases h3 with hxyx | hyxy
    · have : y = 1 := by
        have h1 := congrArg (fun g => x * g * x) hxyx
        simpa [mul_assoc, T.hx, mul_self_mul T.hx] using h1
      exact T.hy1 this
    · have : x = 1 := by
        have h1 := congrArg (fun g => y * g * y) hyxy
        simpa [mul_assoc, T.hy, mul_self_mul T.hy] using h1
      exact T.hx1 this

private theorem sq_eq_one_of_pow_mul_x {G : Type*} [Group G] {x y : G}
    (hx : x * x = 1) (hy : y * y = 1) (k : ℕ) (hk : (x * y) ^ k * x = 1) :
    (x * y) ^ 2 = 1 := by
  have hx_eq : x = (x * y) ^ k := by
    have := congrArg (· * x) hk
    simpa [mul_assoc, hx] using this.symm
  have hpow_comm : (x * y) ^ k * (x * y) = (x * y) * (x * y) ^ k := by
    rw [← pow_succ, ← pow_succ']
  have hxr : x * (x * y) = (x * y) * x := by
    calc x * (x * y) = (x * y) ^ k * (x * y) := congrArg (· * (x * y)) hx_eq
      _ = (x * y) * (x * y) ^ k := hpow_comm
      _ = (x * y) * x := congrArg ((x * y) * ·) hx_eq.symm
  have hcomm : y * x = x * y := by
    have h1 := congrArg (x * ·) hxr
    simpa [mul_assoc, mul_self_mul hx] using h1.symm
  rw [pow_two, mul_assoc, ← mul_assoc y x y, hcomm, mul_assoc, hy, mul_one, hx]

private theorem sq_eq_one_of_yx_pow_mul_x {G : Type*} [Group G] {x y : G}
    (hx : x * x = 1) (hy : y * y = 1) (k : ℕ) (hk : (y * x) ^ k * x = 1) :
    (x * y) ^ 2 = 1 := by
  have hx_eq : x = (y * x) ^ k := by
    have := congrArg (· * x) hk
    simpa [mul_assoc, hx] using this.symm
  have hpow_comm : (y * x) ^ k * (y * x) = (y * x) * (y * x) ^ k := by
    rw [← pow_succ, ← pow_succ']
  have hxr : x * (y * x) = (y * x) * x := by
    calc x * (y * x) = (y * x) ^ k * (y * x) := congrArg (· * (y * x)) hx_eq
      _ = (y * x) * (y * x) ^ k := hpow_comm
      _ = (y * x) * x := congrArg ((y * x) * ·) hx_eq.symm
  have hcomm : x * y = y * x := by
    have h1 := congrArg (· * x) hxr
    simpa [mul_assoc, hx] using h1
  rw [pow_two, mul_assoc, ← mul_assoc y x y, ← hcomm, mul_assoc, hy, mul_one, hx]

/-- **Theorem 9 (Order-8 Product Closure)**: `(x * y) ^ 8 = 1` unconditionally yields `C_4`, `C_8`, or `C_16`. -/
theorem hasPow2_of_pow8_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (h : (x * y) ^ 8 = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  let w : List Sym3 := [.X, .Y, .X, .Y, .X, .Y, .X, .Y, .X, .Y, .X, .Y, .X, .Y, .X, .Y]
  have hprod : evalWord x y z w = 1 := by
    simpa [w, evalWord, evalSym, pow_succ, mul_assoc] using h
  rcases hasPow2_of_word_len16 T w rfl (by decide) hprod with hpow | ⟨i, hi16, d, hd, hsub⟩
  · exact hpow
  · have hcube_contra : (x * y) ^ 3 = 1 → False := by
      intro h3
      have h6 : (x * y) ^ 6 = 1 := by
        calc (x * y) ^ 6 = ((x * y) ^ 3) ^ 2 := by rw [← pow_mul]
          _ = 1 := by rw [h3, one_pow]
      have h2 : (x * y) ^ 2 = 1 := by
        have : (x * y) ^ 6 * (x * y) ^ 2 = 1 := by rw [← pow_add]; exact h
        simpa [h6] using this
      have h1 : x * y = 1 := by
        have : (x * y) ^ 2 * (x * y) = 1 := by rw [← pow_succ]; exact h3
        simpa [h2] using this
      have : x = y := by
        have := congrArg (· * y) h1
        simpa [mul_assoc, T.hy] using this
      exact T.hxy this
    have hrot_eq : cycRot w i = w ∨
        cycRot w i = [.Y, .X, .Y, .X, .Y, .X, .Y, .X, .Y, .X, .Y, .X, .Y, .X, .Y, .X] := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
             i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | left; rfl | right; rfl
    rcases hrot_eq with hrot | hrot
    · rw [cycSub, hrot] at hsub
      rcases hd with rfl | rfl | rfl | rfl
      · exact hasPow2_of_sq_eq_one T
          (sq_eq_one_of_pow_mul_x T.hx T.hy 1 (by simpa [w, evalWord, evalSym, pow_one, mul_assoc] using hsub))
      · exact hasPow2_of_sq_eq_one T
          (sq_eq_one_of_pow_mul_x T.hx T.hy 2 (by simpa [w, evalWord, evalSym, pow_two, mul_assoc] using hsub))
      · exact absurd (by simpa [w, evalWord, evalSym, pow_succ, mul_assoc] using hsub) hcube_contra
      · exact hasPow2_of_sq_eq_one T
          (sq_eq_one_of_pow_mul_x T.hx T.hy 3 (by simpa [w, evalWord, evalSym, pow_succ, mul_assoc] using hsub))
    · rw [cycSub, hrot] at hsub
      rcases hd with rfl | rfl | rfl | rfl
      · exfalso
        have : x = 1 := by
          have h1 : y * (x * y) = 1 := by simpa [evalWord, evalSym] using hsub
          have h2 := congrArg (fun g => y * g * y) h1
          simpa [mul_assoc, T.hy, mul_self_mul T.hy] using h2
        exact T.hx1 this
      · apply hasPow2_of_sq_eq_one T
        have h1 : y * (x * (y * (x * y))) = 1 := by simpa [evalWord, evalSym] using hsub
        have h2 : (x * y) ^ 1 * x = 1 := by
          have := congrArg (fun g => y * g * y) h1
          simpa [pow_one, mul_assoc, T.hy, mul_self_mul T.hy] using this
        exact sq_eq_one_of_pow_mul_x T.hx T.hy 1 h2
      · exfalso
        have h3 : (y * x) ^ 3 = 1 := by simpa [evalWord, evalSym, pow_succ, mul_assoc] using hsub
        have h3' : (x * y) ^ 3 = 1 := by
          have hconj := congrArg (fun g => x * g * x) h3
          simpa [pow_succ, mul_assoc, T.hx, mul_self_mul T.hx] using hconj
        exact hcube_contra h3'
      · apply hasPow2_of_sq_eq_one T
        have h1 : y * (x * (y * (x * (y * (x * y))))) = 1 := by simpa [evalWord, evalSym] using hsub
        have h2 : (x * y) ^ 2 * x = 1 := by
          have := congrArg (fun g => y * g * y) h1
          simpa [pow_two, mul_assoc, T.hy, mul_self_mul T.hy] using this
        exact sq_eq_one_of_pow_mul_x T.hx T.hy 2 h2

/-! ## Section 4: Non-Metabelian Short-Relation Closures (Arbitrary Group `G`) -/

/-- **Theorem 10 (`x * y * z = 1`)**: Arbitrary group `G` → `C_4`. -/
theorem hasPow2_of_xyz_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (h : x * y * z = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  have hz_eq : z = y * x := by
    have h1 := congrArg (fun g => y * (x * g)) h
    simpa [mul_assoc, mul_self_mul T.hx, mul_self_mul T.hy] using h1
  apply hasPow2_of_sq_eq_one T
  have h1 : y * x * (y * x) = 1 := by rw [← hz_eq, T.hz]
  have h2 := congrArg (fun g => x * g * x) h1
  simpa [pow_two, mul_assoc, T.hx, mul_self_mul T.hx] using h2

/-- **Theorem 11 (`x * y * x * z = 1`)**: Arbitrary group `G` → `C_4`. -/
theorem hasPow2_of_xyxz_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (h : x * y * x * z = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  let w : List Sym3 := [.X, .Y, .X, .Z]
  have hprod : evalWord x y z w = 1 := by
    simpa [w, evalWord, evalSym, mul_assoc] using h
  have hxyx_eq : x * (y * x) = z := by
    have := congrArg (· * z) h
    simpa [mul_assoc, T.hz] using this
  have hxy_ne_1 : x * y ≠ 1 := by
    intro h1
    have : x = y := by have := congrArg (· * y) h1; simpa [mul_assoc, T.hy] using this
    exact T.hxy this
  have hnd : (prefixProds x y z w).Nodup := by
    have hp : prefixProds x y z w = [1, x, x * y, z] := by
      simp [prefixProds, w, List.ofFn_succ, evalWord, evalSym, hxyx_eq]
    rw [hp]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
               List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨T.hx1.symm, hxy_ne_1.symm, T.hz1.symm⟩, ⟨?_, T.hxz⟩, ?_⟩
    · intro h1; exact T.hy1 (by simpa using h1.symm)
    · intro h1
      rw [← hxyx_eq, ← mul_assoc] at h1
      exact T.hx1 (by simpa using h1.symm)
  rcases simpleCycle_of_word T w (by decide) hprod hnd with ⟨C, hClen⟩
  exact ⟨C, 2, le_rfl, by simpa [w] using hClen⟩

/-- **Theorem 12 (`x * y * x * y * z = 1`)**: Arbitrary group `G` → `C_4`. -/
theorem hasPow2_of_xyxyz_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (h : x * y * x * y * z = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  have hz_eq : z = x * y * x * y := by
    have := congrArg (· * z) h
    simpa [mul_assoc, T.hz] using this.symm
  have hzx : z = y * x * y * x := by
    have hinv : z⁻¹ = (x * y * x * y)⁻¹ := congrArg Inv.inv hz_eq
    rw [inv_eq_self_of_mul_self T.hz] at hinv
    simpa [mul_inv_rev, inv_eq_self_of_mul_self T.hx, inv_eq_self_of_mul_self T.hy, mul_assoc] using hinv
  have hxz_sq : (x * z) ^ 2 = 1 := by
    have hcomm : x * z * x = z := by
      calc x * z * x = x * (y * x * y * x) * x := by rw [hzx]
        _ = x * y * x * y := by simp [mul_assoc, T.hx]
        _ = z := hz_eq.symm
    calc (x * z) ^ 2 = (x * z * x) * z := by simp [pow_two, mul_assoc]
      _ = z * z := by rw [hcomm]
      _ = 1 := T.hz
  exact hasPow2_swap_yz T.hx T.hy T.hz
    (hasPow2_of_sq_eq_one ⟨T.hx, T.hz, T.hy, T.hx1, T.hz1, T.hy1, T.hxz, T.hxy, T.hyz.symm⟩ hxz_sq)

/-- **Theorem 13 (`x * y * x * y * x * y * z = 1`)**: Arbitrary group `G` → `C_4`. -/
theorem hasPow2_of_xyxyxyz_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (h : x * y * x * y * x * y * z = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  have hz_eq : z = x * y * x * y * x * y := by
    have := congrArg (· * z) h
    simpa [mul_assoc, T.hz] using this.symm
  have hzx : z = y * x * y * x * y * x := by
    have hinv : z⁻¹ = (x * y * x * y * x * y)⁻¹ := congrArg Inv.inv hz_eq
    rw [inv_eq_self_of_mul_self T.hz] at hinv
    simpa [mul_inv_rev, inv_eq_self_of_mul_self T.hx, inv_eq_self_of_mul_self T.hy, mul_assoc] using hinv
  have hxz_sq : (x * z) ^ 2 = 1 := by
    have hcomm : x * z * x = z := by
      calc x * z * x = x * (y * x * y * x * y * x) * x := by rw [hzx]
        _ = x * y * x * y * x * y := by simp [mul_assoc, T.hx]
        _ = z := hz_eq.symm
    calc (x * z) ^ 2 = (x * z * x) * z := by simp [pow_two, mul_assoc]
      _ = z * z := by rw [hcomm]
      _ = 1 := T.hz
  exact hasPow2_swap_yz T.hx T.hy T.hz
    (hasPow2_of_sq_eq_one ⟨T.hx, T.hz, T.hy, T.hx1, T.hz1, T.hy1, T.hxz, T.hxy, T.hyz.symm⟩ hxz_sq)

/-- **Theorem 14 (`x * y * x * z * x * y * z = 1`)**: Arbitrary group `G` → `C_4`. -/
theorem hasPow2_of_xyxzxyz_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (h : x * y * x * z * x * y * z = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  have heq : z * x * y * z = x * y * x := by
    have h1 := congrArg (fun g => x * (y * (x * g))) h
    simpa [mul_assoc, mul_self_mul T.hx, mul_self_mul T.hy] using h1
  have hsq : (z * x * y * z) * (z * x * y * z) = (x * y * x) * (x * y * x) := by rw [heq]
  have hrhs : (x * y * x) * (x * y * x) = 1 := by
    simp [mul_assoc, T.hx, mul_self_mul T.hx, mul_self_mul T.hy]
  have hlhs : (z * x * y * z) * (z * x * y * z) = z * ((x * y) ^ 2) * z := by
    simp [pow_two, mul_assoc, mul_self_mul T.hz]
  rw [hlhs, hrhs] at hsq
  have hxy2 : (x * y) ^ 2 = 1 := by
    have := congrArg (fun g => z * g * z) hsq
    simpa [mul_assoc, T.hz, mul_self_mul T.hz] using this
  exact hasPow2_of_sq_eq_one T hxy2

/-- **Theorem 15 (`x * y * x * y * z * x * z = 1`)**: Arbitrary group `G` → `C_4` or `C_8`. -/
theorem hasPow2_of_xyxyzxz_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (h : x * y * x * y * z * x * z = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  have heq : (x * y) ^ 2 = z * x * z := by
    have h1 := congrArg (· * (z * x * z)) h
    simpa [pow_two, mul_assoc, T.hx, T.hz, mul_self_mul T.hx, mul_self_mul T.hz] using h1
  have hpow4 : (x * y) ^ 4 = 1 := by
    calc (x * y) ^ 4 = (x * y) ^ 2 * (x * y) ^ 2 := by rw [← pow_add]
      _ = (z * x * z) * (z * x * z) := by rw [heq]
      _ = 1 := by simp [mul_assoc, T.hz, mul_self_mul T.hx, mul_self_mul T.hz]
  exact hasPow2_of_pow4_eq_one T hpow4

/-- **Theorem 16 (Dihedral Length-6 Closure `x * y * x * y * x * z = 1`)**:
Arbitrary group `G` → `C_4` or `C_8` (via `W8_D = x y z y x z x z`). -/
theorem hasPow2_of_xyxyxz_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (h : x * y * x * y * x * z = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  have hz_eq : z = x * y * x * y * x := by
    have := congrArg (· * z) h
    simpa [mul_assoc, T.hz] using this.symm
  let w : List Sym3 := [.X, .Y, .Z, .Y, .X, .Z, .X, .Z]
  have hprod : evalWord x y z w = 1 := by
    simp [w, evalWord, evalSym, hz_eq, mul_assoc, T.hx, mul_self_mul T.hx, mul_self_mul T.hy]
  rcases hasPow2_of_word_len8 T w rfl (by decide) hprod with hpow | ⟨i, hi8, hsub⟩
  · exact hpow
  · have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [w, cycSub, cycRot, evalWord, evalSym, List.drop, List.take, List.append_nil,
                 List.nil_append, List.cons_append, List.map_cons, List.map_nil,
                 List.prod_cons, List.prod_nil, mul_one, hz_eq, mul_assoc,
                 mul_self_mul T.hx, mul_self_mul T.hy] at hsub
    · exact hasPow2_of_sq_eq_one T
        (sq_eq_one_of_pow_mul_x T.hx T.hy 3 (by simpa [pow_succ, mul_assoc] using hsub))
    · have h1 := congrArg (fun g => y * g * y) hsub
      exact hasPow2_of_sq_eq_one T
        (sq_eq_one_of_pow_mul_x T.hx T.hy 2
          (by simpa [pow_two, mul_assoc, T.hy, mul_self_mul T.hy] using h1))
    · exact hasPow2_of_sq_eq_one T
        (sq_eq_one_of_pow_mul_x T.hx T.hy 3 (by simpa [pow_succ, mul_assoc] using hsub))
    · have h1 := congrArg (fun g => y * g * y) hsub
      have h2 := congrArg (fun g => y * g * y) h1
      exact hasPow2_of_sq_eq_one T
        (sq_eq_one_of_pow_mul_x T.hx T.hy 1
          (by simpa [pow_one, mul_assoc, T.hy, mul_self_mul T.hy] using h2))
    · exact hasPow2_of_sq_eq_one T
        (sq_eq_one_of_yx_pow_mul_x T.hx T.hy 2 (by simpa [pow_two, mul_assoc] using hsub))
    · exact hasPow2_of_sq_eq_one T
        (sq_eq_one_of_pow_mul_x T.hx T.hy 4 (by simpa [pow_succ, mul_assoc] using hsub))
    · exact hasPow2_of_sq_eq_one T
        (sq_eq_one_of_yx_pow_mul_x T.hx T.hy 2 (by simpa [pow_two, mul_assoc] using hsub))
    · exact hasPow2_of_sq_eq_one T
        (sq_eq_one_of_pow_mul_x T.hx T.hy 1 (by simpa [pow_one, mul_assoc, T.hy] using hsub))

/-! ## Section 5: Master Non-Metabelian Theorem B — Hexagonal / Commuting-Product Closure -/

private theorem conj_zpow_inv {G : Type*} [Group G] {x r : G}
    (hx : x * x = 1) (hxr : x * r * x = r⁻¹) (m : ℤ) :
    x * r ^ m * x = r ^ (-m) := by
  have hinv : x⁻¹ = x := inv_eq_self_of_mul_self hx
  have h1 : x * r ^ m * x = (x * r * x) ^ m := by
    calc x * r ^ m * x = x * r ^ m * x⁻¹ := by rw [hinv]
      _ = (x * r * x⁻¹) ^ m := by rw [conj_zpow]
      _ = (x * r * x) ^ m := by rw [hinv]
  rw [h1, hxr, inv_zpow, zpow_neg]

private theorem comm_xy_yz_of_hex {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (hhex : x * y * z * x * y * z = 1) :
    (x * y) * (y * z) = (y * z) * (x * y) := by
  have h1 : x * z = y * z * x * y := by
    have h2 : z * (x * y) = y * (x * z) := by
      have h' := congrArg (fun g => y * (x * (g * z))) hhex
      simpa [mul_assoc, T.hz, mul_self_mul T.hx, mul_self_mul T.hy] using h'
    have h3 := congrArg (fun g => y * g * y) h2.symm
    have h4 : x * (z * y) = y * (z * x) := by
      simpa [mul_assoc, T.hy, mul_self_mul T.hy] using h3
    have h5 := congrArg (· * y) h4
    simpa [mul_assoc, T.hy] using h5
  calc (x * y) * (y * z) = x * z := by simp [mul_assoc, mul_self_mul T.hy]
    _ = y * z * x * y := h1
    _ = (y * z) * (x * y) := by simp [mul_assoc]

/-- **Theorem 17 (Hexagonal Cube Closure)**: In ANY group `G`, if `(x * y * z) ^ 2 = 1`
and `(x * y) ^ 3 = 1`, then `Cay3Inv G x y z` contains a `C_4` or `C_8` (via `x y x y z y x z`). -/
theorem hasPow2_of_xyz_sq_and_xy_cube {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (hhex : x * y * z * x * y * z = 1) (h3 : (x * y) ^ 3 = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  have hcomm := comm_xy_yz_of_hex T hhex
  let w : List Sym3 := [.X, .Y, .X, .Y, .Z, .Y, .X, .Z]
  have hprod : evalWord x y z w = 1 := by
    have hxz : x * z = (x * y) * (y * z) := by simp [mul_assoc, mul_self_mul T.hy]
    have hzy : z * y = (y * z)⁻¹ := by
      rw [mul_inv_rev, inv_eq_self_of_mul_self T.hy, inv_eq_self_of_mul_self T.hz]
    calc evalWord x y z w
        = (x * y) * (x * y) * (z * y) * (x * z) := by simp [w, evalWord, evalSym, mul_assoc]
      _ = (x * y) * (x * y) * (y * z)⁻¹ * ((y * z) * (x * y)) := by rw [hzy, hxz, hcomm]
      _ = (x * y) ^ 3 := by simp [pow_succ, mul_assoc]
      _ = 1 := h3
  rcases hasPow2_of_word_len8 T w rfl (by decide) hprod with hpow | ⟨i, hi8, hsub⟩
  · exact hpow
  · have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [w, cycSub, cycRot, evalWord, evalSym, List.drop, List.take, List.append_nil,
                 List.nil_append, List.cons_append, List.map_cons, List.map_nil,
                 List.prod_cons, List.prod_nil, mul_one] at hsub
    · exfalso
      have : y = 1 := by
        have := congrArg (fun g => x * g * x) hsub
        simpa [mul_assoc, T.hx, mul_self_mul T.hx] using this
      exact T.hy1 this
    · exfalso
      have : x = 1 := by
        have := congrArg (fun g => y * g * y) hsub
        simpa [mul_assoc, T.hy, mul_self_mul T.hy] using this
      exact T.hx1 this
    · exact hasPow2_of_xyz_eq_one T (by simpa [mul_assoc] using hsub)
    · exfalso
      have : z = 1 := by
        have h1 := congrArg (fun g => y * g * y) hsub
        simpa [mul_assoc, T.hy, mul_self_mul T.hy] using h1
      exact T.hz1 this
    · exact hasPow2_of_xyz_eq_one T (by
        have h1 := congrArg Inv.inv hsub
        simpa [mul_inv_rev, inv_eq_self_of_mul_self T.hx, inv_eq_self_of_mul_self T.hy,
               inv_eq_self_of_mul_self T.hz, mul_assoc] using h1)
    · exact hasPow2_of_xyz_eq_one T (by
        have h1 := congrArg (fun g => y * g * y) hsub
        have h2 : x * z * y = 1 := by simpa [mul_assoc, T.hy, mul_self_mul T.hy] using h1
        have h3' := congrArg (fun g => x * g * x) h2
        have h4 : z * y * x = 1 := by simpa [mul_assoc, T.hx, mul_self_mul T.hx] using h3'
        have h5 := congrArg Inv.inv h4
        simpa [mul_inv_rev, inv_eq_self_of_mul_self T.hx, inv_eq_self_of_mul_self T.hy,
               inv_eq_self_of_mul_self T.hz, mul_assoc] using h5)
    · exfalso
      have : z = 1 := by
        have := congrArg (fun g => x * g * x) hsub
        simpa [mul_assoc, T.hx, mul_self_mul T.hx] using this
      exact T.hz1 this
    · exact hasPow2_of_xyz_eq_one T (by
        have h1 := congrArg (fun g => z * g * z) hsub
        simpa [mul_assoc, T.hz, mul_self_mul T.hz] using h1)

/-- Step function for the universal Case B (hexagonal) group `(i, j, e) ∈ ℤ × ℤ × Bool`. -/
def stepB (s : ℤ × ℤ × Bool) (c : Sym3) : ℤ × ℤ × Bool :=
  match s, c with
  | (i, j, e), .Y => (i, j, !e)
  | (i, j, false), .X => (i + 1, j, true)
  | (i, j, true),  .X => (i - 1, j, false)
  | (i, j, false), .Z => (i, j - 1, true)
  | (i, j, true),  .Z => (i, j + 1, false)

/-- Run `stepB` on a `List Sym3`. -/
def runB (w : List Sym3) : ℤ × ℤ × Bool :=
  w.foldl stepB (0, 0, false)

/-- Evaluate a Case B state `(i, j, e)` in `G` as `(x*y)^i * (y*z)^j * y^e`. -/
def evalB {G : Type*} [Group G] (x y z : G) (s : ℤ × ℤ × Bool) : G :=
  (x * y) ^ s.1 * (y * z) ^ s.2.1 * condMul s.2.2 y

private theorem evalB_step {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (hcomm : (x * y) * (y * z) = (y * z) * (x * y)) (s : ℤ × ℤ × Bool) (c : Sym3) :
    evalB x y z (stepB s c) = evalB x y z s * evalSym x y z c := by
  rcases s with ⟨i, j, e⟩
  let a := x * y
  let b := y * z
  have hba : ∀ q : ℤ, b ^ q * a = a * b ^ q := fun q => Commute.zpow_left hcomm.symm q
  have hba_inv : ∀ q : ℤ, b ^ q * a⁻¹ = a⁻¹ * b ^ q := fun q =>
    (Commute.zpow_left hcomm.symm q).inv_right
  have hx_eq : x = a * y := by simp [a, mul_assoc, T.hy]
  have hz_eq : z = b⁻¹ * y := by
    simp [b, mul_inv_rev, inv_eq_self_of_mul_self T.hy, inv_eq_self_of_mul_self T.hz, mul_assoc, T.hy]
  have hyx : y * x = a⁻¹ := by
    simp [a, mul_inv_rev, inv_eq_self_of_mul_self T.hx, inv_eq_self_of_mul_self T.hy]
  cases c <;> cases e <;> dsimp only [stepB, evalB, evalSym, condMul]
  · calc a ^ (i + 1) * b ^ j * y = (a ^ i * a) * b ^ j * y := by rw [zpow_add_one]
      _ = a ^ i * (a * b ^ j) * y := by simp [mul_assoc]
      _ = a ^ i * (b ^ j * a) * y := by rw [hba j]
      _ = a ^ i * b ^ j * 1 * x := by rw [hx_eq]; simp [mul_assoc]
  · calc a ^ (i - 1) * b ^ j * 1 = (a ^ i * a⁻¹) * b ^ j := by rw [mul_one, zpow_sub_one]
      _ = a ^ i * (a⁻¹ * b ^ j) := by simp [mul_assoc]
      _ = a ^ i * (b ^ j * a⁻¹) := by rw [hba_inv j]
      _ = a ^ i * b ^ j * y * x := by rw [← hyx]; simp [mul_assoc]
  · change a ^ i * b ^ j * y = a ^ i * b ^ j * 1 * y
    rw [mul_one]
  · change a ^ i * b ^ j * 1 = a ^ i * b ^ j * y * y
    rw [mul_one, mul_assoc, T.hy, mul_one]
  · calc a ^ i * b ^ (j - 1) * y = a ^ i * (b ^ j * b⁻¹) * y := by rw [zpow_sub_one]
      _ = a ^ i * b ^ j * 1 * z := by rw [hz_eq]; simp [mul_assoc]
  · calc a ^ i * b ^ (j + 1) * 1 = a ^ i * (b ^ j * b) := by rw [mul_one, zpow_add_one]
      _ = a ^ i * b ^ j * y * z := by simp [b, mul_assoc]

private theorem evalWord_eq_evalB {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (hcomm : (x * y) * (y * z) = (y * z) * (x * y)) (w : List Sym3) :
    evalWord x y z w = evalB x y z (runB w) := by
  have hgen : ∀ (s : ℤ × ℤ × Bool) (u : List Sym3),
      evalB x y z (u.foldl stepB s) = evalB x y z s * evalWord x y z u := by
    intro s u
    induction u generalizing s with
    | nil => simp [evalWord]
    | cons c cs ih =>
      simp only [List.foldl_cons, evalWord_cons]
      rw [ih (stepB s c), evalB_step T hcomm s c, mul_assoc]
  simpa [runB, evalB, condMul] using (hgen (0, 0, false) w).symm

/-- Finite predicate characterizing all Case B `(i, j, e)` states handled by our closure lemmas. -/
def isGoodCaseB (s : ℤ × ℤ × Bool) : Bool :=
  s.2.2 ||
  (s.1 == 0 && (s.2.1 == 2 || s.2.1 == -2 || s.2.1 == 1 || s.2.1 == -1)) ||
  (s.2.1 == 0 && (s.1 == 2 || s.1 == -2 || s.1 == 1 || s.1 == -1 || s.1 == 3 || s.1 == -3)) ||
  (s.1 == s.2.1 && (s.1 == 1 || s.1 == -1 || s.1 == 2 || s.1 == -2)) ||
  ((s.1 == 1 && s.2.1 == -1) || (s.1 == -1 && s.2.1 == 1)) ||
  ((s.1 == 1 && s.2.1 == 2) || (s.1 == -1 && s.2.1 == -2) ||
   (s.1 == 2 && s.2.1 == 1) || (s.1 == -2 && s.2.1 == -1)) ||
  ((s.1 == 2 && s.2.1 == -1) || (s.1 == -2 && s.2.1 == 1)) ||
  ((s.1 == 3 && s.2.1 == 1) || (s.1 == -3 && s.2.1 == -1)) ||
  ((s.1 == 3 && s.2.1 == 2) || (s.1 == -3 && s.2.1 == -2))

private theorem hasPow2_of_evalB_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (hhex : x * y * z * x * y * z = 1) (hcomm : (x * y) * (y * z) = (y * z) * (x * y))
    (s : ℤ × ℤ × Bool) (hgood : isGoodCaseB s = true) (h1 : evalB x y z s = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  let a := x * y
  let b := y * z
  have hya : y * a * y = a⁻¹ := by
    simp [a, mul_inv_rev, inv_eq_self_of_mul_self T.hx, inv_eq_self_of_mul_self T.hy, mul_assoc, T.hy]
  rcases s with ⟨i, j, e⟩
  cases e
  · simp only [evalB, condMul, mul_one] at h1
    have hinv_eq : a ^ (-i) * b ^ (-j) = 1 := by
      have := congrArg Inv.inv h1
      rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, inv_one] at this
      have hba : b ^ (-j) * a ^ (-i) = a ^ (-i) * b ^ (-j) :=
        Commute.zpow_zpow hcomm.symm (-j) (-i)
      rw [hba] at this
      exact this
    have hab_eq_xz : a * b = x * z := by simp [a, b, mul_assoc, mul_self_mul T.hy]
    simp only [isGoodCaseB, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hgood
    rcases hgood with (((((((h0 | h1') | h2) | h3) | h4) | h5) | h6) | h7)
    · rcases h0 with ⟨rfl, ((rfl | rfl) | rfl) | rfl⟩
      · exact hasPow2_swap_xz T.hx T.hy T.hz
          (hasPow2_of_sq_eq_one ⟨T.hz, T.hy, T.hx, T.hz1, T.hy1, T.hx1, T.hyz.symm, T.hxz.symm, T.hxy.symm⟩
            (by
              have hb2 : (y * z) ^ 2 = 1 := by simpa [a, b] using h1
              have := congrArg (fun g => z * g * z) hb2
              simpa [pow_two, mul_assoc, T.hz, mul_self_mul T.hz] using this))
      · exact hasPow2_swap_xz T.hx T.hy T.hz
          (hasPow2_of_sq_eq_one ⟨T.hz, T.hy, T.hx, T.hz1, T.hy1, T.hx1, T.hyz.symm, T.hxz.symm, T.hxy.symm⟩
            (by
              have hb2 : (y * z) ^ 2 = 1 := by simpa [a, b] using hinv_eq
              have := congrArg (fun g => z * g * z) hb2
              simpa [pow_two, mul_assoc, T.hz, mul_self_mul T.hz] using this))
      · exfalso
        have : y = z := by
          have h' : y * z = 1 := by simpa [a, b] using h1
          have := congrArg (· * z) h'; simpa [mul_assoc, T.hz] using this
        exact T.hyz this
      · exfalso
        have : y = z := by
          have h' : y * z = 1 := by simpa [a, b] using hinv_eq
          have := congrArg (· * z) h'; simpa [mul_assoc, T.hz] using this
        exact T.hyz this
    · rcases h1' with ⟨rfl, ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl⟩
      · exact hasPow2_of_sq_eq_one T (by simpa [a, b] using h1)
      · exact hasPow2_of_sq_eq_one T (by simpa [a, b] using hinv_eq)
      · exfalso
        have : x = y := by
          have h' : x * y = 1 := by simpa [a, b] using h1
          have := congrArg (· * y) h'; simpa [mul_assoc, T.hy] using this
        exact T.hxy this
      · exfalso
        have : x = y := by
          have h' : x * y = 1 := by simpa [a, b] using hinv_eq
          have := congrArg (· * y) h'; simpa [mul_assoc, T.hy] using this
        exact T.hxy this
      · exact hasPow2_of_xyz_sq_and_xy_cube T hhex (by simpa [a, b] using h1)
      · exact hasPow2_of_xyz_sq_and_xy_cube T hhex (by simpa [a, b] using hinv_eq)
    · rcases h2 with ⟨rfl, ((rfl | rfl) | rfl) | rfl⟩
      · exfalso
        have : x = z := by
          have h' : x * z = 1 := by simpa [a, b, mul_assoc, mul_self_mul T.hy] using h1
          have := congrArg (· * z) h'; simpa [mul_assoc, T.hz] using this
        exact T.hxz this
      · exfalso
        have : x = z := by
          have h' : x * z = 1 := by simpa [a, b, mul_assoc, mul_self_mul T.hy] using hinv_eq
          have := congrArg (· * z) h'; simpa [mul_assoc, T.hz] using this
        exact T.hxz this
      · exact hasPow2_swap_yz T.hx T.hy T.hz
          (hasPow2_of_sq_eq_one ⟨T.hx, T.hz, T.hy, T.hx1, T.hz1, T.hy1, T.hxz, T.hxy, T.hyz.symm⟩
            (by
              have hcomm_ab : a * b = b * a := hcomm
              have h2' : (a * b) ^ 2 = 1 := by
                calc (a * b) ^ 2 = (a * b) * (a * b) := pow_two _
                  _ = a * ((b * a) * b) := by rw [mul_assoc, ← mul_assoc b a b]
                  _ = a * ((a * b) * b) := by rw [← hcomm_ab]
                  _ = (a * a) * (b * b) := by rw [mul_assoc, ← mul_assoc a a]
                  _ = a ^ (2 : ℤ) * b ^ (2 : ℤ) := by
                      rw [show (2 : ℤ) = 1 + 1 by rfl, zpow_add, zpow_add, zpow_one, zpow_one]
                  _ = 1 := h1
              simpa [hab_eq_xz] using h2'))
      · exact hasPow2_swap_yz T.hx T.hy T.hz
          (hasPow2_of_sq_eq_one ⟨T.hx, T.hz, T.hy, T.hx1, T.hz1, T.hy1, T.hxz, T.hxy, T.hyz.symm⟩
            (by
              have hcomm_ab : a * b = b * a := hcomm
              have h2' : (a * b) ^ 2 = 1 := by
                calc (a * b) ^ 2 = (a * b) * (a * b) := pow_two _
                  _ = a * ((b * a) * b) := by rw [mul_assoc, ← mul_assoc b a b]
                  _ = a * ((a * b) * b) := by rw [← hcomm_ab]
                  _ = (a * a) * (b * b) := by rw [mul_assoc, ← mul_assoc a a]
                  _ = a ^ (2 : ℤ) * b ^ (2 : ℤ) := by
                      rw [show (2 : ℤ) = 1 + 1 by rfl, zpow_add, zpow_add, zpow_one, zpow_one]
                  _ = 1 := by simpa using hinv_eq
              simpa [hab_eq_xz] using h2'))
    · have h_xyzy : y * x * y * z = 1 := by
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h' : x * y * z * y = 1 := by
            simpa [a, b, mul_inv_rev, inv_eq_self_of_mul_self T.hy, inv_eq_self_of_mul_self T.hz,
                   mul_assoc] using h1
          have := congrArg (fun g => y * g * y) h'
          simpa [mul_assoc, T.hy, mul_self_mul T.hy] using this
        · have h' : x * y * z * y = 1 := by
            simpa [a, b, mul_inv_rev, inv_eq_self_of_mul_self T.hy, inv_eq_self_of_mul_self T.hz,
                   mul_assoc] using hinv_eq
          have := congrArg (fun g => y * g * y) h'
          simpa [mul_assoc, T.hy, mul_self_mul T.hy] using this
      exact hasPow2_swap_xy T.hx T.hy T.hz
        (hasPow2_of_xyxz_eq_one ⟨T.hy, T.hx, T.hz, T.hy1, T.hx1, T.hz1, T.hxy.symm, T.hyz, T.hxz⟩ h_xyzy)
    · rcases h4 with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · have h' : z * y * z * x = 1 := by
          have h2 : x * z * y * z = 1 := by
            simpa [a, b, pow_two, mul_assoc, mul_self_mul T.hy] using h1
          have h3 := congrArg (fun g => x * g * x) h2
          simpa [mul_assoc, T.hx, mul_self_mul T.hx] using h3
        exact hasPow2_swap_xz T.hx T.hy T.hz
          (hasPow2_of_xyxz_eq_one ⟨T.hz, T.hy, T.hx, T.hz1, T.hy1, T.hx1, T.hyz.symm, T.hxz.symm, T.hxy.symm⟩ h')
      · have h' : z * y * z * x = 1 := by
          have h2 : x * z * y * z = 1 := by
            simpa [a, b, pow_two, mul_assoc, mul_self_mul T.hy] using hinv_eq
          have h3 := congrArg (fun g => x * g * x) h2
          simpa [mul_assoc, T.hx, mul_self_mul T.hx] using h3
        exact hasPow2_swap_xz T.hx T.hy T.hz
          (hasPow2_of_xyxz_eq_one ⟨T.hz, T.hy, T.hx, T.hz1, T.hy1, T.hx1, T.hyz.symm, T.hxz.symm, T.hxy.symm⟩ h')
      · exact hasPow2_of_xyxz_eq_one T (by simpa [a, b, pow_two, mul_assoc, mul_self_mul T.hy] using h1)
      · exact hasPow2_of_xyxz_eq_one T (by simpa [a, b, pow_two, mul_assoc, mul_self_mul T.hy] using hinv_eq)
    · have hdih : y * x * y * x * y * z = 1 := by
        rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h' : x * y * x * y * z * y = 1 := by
            simpa [a, b, pow_two, mul_inv_rev, inv_eq_self_of_mul_self T.hy,
                   inv_eq_self_of_mul_self T.hz, mul_assoc] using h1
          have := congrArg (fun g => y * g * y) h'
          simpa [mul_assoc, T.hy, mul_self_mul T.hy] using this
        · have h' : x * y * x * y * z * y = 1 := by
            simpa [a, b, pow_two, mul_inv_rev, inv_eq_self_of_mul_self T.hy,
                   inv_eq_self_of_mul_self T.hz, mul_assoc] using hinv_eq
          have := congrArg (fun g => y * g * y) h'
          simpa [mul_assoc, T.hy, mul_self_mul T.hy] using this
      exact hasPow2_swap_xy T.hx T.hy T.hz
        (hasPow2_of_xyxyxz_eq_one ⟨T.hy, T.hx, T.hz, T.hy1, T.hx1, T.hz1, T.hxy.symm, T.hyz, T.hxz⟩ hdih)
    · have hdih : x * y * x * y * x * z = 1 := by
        rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [a, b, pow_succ, mul_assoc, mul_self_mul T.hy] using h1
        · simpa [a, b, pow_succ, mul_assoc, mul_self_mul T.hy] using hinv_eq
      exact hasPow2_of_xyxyxz_eq_one T hdih
    · have hdih : x * z * x * z * x * y = 1 := by
        have h32 : a ^ (3 : ℤ) * b ^ (2 : ℤ) = 1 := by
          rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1
          · exact hinv_eq
        have hstep : (a * b) * (a * b) * a = 1 := by
          have hba1 : b * a = a * b := hcomm.symm
          calc (a * b) * (a * b) * a = a * (b * a) * b * a := by simp [mul_assoc]
            _ = a * (a * b) * b * a := by rw [hba1]
            _ = a * a * b * (b * a) := by simp [mul_assoc]
            _ = a * a * b * (a * b) := by rw [hba1]
            _ = a * a * (b * a) * b := by simp [mul_assoc]
            _ = a * a * (a * b) * b := by rw [hba1]
            _ = a ^ (3 : ℤ) * b ^ (2 : ℤ) := by simp [pow_succ, mul_assoc]
            _ = 1 := h32
        simpa [hab_eq_xz, a, mul_assoc] using hstep
      exact hasPow2_swap_yz T.hx T.hy T.hz
        (hasPow2_of_xyxyxz_eq_one ⟨T.hx, T.hz, T.hy, T.hx1, T.hz1, T.hy1, T.hxz, T.hxy, T.hyz.symm⟩ hdih)
  · apply hasPow2_of_sq_eq_one T
    simp only [evalB, condMul] at h1
    have hy_eq : y = a ^ i * b ^ j := by
      have := congrArg (· * y) h1
      simpa [a, b, mul_assoc, T.hy] using this.symm
    have hy_comm_a : y * a = a * y := by
      rw [hy_eq]
      have hba : b ^ j * a = a * b ^ j := Commute.zpow_left hcomm.symm j
      calc a ^ i * b ^ j * a = a ^ i * (b ^ j * a) := by rw [mul_assoc]
        _ = a ^ i * (a * b ^ j) := by rw [hba]
        _ = (a ^ i * a) * b ^ j := by rw [← mul_assoc]
        _ = (a * a ^ i) * b ^ j := by rw [← zpow_add_one, ← zpow_one_add, add_comm]
        _ = a * (a ^ i * b ^ j) := by rw [mul_assoc]
    have ha_inv : a = a⁻¹ := by
      calc a = y * a * y := by rw [hy_comm_a, mul_assoc, T.hy, mul_one]
        _ = a⁻¹ := hya
    rw [pow_two]
    calc a * a = a * a⁻¹ := by rw [← ha_inv]
      _ = 1 := mul_inv_cancel a

/-- **Theorem 18 (Master Non-Metabelian Theorem B — Hexagonal Closure)**:
For ANY group `G` (finite or infinite, solvable or non-solvable!) and distinct involutions `x, y, z`:
if `x * y * z * x * y * z = 1`, then `Cay3Inv G x y z` contains a simple `C_4`, `C_8`, or `C_16`. -/
theorem hasPow2_of_xyz_sq_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (hhex : x * y * z * x * y * z = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  have hcomm := comm_xy_yz_of_hex T hhex
  let w : List Sym3 := [.X, .Y, .X, .Y, .X, .Y, .Z, .X, .Y, .X, .Z, .X, .Y, .Z, .Y, .Z]
  have hprod : evalWord x y z w = 1 := by
    rw [evalWord_eq_evalB T hcomm w]
    have hr : runB w = (0, 0, false) := by decide
    simp [hr, evalB, condMul]
  rcases hasPow2_of_word_len16 T w rfl (by decide) hprod with hpow | ⟨i, hi16, d, hd, hsub⟩
  · exact hpow
  · have hcheck : ∀ i : Fin 16, ∀ d ∈ ([3, 5, 6, 7] : List ℕ),
        isGoodCaseB (runB (cycSub w i.val d)) = true := by decide
    have hd_mem : d ∈ ([3, 5, 6, 7] : List ℕ) := by
      rcases hd with rfl | rfl | rfl | rfl <;> simp
    have hgood := hcheck ⟨i, hi16⟩ d hd_mem
    rw [evalWord_eq_evalB T hcomm] at hsub
    exact hasPow2_of_evalB_eq_one T hhex hcomm _ hgood hsub

/-- **Theorem 19 (Corollary — Commuting Products `x*y` and `y*z`)**:
For ANY group `G`, if `(x * y) * (y * z) = (y * z) * (x * y)`, then `Cay3Inv G x y z` has a `2^k`-cycle. -/
theorem hasPow2_of_comm_xy_yz {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (hcomm : (x * y) * (y * z) = (y * z) * (x * y)) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  apply hasPow2_of_xyz_sq_eq_one T
  have h1 : x * z = (y * z) * (x * y) := by
    calc x * z = (x * y) * (y * z) := by simp [mul_assoc, mul_self_mul T.hy]
      _ = (y * z) * (x * y) := hcomm
  have hxz_inv : z * x = (x * z)⁻¹ := by
    rw [mul_inv_rev, inv_eq_self_of_mul_self T.hx, inv_eq_self_of_mul_self T.hz]
  calc x * y * z * x * y * z = (x * y) * (x * z)⁻¹ * (y * z) := by simp [← hxz_inv, mul_assoc]
    _ = (x * y) * ((y * z) * (x * y))⁻¹ * (y * z) := by rw [h1]
    _ = (x * y) * ((x * y)⁻¹ * (y * z)⁻¹) * (y * z) := by rw [mul_inv_rev]
    _ = 1 := by simp [mul_assoc]

/-! ## Section 6: Master Non-Metabelian Theorem A — Centralizer-Product Closure -/

/-- Step function for the universal Case A group `(m, e, k) ∈ ℤ × Bool × ℤ`. -/
def stepA (s : ℤ × Bool × ℤ) (c : Sym3) : ℤ × Bool × ℤ :=
  match s, c with
  | (m, e, k), .X => (m, !e, -k)
  | (m, false, k), .Y => (m - 1, true, k)
  | (m, true,  k), .Y => (m + 1, false, k)
  | (m, e, k), .Z => (m, !e, -k + 1)

/-- Run `stepA` on a `List Sym3`. -/
def runA (w : List Sym3) : ℤ × Bool × ℤ :=
  w.foldl stepA (0, false, 0)

/-- Evaluate a Case A state `(m, e, k)` in `G` as `(x*y)^m * x^e * (x*z)^k`. -/
def evalA {G : Type*} [Group G] (x y z : G) (s : ℤ × Bool × ℤ) : G :=
  (x * y) ^ s.1 * condMul s.2.1 x * (x * z) ^ s.2.2

private theorem evalA_step {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (hyu : y * (x * z) = (x * z) * y) (s : ℤ × Bool × ℤ) (c : Sym3) :
    evalA x y z (stepA s c) = evalA x y z s * evalSym x y z c := by
  rcases s with ⟨m, e, k⟩
  let r := x * y
  let u := x * z
  have hxu : x * u * x = u⁻¹ := by
    simp [u, mul_inv_rev, inv_eq_self_of_mul_self T.hx, inv_eq_self_of_mul_self T.hz,
          mul_self_mul T.hx]
  have hxuk : u ^ k * x = x * u ^ (-k) := by
    have h1 := conj_zpow_inv T.hx hxu k
    have h2 := congrArg (x * ·) h1
    simpa [mul_assoc, mul_self_mul T.hx] using h2
  have hyuk : u ^ k * y = y * u ^ k := Commute.zpow_left hyu.symm k
  have hz_eq : z = x * u := by simp [u, mul_self_mul T.hx]
  have hy_eq : y = r⁻¹ * x := by
    simp [r, mul_inv_rev, inv_eq_self_of_mul_self T.hx, inv_eq_self_of_mul_self T.hy,
          mul_assoc, T.hx]
  cases c <;> cases e <;> dsimp only [stepA, evalA, evalSym, condMul]
  · calc r ^ m * x * u ^ (-k) = r ^ m * (x * u ^ (-k)) := by rw [mul_assoc]
      _ = r ^ m * (u ^ k * x) := by rw [← hxuk]
      _ = r ^ m * 1 * u ^ k * x := by simp [mul_assoc]
  · calc r ^ m * 1 * u ^ (-k) = r ^ m * (x * u ^ k * x) := by rw [mul_one, conj_zpow_inv T.hx hxu k]
      _ = r ^ m * x * u ^ k * x := by simp [mul_assoc]
  · calc r ^ (m - 1) * x * u ^ k = (r ^ m * r⁻¹) * x * u ^ k := by rw [zpow_sub_one]
      _ = r ^ m * (r⁻¹ * x) * u ^ k := by simp [mul_assoc]
      _ = r ^ m * (y * u ^ k) := by rw [← hy_eq, mul_assoc]
      _ = r ^ m * (u ^ k * y) := by rw [hyuk]
      _ = r ^ m * 1 * u ^ k * y := by simp [mul_assoc]
  · calc r ^ (m + 1) * 1 * u ^ k = r ^ m * (x * y) * u ^ k := by rw [mul_one, zpow_add_one]
      _ = r ^ m * x * (y * u ^ k) := by simp [mul_assoc]
      _ = r ^ m * x * (u ^ k * y) := by rw [hyuk]
      _ = r ^ m * x * u ^ k * y := by simp [mul_assoc]
  · calc r ^ m * x * u ^ (-k + 1) = r ^ m * (x * u ^ (-k)) * u := by
            rw [zpow_add_one]; simp [mul_assoc]
      _ = r ^ m * (u ^ k * x) * u := by rw [← hxuk]
      _ = r ^ m * 1 * u ^ k * z := by rw [hz_eq]; simp [mul_assoc]
  · calc r ^ m * 1 * u ^ (-k + 1) = r ^ m * (x * u ^ k * x) * u := by
            rw [mul_one, zpow_add_one, conj_zpow_inv T.hx hxu k]; simp [mul_assoc]
      _ = r ^ m * x * u ^ k * z := by rw [hz_eq]; simp [mul_assoc]

private theorem evalWord_eq_evalA {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (hyu : y * (x * z) = (x * z) * y) (w : List Sym3) :
    evalWord x y z w = evalA x y z (runA w) := by
  have hgen : ∀ (s : ℤ × Bool × ℤ) (u : List Sym3),
      evalA x y z (u.foldl stepA s) = evalA x y z s * evalWord x y z u := by
    intro s u
    induction u generalizing s with
    | nil => simp [evalWord]
    | cons c cs ih =>
      simp only [List.foldl_cons, evalWord_cons]
      rw [ih (stepA s c), evalA_step T hyu s c, mul_assoc]
  simpa [runA, evalA, condMul] using (hgen (0, false, 0) w).symm

/-- Predicate characterizing all valid Case A subword states (`|m| ≤ 3, |k| ≤ 2`, non-length-1/2). -/
def isGoodCaseA (s : ℤ × Bool × ℤ) : Bool :=
  let (m, e, k) := s
  (-3 ≤ m && m ≤ 3) && (-2 ≤ k && k ≤ 2) &&
  !(m == 0 && e == false && k == 0) &&
  !(m == -1 && e == true && k == 0)

/-- **Theorem 20 (Universal Case A Algebraic Collapse)**:
In ANY group `G` where `y` commutes with `x * z`, EVERY non-trivial relation
`(x*y)^m * x^e * (x*z)^k = 1` with `|m| ≤ 3, |k| ≤ 2` unconditionally forces
`(x*y)^d = 1` or `(x*z)^d = 1` for `d ∈ {2, 4, 8}`, hence `HasPow2Cycle (Cay3Inv G x y z)`. -/
theorem hasPow2_of_evalA_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (hyu : y * (x * z) = (x * z) * y) (s : ℤ × Bool × ℤ)
    (hgood : isGoodCaseA s = true) (h1 : evalA x y z s = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  let r := x * y
  let u := x * z
  have hxr : x * r * x = r⁻¹ := by
    simp [r, mul_inv_rev, inv_eq_self_of_mul_self T.hx, inv_eq_self_of_mul_self T.hy,
          mul_self_mul T.hx]
  have hyr : y * r * y = r⁻¹ := by
    simp [r, mul_inv_rev, inv_eq_self_of_mul_self T.hx, inv_eq_self_of_mul_self T.hy,
          mul_assoc, T.hy]
  have hxu : x * u * x = u⁻¹ := by
    simp [u, mul_inv_rev, inv_eq_self_of_mul_self T.hx, inv_eq_self_of_mul_self T.hz,
          mul_self_mul T.hx]
  have hyuk : ∀ k : ℤ, y * u ^ k * y = u ^ k := fun k => by
    rw [Commute.zpow_right hyu k, mul_assoc, T.hy, mul_one]
  have hur : u * r = r * u⁻¹ := by
    have h1' : u * x = x * u⁻¹ := by
      have := congrArg (x * ·) hxu
      simpa [mul_assoc, mul_self_mul T.hx] using this
    have h2' : u⁻¹ * y = y * u⁻¹ := Commute.inv_left hyu.symm
    calc u * r = (u * x) * y := by simp [r, mul_assoc]
      _ = x * (u⁻¹ * y) := by rw [h1', mul_assoc]
      _ = x * (y * u⁻¹) := by rw [h2']
      _ = r * u⁻¹ := by simp [r, mul_assoc]
  have hur_inv : u * r⁻¹ = r⁻¹ * u⁻¹ := by
    have h1' : r⁻¹ * u = u⁻¹ * r⁻¹ := by
      have := congrArg (fun g => r⁻¹ * g * r⁻¹) hur
      simpa [mul_assoc] using this
    have h2' := congrArg (fun g => u * g * u⁻¹) h1'
    simpa [mul_assoc] using h2'
  have hr2_eq : r ^ (2 : ℤ) = r * r := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, zpow_add, zpow_one]
  have hur2 : u * r ^ (2 : ℤ) = r ^ (2 : ℤ) * u := by
    have h1' : u⁻¹ * r = r * u := by
      have := congrArg (fun g => u⁻¹ * g * u) hur
      simpa [mul_assoc] using this.symm
    calc u * r ^ (2 : ℤ) = (u * r) * r := by rw [hr2_eq, ← mul_assoc]
      _ = r * (u⁻¹ * r) := by rw [hur, mul_assoc]
      _ = r * (r * u) := by rw [h1']
      _ = r ^ (2 : ℤ) * u := by rw [hr2_eq, ← mul_assoc]
  have hu_r_odd : ∀ m : ℤ, (m = -3 ∨ m = -1 ∨ m = 1 ∨ m = 3) → u * r ^ m = r ^ m * u⁻¹ := by
    intro m hm
    have hur2_inv : u * r ^ (-2 : ℤ) = r ^ (-2 : ℤ) * u := by
      have := congrArg (fun g => r ^ (-2 : ℤ) * g * r ^ (-2 : ℤ)) hur2
      simpa [mul_assoc, ← zpow_add] using this.symm
    rcases hm with rfl | rfl | rfl | rfl
    · calc u * r ^ (-3 : ℤ) = (u * r ^ (-2 : ℤ)) * r⁻¹ := by
              rw [show (-3 : ℤ) = -2 + -1 by norm_num, zpow_add, zpow_neg_one, ← mul_assoc]
        _ = r ^ (-2 : ℤ) * (u * r⁻¹) := by rw [hur2_inv, mul_assoc]
        _ = r ^ (-2 : ℤ) * (r⁻¹ * u⁻¹) := by rw [hur_inv]
        _ = r ^ (-3 : ℤ) * u⁻¹ := by
              rw [← mul_assoc, ← zpow_neg_one, ← zpow_add]; norm_num
    · simpa [zpow_neg_one] using hur_inv
    · simpa [zpow_one] using hur
    · calc u * r ^ (3 : ℤ) = (u * r ^ (2 : ℤ)) * r := by
              rw [show (3 : ℤ) = 2 + 1 by norm_num, zpow_add, zpow_one, ← mul_assoc]
        _ = r ^ (2 : ℤ) * (u * r) := by rw [hur2, mul_assoc]
        _ = r ^ (2 : ℤ) * (r * u⁻¹) := by rw [hur]
        _ = r ^ (3 : ℤ) * u⁻¹ := by
              rw [← mul_assoc, ← zpow_add_one]; norm_num
  have hu_r_even : ∀ m : ℤ, (m = -2 ∨ m = 0 ∨ m = 2) → u * r ^ m = r ^ m * u := by
    intro m hm
    rcases hm with rfl | rfl | rfl
    · have := congrArg (fun g => r ^ (-2 : ℤ) * g * r ^ (-2 : ℤ)) hur2
      simpa [mul_assoc, ← zpow_add] using this.symm
    · simp
    · exact hur2
  have hT_xz : InvTriple x z y := ⟨T.hx, T.hz, T.hy, T.hx1, T.hz1, T.hy1, T.hxz, T.hxy, T.hyz.symm⟩
  have h_u2 : u ^ 2 = 1 → HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := fun h =>
    hasPow2_swap_yz T.hx T.hy T.hz (hasPow2_of_sq_eq_one hT_xz h)
  have h_u4 : u ^ 4 = 1 → HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := fun h =>
    hasPow2_swap_yz T.hx T.hy T.hz (hasPow2_of_pow4_eq_one hT_xz h)
  rcases s with ⟨m, e, k⟩
  simp only [isGoodCaseA, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
             decide_eq_true_eq] at hgood
  rcases hgood with ⟨⟨⟨⟨hm_lo, hm_hi⟩, ⟨hk_lo, hk_hi⟩⟩, hne000⟩, hnem110⟩
  cases e
  · -- e = false: r^m * u^k = 1
    simp only [evalA, condMul, mul_one] at h1
    have hygy : r ^ (-m) * u ^ k = 1 := by
      have h' := congrArg (fun g => y * g * y) h1
      have hmul : y * (r ^ m * u ^ k) * y = (y * r ^ m * y) * (y * u ^ k * y) := by
        simp [mul_assoc, mul_self_mul T.hy]
      rw [hmul, conj_zpow_inv T.hy hyr m, hyuk k, mul_one, T.hy] at h'
      exact h'
    have hxgx : r ^ (-m) * u ^ (-k) = 1 := by
      have h' := congrArg (fun g => x * g * x) h1
      have hmul : x * (r ^ m * u ^ k) * x = (x * r ^ m * x) * (x * u ^ k * x) := by
        simp [mul_assoc, mul_self_mul T.hx]
      rw [hmul, conj_zpow_inv T.hx hxr m, conj_zpow_inv T.hx hxu k, mul_one, T.hx] at h'
      exact h'
    have hr2m : r ^ (2 * m) = 1 := by
      have hinv : u ^ (-k) * r ^ m = 1 := by
        have := congrArg Inv.inv hygy
        simpa [mul_inv_rev, ← zpow_neg] using this
      have hmul : (r ^ m * u ^ k) * (u ^ (-k) * r ^ m) = 1 := by rw [h1, hinv, mul_one]
      have hsimp : (r ^ m * u ^ k) * (u ^ (-k) * r ^ m) = r ^ (2 * m) := by
        rw [mul_assoc (r ^ m), ← mul_assoc (u ^ k), ← zpow_add, add_neg_cancel, zpow_zero,
            one_mul, ← zpow_add, two_mul]
      rw [hsimp] at hmul
      exact hmul
    have hu2k : u ^ (2 * k) = 1 := by
      have hinv : u ^ k * r ^ m = 1 := by
        have := congrArg Inv.inv hxgx
        simpa [mul_inv_rev, ← zpow_neg] using this
      have hmul : (u ^ k * r ^ m) * (r ^ (-m) * u ^ k) = 1 := by rw [hinv, hygy, mul_one]
      have hsimp : (u ^ k * r ^ m) * (r ^ (-m) * u ^ k) = u ^ (2 * k) := by
        rw [mul_assoc (u ^ k), ← mul_assoc (r ^ m), ← zpow_add, add_neg_cancel, zpow_zero,
            one_mul, ← zpow_add, two_mul]
      rw [hsimp] at hmul
      exact hmul
    have hm_cases : m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with hm | rfl | hm | rfl | hm | rfl | hm
    · -- m odd (-3, -1, 1, 3): z * g * z = r^(-m) * u^(2 - k) = 1 => u^2 = 1!
      have hodd_m : m = -3 ∨ m = -1 ∨ m = 1 ∨ m = 3 := Or.inl hm
      have hzgz : r ^ (-m) * u ^ (2 - k) = 1 := by
        have h' := congrArg (fun g => z * g * z) h1
        have hz_eq : z = x * u := by simp [u, mul_self_mul T.hx]
        have hstep : z * (r ^ m * u ^ k) * z = r ^ (-m) * u ^ (2 - k) := by
          rw [hz_eq]
          calc x * u * (r ^ m * u ^ k) * (x * u)
              = x * (u * r ^ m) * u ^ k * x * u := by simp [mul_assoc]
            _ = x * (r ^ m * u⁻¹) * u ^ k * x * u := by rw [hu_r_odd m hodd_m]
            _ = (x * r ^ m * x) * (x * u ^ (k - 1) * x) * u := by
                have h1'' : u⁻¹ * u ^ k = u ^ (k - 1) := by
                  rw [← zpow_neg_one, ← zpow_add]; ring_nf
                simp [mul_assoc, mul_self_mul T.hx, ← h1'']
            _ = r ^ (-m) * u ^ (-(k - 1)) * u := by
                rw [conj_zpow_inv T.hx hxr m, conj_zpow_inv T.hx hxu (k - 1)]
            _ = r ^ (-m) * u ^ (2 - k) := by
                rw [mul_assoc, ← zpow_add_one]; congr 2; omega
        rw [hstep, mul_one, T.hz] at h'
        exact h'
      have hinv : u ^ k * r ^ m = 1 := by
        have := congrArg Inv.inv hxgx
        simpa [mul_inv_rev, ← zpow_neg] using this
      have hu2 : u ^ 2 = 1 := by
        have hmul : (u ^ k * r ^ m) * (r ^ (-m) * u ^ (2 - k)) = 1 := by rw [hinv, hzgz, mul_one]
        have hsimp : (u ^ k * r ^ m) * (r ^ (-m) * u ^ (2 - k)) = u ^ (2 : ℤ) := by
          rw [mul_assoc (u ^ k), ← mul_assoc (r ^ m), ← zpow_add, add_neg_cancel, zpow_zero,
              one_mul, ← zpow_add]
          congr 1; omega
        rw [hsimp] at hmul
        simpa using hmul
      exact h_u2 hu2
    · -- m = -2: r^(-4) = 1 => r^4 = 1
      apply hasPow2_of_pow4_eq_one T
      have hinv := congrArg Inv.inv hr2m
      simpa [← zpow_neg] using hinv
    · -- m = -1
      have hodd_m : m = -3 ∨ m = -1 ∨ m = 1 ∨ m = 3 := Or.inr (Or.inl hm)
      have hzgz : r ^ (-m) * u ^ (2 - k) = 1 := by
        have h' := congrArg (fun g => z * g * z) h1
        have hz_eq : z = x * u := by simp [u, mul_self_mul T.hx]
        have hstep : z * (r ^ m * u ^ k) * z = r ^ (-m) * u ^ (2 - k) := by
          rw [hz_eq]
          calc x * u * (r ^ m * u ^ k) * (x * u)
              = x * (u * r ^ m) * u ^ k * x * u := by simp [mul_assoc]
            _ = x * (r ^ m * u⁻¹) * u ^ k * x * u := by rw [hu_r_odd m hodd_m]
            _ = (x * r ^ m * x) * (x * u ^ (k - 1) * x) * u := by
                have h1'' : u⁻¹ * u ^ k = u ^ (k - 1) := by
                  rw [← zpow_neg_one, ← zpow_add]; ring_nf
                simp [mul_assoc, mul_self_mul T.hx, ← h1'']
            _ = r ^ (-m) * u ^ (-(k - 1)) * u := by
                rw [conj_zpow_inv T.hx hxr m, conj_zpow_inv T.hx hxu (k - 1)]
            _ = r ^ (-m) * u ^ (2 - k) := by
                rw [mul_assoc, ← zpow_add_one]; congr 2; omega
        rw [hstep, mul_one, T.hz] at h'
        exact h'
      have hinv : u ^ k * r ^ m = 1 := by
        have := congrArg Inv.inv hxgx
        simpa [mul_inv_rev, ← zpow_neg] using this
      have hu2 : u ^ 2 = 1 := by
        have hmul : (u ^ k * r ^ m) * (r ^ (-m) * u ^ (2 - k)) = 1 := by rw [hinv, hzgz, mul_one]
        have hsimp : (u ^ k * r ^ m) * (r ^ (-m) * u ^ (2 - k)) = u ^ (2 : ℤ) := by
          rw [mul_assoc (u ^ k), ← mul_assoc (r ^ m), ← zpow_add, add_neg_cancel, zpow_zero,
              one_mul, ← zpow_add]
          congr 1; omega
        rw [hsimp] at hmul
        simpa using hmul
      exact h_u2 hu2
    · -- m = 0: k ∈ {-2, -1, 1, 2} => u^2 = 1 or u^4 = 1
      have hk0 : k ≠ 0 := by
        intro hk
        subst hk
        simp at hne000
      have hk_cases : k = -2 ∨ k = -1 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · apply h_u4; have := congrArg Inv.inv hu2k; simpa [← zpow_neg] using this
      · apply h_u2; have := congrArg Inv.inv hu2k; simpa [← zpow_neg] using this
      · apply h_u2; simpa using hu2k
      · apply h_u4; simpa using hu2k
    · -- m = 1
      have hodd_m : m = -3 ∨ m = -1 ∨ m = 1 ∨ m = 3 := Or.inr (Or.inr (Or.inl hm))
      have hzgz : r ^ (-m) * u ^ (2 - k) = 1 := by
        have h' := congrArg (fun g => z * g * z) h1
        have hz_eq : z = x * u := by simp [u, mul_self_mul T.hx]
        have hstep : z * (r ^ m * u ^ k) * z = r ^ (-m) * u ^ (2 - k) := by
          rw [hz_eq]
          calc x * u * (r ^ m * u ^ k) * (x * u)
              = x * (u * r ^ m) * u ^ k * x * u := by simp [mul_assoc]
            _ = x * (r ^ m * u⁻¹) * u ^ k * x * u := by rw [hu_r_odd m hodd_m]
            _ = (x * r ^ m * x) * (x * u ^ (k - 1) * x) * u := by
                have h1'' : u⁻¹ * u ^ k = u ^ (k - 1) := by
                  rw [← zpow_neg_one, ← zpow_add]; ring_nf
                simp [mul_assoc, mul_self_mul T.hx, ← h1'']
            _ = r ^ (-m) * u ^ (-(k - 1)) * u := by
                rw [conj_zpow_inv T.hx hxr m, conj_zpow_inv T.hx hxu (k - 1)]
            _ = r ^ (-m) * u ^ (2 - k) := by
                rw [mul_assoc, ← zpow_add_one]; congr 2; omega
        rw [hstep, mul_one, T.hz] at h'
        exact h'
      have hinv : u ^ k * r ^ m = 1 := by
        have := congrArg Inv.inv hxgx
        simpa [mul_inv_rev, ← zpow_neg] using this
      have hu2 : u ^ 2 = 1 := by
        have hmul : (u ^ k * r ^ m) * (r ^ (-m) * u ^ (2 - k)) = 1 := by rw [hinv, hzgz, mul_one]
        have hsimp : (u ^ k * r ^ m) * (r ^ (-m) * u ^ (2 - k)) = u ^ (2 : ℤ) := by
          rw [mul_assoc (u ^ k), ← mul_assoc (r ^ m), ← zpow_add, add_neg_cancel, zpow_zero,
              one_mul, ← zpow_add]
          congr 1; omega
        rw [hsimp] at hmul
        simpa using hmul
      exact h_u2 hu2
    · -- m = 2: r^4 = 1
      exact hasPow2_of_pow4_eq_one T (by simpa using hr2m)
    · -- m = 3
      have hodd_m : m = -3 ∨ m = -1 ∨ m = 1 ∨ m = 3 := Or.inr (Or.inr (Or.inr hm))
      have hzgz : r ^ (-m) * u ^ (2 - k) = 1 := by
        have h' := congrArg (fun g => z * g * z) h1
        have hz_eq : z = x * u := by simp [u, mul_self_mul T.hx]
        have hstep : z * (r ^ m * u ^ k) * z = r ^ (-m) * u ^ (2 - k) := by
          rw [hz_eq]
          calc x * u * (r ^ m * u ^ k) * (x * u)
              = x * (u * r ^ m) * u ^ k * x * u := by simp [mul_assoc]
            _ = x * (r ^ m * u⁻¹) * u ^ k * x * u := by rw [hu_r_odd m hodd_m]
            _ = (x * r ^ m * x) * (x * u ^ (k - 1) * x) * u := by
                have h1'' : u⁻¹ * u ^ k = u ^ (k - 1) := by
                  rw [← zpow_neg_one, ← zpow_add]; ring_nf
                simp [mul_assoc, mul_self_mul T.hx, ← h1'']
            _ = r ^ (-m) * u ^ (-(k - 1)) * u := by
                rw [conj_zpow_inv T.hx hxr m, conj_zpow_inv T.hx hxu (k - 1)]
            _ = r ^ (-m) * u ^ (2 - k) := by
                rw [mul_assoc, ← zpow_add_one]; congr 2; omega
        rw [hstep, mul_one, T.hz] at h'
        exact h'
      have hinv : u ^ k * r ^ m = 1 := by
        have := congrArg Inv.inv hxgx
        simpa [mul_inv_rev, ← zpow_neg] using this
      have hu2 : u ^ 2 = 1 := by
        have hmul : (u ^ k * r ^ m) * (r ^ (-m) * u ^ (2 - k)) = 1 := by rw [hinv, hzgz, mul_one]
        have hsimp : (u ^ k * r ^ m) * (r ^ (-m) * u ^ (2 - k)) = u ^ (2 : ℤ) := by
          rw [mul_assoc (u ^ k), ← mul_assoc (r ^ m), ← zpow_add, add_neg_cancel, zpow_zero,
              one_mul, ← zpow_add]
          congr 1; omega
        rw [hsimp] at hmul
        simpa using hmul
      exact h_u2 hu2
  · -- e = true: r^m * x * u^k = 1
    simp only [evalA, condMul] at h1
    have hyxy : y * x * y = r ^ (-2 : ℤ) * x := by
      have h2 : r ^ (2 : ℤ) * (y * x * y) = x := by
        rw [hr2_eq]
        simp [r, mul_assoc, T.hy, mul_self_mul T.hx, mul_self_mul T.hy]
      have h3 := congrArg (r ^ (-2 : ℤ) * ·) h2
      simpa [← mul_assoc, ← zpow_add] using h3
    have hygy : r ^ (-m - 2) * x * u ^ k = 1 := by
      have h' := congrArg (fun g => y * g * y) h1
      have hstep : y * (r ^ m * x * u ^ k) * y = r ^ (-m - 2) * x * u ^ k := by
        calc y * (r ^ m * x * u ^ k) * y
            = (y * r ^ m * y) * (y * x * y) * (y * u ^ k * y) := by
                simp [mul_assoc, mul_self_mul T.hy]
          _ = r ^ (-m) * (r ^ (-2 : ℤ) * x) * u ^ k := by
              rw [conj_zpow_inv T.hy hyr m, hyxy, hyuk k]
          _ = r ^ (-m - 2) * x * u ^ k := by
              rw [← mul_assoc (r ^ (-m)), ← zpow_add, sub_eq_add_neg]
      rw [hstep, mul_one, T.hy] at h'
      exact h'
    have hr2m2 : r ^ (2 * m + 2) = 1 := by
      have hinv : u ^ (-k) * x * r ^ (m + 2) = 1 := by
        have := congrArg Inv.inv hygy
        rw [mul_inv_rev, mul_inv_rev, inv_eq_self_of_mul_self T.hx, ← zpow_neg, ← zpow_neg,
            inv_one] at this
        have hneg : -(-m - 2) = m + 2 := by omega
        rw [hneg] at this
        simpa [mul_assoc] using this
      have hmul : (r ^ m * x * u ^ k) * (u ^ (-k) * x * r ^ (m + 2)) = 1 := by
        rw [h1, hinv, mul_one]
      have hsimp : (r ^ m * x * u ^ k) * (u ^ (-k) * x * r ^ (m + 2)) = r ^ (2 * m + 2) := by
        calc (r ^ m * x * u ^ k) * (u ^ (-k) * x * r ^ (m + 2))
            = r ^ m * x * (u ^ k * u ^ (-k)) * x * r ^ (m + 2) := by simp [mul_assoc]
          _ = r ^ m * (x * x) * r ^ (m + 2) := by
              rw [← zpow_add, add_neg_cancel, zpow_zero, mul_one]; simp [mul_assoc]
          _ = r ^ (2 * m + 2) := by
              rw [T.hx, mul_one, ← zpow_add]; congr 1; omega
      rw [hsimp] at hmul
      exact hmul
    -- Helper for even m ∈ {-2, 0, 2}: (x*g*x)*(z*g*z) = u^2 = 1!
    have heven_u2 : (m = -2 ∨ m = 0 ∨ m = 2) → HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
      intro hm_ev
      have hxgx : r ^ (-m) * x * u ^ (-k) = 1 := by
        have h' := congrArg (fun g => x * g * x) h1
        have hstep : x * (r ^ m * x * u ^ k) * x = r ^ (-m) * x * u ^ (-k) := by
          calc x * (r ^ m * x * u ^ k) * x
              = (x * r ^ m * x) * x * (x * u ^ k * x) := by
                  simp [mul_assoc, mul_self_mul T.hx]
            _ = r ^ (-m) * x * u ^ (-k) := by
                rw [conj_zpow_inv T.hx hxr m, conj_zpow_inv T.hx hxu k]
        rw [hstep, mul_one, T.hx] at h'
        exact h'
      have hzgz : r ^ (-m) * x * u ^ (2 - k) = 1 := by
        have h' := congrArg (fun g => z * g * z) h1
        have hz_eq : z = x * u := by simp [u, mul_self_mul T.hx]
        have hstep : z * (r ^ m * x * u ^ k) * z = r ^ (-m) * x * u ^ (2 - k) := by
          rw [hz_eq]
          calc x * u * (r ^ m * x * u ^ k) * (x * u)
              = x * (u * r ^ m) * x * u ^ k * x * u := by simp [mul_assoc]
            _ = x * (r ^ m * u) * x * u ^ k * x * u := by rw [hu_r_even m hm_ev]
            _ = (x * r ^ m * x) * (x * u * x) * u ^ k * x * u := by
                simp [mul_assoc, mul_self_mul T.hx]
            _ = r ^ (-m) * u⁻¹ * u ^ k * x * u := by
                rw [conj_zpow_inv T.hx hxr m, hxu]
            _ = r ^ (-m) * (u ^ (k - 1) * x) * u := by
                have h1'' : u⁻¹ * u ^ k = u ^ (k - 1) := by
                  rw [← zpow_neg_one, ← zpow_add]; ring_nf
                simp [mul_assoc, ← h1'']
            _ = r ^ (-m) * (x * u ^ (-(k - 1))) * u := by
                have h1'' : u ^ (k - 1) * x = x * u ^ (-(k - 1)) := by
                  have := congrArg (x * ·) (conj_zpow_inv T.hx hxu (k - 1))
                  simpa [mul_assoc, mul_self_mul T.hx] using this
                rw [h1'']
            _ = r ^ (-m) * x * u ^ (2 - k) := by
                rw [mul_assoc (r ^ (-m)), mul_assoc, ← zpow_add_one, ← mul_assoc]
                congr 2; omega
        rw [hstep, mul_one, T.hz] at h'
        exact h'
      have hu_comm_rm : u ^ (-k) * r ^ (-m) = r ^ (-m) * u ^ (-k) := by
        have hcomm_rm : Commute u (r ^ (-m)) := by
          have h1'' : u * r ^ m = r ^ m * u := hu_r_even m hm_ev
          have h2'' : Commute u (r ^ m) := h1''
          simpa [zpow_neg] using h2''.inv_right
        exact hcomm_rm.zpow_left (-k)
      have hu2 : u ^ 2 = 1 := by
        have hmul : (r ^ (-m) * x * u ^ (-k)) * (r ^ (-m) * x * u ^ (2 - k)) = 1 := by
          rw [hxgx, hzgz, mul_one]
        have hsimp : (r ^ (-m) * x * u ^ (-k)) * (r ^ (-m) * x * u ^ (2 - k)) = u ^ (2 : ℤ) := by
          calc (r ^ (-m) * x * u ^ (-k)) * (r ^ (-m) * x * u ^ (2 - k))
              = r ^ (-m) * x * (u ^ (-k) * r ^ (-m)) * x * u ^ (2 - k) := by simp [mul_assoc]
            _ = r ^ (-m) * x * (r ^ (-m) * u ^ (-k)) * x * u ^ (2 - k) := by rw [hu_comm_rm]
            _ = r ^ (-m) * (x * r ^ (-m) * x) * (x * u ^ (-k) * x) * u ^ (2 - k) := by
                simp [mul_assoc, mul_self_mul T.hx]
            _ = r ^ (-m) * r ^ m * u ^ k * u ^ (2 - k) := by
                rw [conj_zpow_inv T.hx hxr (-m), conj_zpow_inv T.hx hxu (-k), neg_neg, neg_neg]
            _ = u ^ (2 : ℤ) := by
                rw [← zpow_add, neg_add_cancel, zpow_zero, one_mul, ← zpow_add]
                congr 1; omega
        rw [hsimp] at hmul
        simpa using hmul
      exact h_u2 hu2
    have hm_cases : m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- m = -3: r^(-4) = 1 => r^4 = 1
      apply hasPow2_of_pow4_eq_one T
      have := congrArg Inv.inv hr2m2; simpa [← zpow_neg] using this
    · exact heven_u2 (Or.inl rfl)
    · -- m = -1: g = r⁻¹ * x * u^k = y * u^k = 1 => u^(2k) = 1
      have hy_eq : r ^ (-1 : ℤ) * x = y := by
        simp [r, mul_inv_rev, inv_eq_self_of_mul_self T.hx,
              inv_eq_self_of_mul_self T.hy, mul_assoc, T.hx]
      rw [hy_eq] at h1
      have hu2k : u ^ (2 * k) = 1 := by
        have hsq : (y * u ^ k) * (y * u ^ k) = 1 := by rw [h1, mul_one]
        have hstep : (y * u ^ k) * (y * u ^ k) = u ^ (2 * k) := by
          calc (y * u ^ k) * (y * u ^ k) = (y * u ^ k * y) * u ^ k := by simp [mul_assoc]
            _ = u ^ k * u ^ k := by rw [hyuk k]
            _ = u ^ (2 * k) := by rw [← zpow_add, two_mul]
        rw [hstep] at hsq
        exact hsq
      have hk0 : k ≠ 0 := by
        intro hk; subst hk; simp at hnem110
      have hk_cases : k = -2 ∨ k = -1 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · apply h_u4; have := congrArg Inv.inv hu2k; simpa [← zpow_neg] using this
      · apply h_u2; have := congrArg Inv.inv hu2k; simpa [← zpow_neg] using this
      · apply h_u2; simpa using hu2k
      · apply h_u4; simpa using hu2k
    · exact heven_u2 (Or.inr (Or.inl rfl))
    · -- m = 1: r^4 = 1
      exact hasPow2_of_pow4_eq_one T (by simpa using hr2m2)
    · exact heven_u2 (Or.inr (Or.inr rfl))
    · -- m = 3: r^8 = 1
      exact hasPow2_of_pow8_eq_one T (by simpa using hr2m2)

/-- **Theorem 21 (Master Non-Metabelian Theorem A — Centralizer-Product Closure)**:
For ANY group `G` (finite or infinite, solvable or non-solvable!) and distinct involutions `x, y, z`:
if `x * y * x * z * y * z = 1` (equivalently `x * y * x = z * y * z`), then
`Cay3Inv G x y z` unconditionally contains a simple `C_4`, `C_8`, or `C_16`. -/
theorem hasPow2_of_xyxzyz_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (h : x * y * x * z * y * z = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  have hyu : y * (x * z) = (x * z) * y := by
    have h5 := congrArg (fun g => x * (g * (z * y))) h
    have h6 : x * (x * y * x * z * y * z * (z * y)) = y * x * z := by
      simp [mul_assoc, T.hy, mul_self_mul T.hx, mul_self_mul T.hz]
    rw [h6, one_mul] at h5
    simpa [mul_assoc] using h5
  let w : List Sym3 := [.X, .Y, .X, .Y, .X, .Y, .X, .Z, .X, .Z, .Y, .Z, .Y, .X, .Y, .Z]
  have hprod : evalWord x y z w = 1 := by
    rw [evalWord_eq_evalA T hyu w]
    have hr : runA w = (0, false, 0) := by decide
    simp [hr, evalA, condMul]
  rcases hasPow2_of_word_len16 T w rfl (by decide) hprod with hpow | ⟨i, hi16, d, hd, hsub⟩
  · exact hpow
  · have hcheck : ∀ i : Fin 16, ∀ d ∈ ([3, 5, 6, 7] : List ℕ),
        isGoodCaseA (runA (cycSub w i.val d)) = true := by decide
    have hd_mem : d ∈ ([3, 5, 6, 7] : List ℕ) := by
      rcases hd with rfl | rfl | rfl | rfl <;> simp
    have hgood := hcheck ⟨i, hi16⟩ d hd_mem
    rw [evalWord_eq_evalA T hyu] at hsub
    exact hasPow2_of_evalA_eq_one T hyu _ hgood hsub

/-- **Theorem 22 (Corollary — `y` Commutes with `x * z`)**:
For ANY group `G`, if `y * (x * z) = (x * z) * y`, then `Cay3Inv G x y z` has a `2^k`-cycle. -/
theorem hasPow2_of_comm_y_xz {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (hyu : y * (x * z) = (x * z) * y) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  apply hasPow2_of_xyxzyz_eq_one T
  calc x * y * x * z * y * z = x * (y * (x * z)) * y * z := by simp [mul_assoc]
    _ = x * ((x * z) * y) * y * z := by rw [hyu]
    _ = 1 := by simp [mul_assoc, T.hz, mul_self_mul T.hx, mul_self_mul T.hy]

/-! ## Section 7: Grand Master Theorem — Unconditional All-Metabelian 3-Involution Closure -/

/-- Explicit commutator `comm a b = a * b * a⁻¹ * b⁻¹`. -/
def comm {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

/-- A group `G` is metabelian (`G'' = 1`) if every two commutators commute. -/
def IsMetabelian (G : Type*) [Group G] : Prop :=
  ∀ a b c d : G, comm (comm a b) (comm c d) = 1

/-- The universal length-16 metabelian identity word `[[x, y], [z, x*y]]`. -/
def W16_meta : List Sym3 :=
  [.X, .Y, .X, .Y, .Z, .X, .Y, .Z, .Y, .X, .Y, .X, .Z, .Y, .X, .Z]

/-- **Theorem 23 (Metabelian Length-16 Identity)**: In ANY metabelian group `G` with
involutions `x, y, z`, `evalWord x y z W16_meta = 1`. -/
theorem metabelian_W16_prod_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (hM : IsMetabelian G) : evalWord x y z W16_meta = 1 := by
  have h1 := hM x y z (x * y)
  have hxinv : x⁻¹ = x := inv_eq_self_of_mul_self T.hx
  have hyinv : y⁻¹ = y := inv_eq_self_of_mul_self T.hy
  have hzinv : z⁻¹ = z := inv_eq_self_of_mul_self T.hz
  have hc1 : comm x y = x * y * x * y := by simp [comm, hxinv, hyinv, mul_assoc]
  have hc2 : comm z (x * y) = z * x * y * z * y * x := by
    simp [comm, mul_inv_rev, hxinv, hyinv, hzinv, mul_assoc]
  have hc1_inv : (comm x y)⁻¹ = y * x * y * x := by
    rw [hc1]; simp [mul_inv_rev, hxinv, hyinv, mul_assoc]
  have hc2_inv : (comm z (x * y))⁻¹ = x * y * z * y * x * z := by
    rw [hc2]; simp [mul_inv_rev, hxinv, hyinv, hzinv, mul_assoc]
  have heq : comm (comm x y) (comm z (x * y)) = evalWord x y z W16_meta := by
    rw [comm, hc1_inv, hc2_inv, hc1, hc2]
    simp [W16_meta, evalWord, evalSym, mul_assoc, mul_self_mul T.hx, mul_self_mul T.hy]
  rw [← heq]
  exact h1

/-- Pure-Lean stack reducer for `List Sym3` (cancels adjacent identical involutions). -/
def reduceSym (w : List Sym3) : List Sym3 :=
  w.foldr (fun c acc =>
    match acc with
    | a :: rest => if a == c then rest else c :: a :: rest
    | [] => [c]) []

/-- Pure-Lean cyclic reducer (strips matching first/last letters after `reduceSym`). -/
def cycStrip : ℕ → List Sym3 → List Sym3
  | 0, w => w
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | n + 1, a :: b :: t' =>
    if a == (b :: t').getLast (List.cons_ne_nil _ _) then
      cycStrip n (b :: t').dropLast
    else
      a :: b :: t'

def cycReduceSym (w : List Sym3) : List Sym3 :=
  let r := reduceSym w
  cycStrip r.length r

private theorem evalWord_reduceSym {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (w : List Sym3) : evalWord x y z (reduceSym w) = evalWord x y z w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    simp only [reduceSym, List.foldr_cons]
    change evalWord x y z (match reduceSym cs with
      | a :: rest => if a == c then rest else c :: a :: rest
      | [] => [c]) = evalWord x y z (c :: cs)
    rw [evalWord_cons, ← ih]
    cases h : reduceSym cs with
    | nil => simp [evalWord]
    | cons a rest =>
      by_cases hac : a = c
      · subst hac
        simp only [beq_self_eq_true, ite_true, evalWord_cons, ← mul_assoc,
                   evalSym_mul_self T a, one_mul]
      · have hne : (a == c) = false := beq_false_of_ne hac
        simp [hne, evalWord_cons]

private theorem evalWord_cycStrip_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (n : ℕ) (w : List Sym3) (hw : evalWord x y z w = 1) :
    evalWord x y z (cycStrip n w) = 1 := by
  induction n generalizing w with
  | zero => exact hw
  | succ n ih =>
    cases w with
    | nil => exact hw
    | cons a t =>
      cases t with
      | nil => exact hw
      | cons b t' =>
        simp only [cycStrip]
        split_ifs with hcond
        · have hlast : a = (b :: t').getLast (List.cons_ne_nil _ _) := eq_of_beq hcond
          apply ih
          have hdecomp : b :: t' = (b :: t').dropLast ++ [(b :: t').getLast (List.cons_ne_nil _ _)] :=
            (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
          have h1 : evalSym x y z a * (evalWord x y z (b :: t').dropLast * evalSym x y z a) = 1 := by
            rw [evalWord_cons] at hw
            conv_lhs at hw => rw [hdecomp]
            rw [evalWord_append] at hw
            simpa [evalWord, hlast] using hw
          have h2 := congrArg (fun g => evalSym x y z a * g * evalSym x y z a) h1
          simpa [mul_assoc, evalSym_mul_self T a, mul_self_mul (evalSym_mul_self T a)] using h2
        · exact hw

private theorem evalWord_cycReduceSym_eq_one {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (w : List Sym3) (hw : evalWord x y z w = 1) :
    evalWord x y z (cycReduceSym w) = 1 := by
  apply evalWord_cycStrip_eq_one T
  rw [evalWord_reduceSym T w]
  exact hw

/-- Permutations of `{X, Y, Z}`. -/
inductive Perm3
  | pid | pxy | pyz | pxz | pxyz | pxzy
  deriving DecidableEq, Repr

def applyPerm (p : Perm3) : Sym3 → Sym3
  | .X => match p with
          | .pid | .pyz => .X
          | .pxy | .pxyz => .Y
          | .pxz | .pxzy => .Z
  | .Y => match p with
          | .pid | .pxz => .Y
          | .pxy | .pxzy => .X
          | .pyz | .pxyz => .Z
  | .Z => match p with
          | .pid | .pxy => .Z
          | .pyz | .pxzy => .Y
          | .pxz | .pxyz => .X

def allPerms : List Perm3 := [.pid, .pxy, .pyz, .pxz, .pxyz, .pxzy]

/-- The 10 canonical closed short relations (lengths 3..7). -/
def knownCanonRels : List (List Sym3) :=
  [ [.X, .Y, .Z],
    [.X, .Y, .X, .Y],
    [.X, .Y, .X, .Z],
    [.X, .Y, .X, .Y, .Z],
    [.X, .Y, .X, .Y, .X, .Z],
    [.X, .Y, .X, .Z, .Y, .Z],
    [.X, .Y, .Z, .X, .Y, .Z],
    [.X, .Y, .X, .Y, .X, .Y, .Z],
    [.X, .Y, .X, .Y, .Z, .X, .Z],
    [.X, .Y, .X, .Z, .X, .Y, .Z] ]

/-- Pure-Lean check whether a reduced word `w` is either impossible (len 1 or 2 with distinct letters)
or matches one of `knownCanonRels` up to `S_3` permutation, reversal, and cyclic rotation. -/
def matchesKnownRel (w : List Sym3) : Bool :=
  let cr := cycReduceSym w
  (cr.length == 1) ||
  (cr.length == 2 && match cr with | [a, b] => a != b | _ => false) ||
  allPerms.any (fun p =>
    let wp := cr.map (applyPerm p)
    knownCanonRels.any (fun rel =>
      (List.range wp.length).any (fun r =>
        cycRot wp r == rel || cycRot wp.reverse r == rel)))

private theorem hasPow2_of_knownCanonRel {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (rel : List Sym3) (hmem : rel ∈ knownCanonRels) (h1 : evalWord x y z rel = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  simp only [knownCanonRels, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasPow2_of_xyz_eq_one T (by simpa [evalWord, evalSym, mul_assoc] using h1)
  · exact hasPow2_of_sq_eq_one T (by simpa [evalWord, evalSym, pow_two, mul_assoc] using h1)
  · exact hasPow2_of_xyxz_eq_one T (by simpa [evalWord, evalSym, mul_assoc] using h1)
  · exact hasPow2_of_xyxyz_eq_one T (by simpa [evalWord, evalSym, mul_assoc] using h1)
  · exact hasPow2_of_xyxyxz_eq_one T (by simpa [evalWord, evalSym, mul_assoc] using h1)
  · exact hasPow2_of_xyxzyz_eq_one T (by simpa [evalWord, evalSym, mul_assoc] using h1)
  · exact hasPow2_of_xyz_sq_eq_one T (by simpa [evalWord, evalSym, mul_assoc] using h1)
  · exact hasPow2_of_xyxyxyz_eq_one T (by simpa [evalWord, evalSym, mul_assoc] using h1)
  · exact hasPow2_of_xyxyzxz_eq_one T (by simpa [evalWord, evalSym, mul_assoc] using h1)
  · exact hasPow2_of_xyxzxyz_eq_one T (by simpa [evalWord, evalSym, mul_assoc] using h1)

private theorem hasPow2_of_perm_rel {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (p : Perm3) (rel : List Sym3) (hmem : rel ∈ knownCanonRels)
    (cr : List Sym3) (hcr : evalWord x y z cr = 1)
    (hmatch : ∃ r, cycRot (cr.map (applyPerm p)) r = rel ∨
                   cycRot (cr.map (applyPerm p)).reverse r = rel) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  have hT_yxz : InvTriple y x z := ⟨T.hy, T.hx, T.hz, T.hy1, T.hx1, T.hz1, T.hxy.symm, T.hyz, T.hxz⟩
  have hT_xzy : InvTriple x z y := ⟨T.hx, T.hz, T.hy, T.hx1, T.hz1, T.hy1, T.hxz, T.hxy, T.hyz.symm⟩
  have hT_zyx : InvTriple z y x := ⟨T.hz, T.hy, T.hx, T.hz1, T.hy1, T.hx1, T.hyz.symm, T.hxz.symm, T.hxy.symm⟩
  have hT_zxy : InvTriple z x y := ⟨T.hz, T.hx, T.hy, T.hz1, T.hx1, T.hy1, T.hxz.symm, T.hyz.symm, T.hxy⟩
  have hT_yzx : InvTriple y z x := ⟨T.hy, T.hz, T.hx, T.hy1, T.hz1, T.hx1, T.hyz, T.hxy.symm, T.hxz.symm⟩
  have hmap_eval : ∀ (u : List Sym3) (a b c : G),
      (∀ s : Sym3, evalSym a b c (applyPerm p s) = evalSym x y z s) →
      evalWord a b c (u.map (applyPerm p)) = evalWord x y z u := by
    intro u a b c hfun
    simp only [evalWord, List.map_map]
    congr 1
    apply List.map_congr_left
    intro s _
    exact hfun s
  have hclose : ∀ (a b c : G) (Tabc : InvTriple a b c),
      (∀ s : Sym3, evalSym a b c (applyPerm p s) = evalSym x y z s) →
      (HasPow2Cycle (Cay3Inv G a b c Tabc.hx Tabc.hy Tabc.hz) →
        HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz)) →
      HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
    intro a b c Tabc hfun hback
    apply hback
    apply hasPow2_of_knownCanonRel Tabc rel hmem
    have hwp : evalWord a b c (cr.map (applyPerm p)) = 1 := by
      rw [hmap_eval cr a b c hfun, hcr]
    rcases hmatch with ⟨r, hrot | hrev⟩
    · rw [← hrot]; exact evalWord_cycRot_eq_one _ hwp r
    · rw [← hrev]
      apply evalWord_cycRot_eq_one
      rw [evalWord_reverse Tabc, hwp, inv_one]
  cases p
  · exact hclose x y z T (fun s => by cases s <;> rfl) id
  · exact hclose y x z hT_yxz (fun s => by cases s <;> rfl) (hasPow2_swap_xy T.hx T.hy T.hz)
  · exact hclose x z y hT_xzy (fun s => by cases s <;> rfl) (hasPow2_swap_yz T.hx T.hy T.hz)
  · exact hclose z y x hT_zyx (fun s => by cases s <;> rfl) (hasPow2_swap_xz T.hx T.hy T.hz)
  · exact hclose z x y hT_zxy (fun s => by cases s <;> rfl)
      (fun h => hasPow2_swap_xz T.hx T.hy T.hz (hasPow2_swap_yz T.hz T.hy T.hx h))
  · exact hclose y z x hT_yzx (fun s => by cases s <;> rfl)
      (fun h => hasPow2_swap_xy T.hx T.hy T.hz (hasPow2_swap_yz T.hy T.hx T.hz h))

private theorem hasPow2_of_matchesKnownRel {G : Type*} [Group G] {x y z : G} (T : InvTriple x y z)
    (w : List Sym3) (hm : matchesKnownRel w = true) (hw : evalWord x y z w = 1) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  have hcr : evalWord x y z (cycReduceSym w) = 1 := evalWord_cycReduceSym_eq_one T w hw
  simp only [matchesKnownRel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with (hlen1 | ⟨hlen2, hne2⟩) | hany
  · exfalso
    cases hc : cycReduceSym w with
    | nil => simp [hc] at hlen1
    | cons a t =>
      cases t with
      | nil =>
        rw [hc] at hcr
        exact evalSym_ne_one T a (by simpa [evalWord] using hcr)
      | cons _ _ => simp [hc] at hlen1
  · exfalso
    cases hc : cycReduceSym w with
    | nil => simp [hc] at hlen2
    | cons a t =>
      cases t with
      | nil => simp [hc] at hlen2
      | cons b t' =>
        cases t' with
        | nil =>
          rw [hc] at hcr hne2
          have hab : a ≠ b := by simpa using hne2
          have hmul : evalSym x y z a * evalSym x y z b = 1 := by
            simpa [evalWord] using hcr
          have heq : evalSym x y z a = evalSym x y z b := by
            have := congrArg (· * evalSym x y z b) hmul
            simpa [mul_assoc, evalSym_mul_self T b] using this
          exact hab (evalSym_inj T heq)
        | cons _ _ => simp [hc] at hlen2
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨p, _, hany2⟩
    rw [List.any_eq_true] at hany2
    rcases hany2 with ⟨rel, hrel_mem, hany3⟩
    rw [List.any_eq_true] at hany3
    rcases hany3 with ⟨r, _, hrot_eq⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hrot_eq
    exact hasPow2_of_perm_rel T p rel hrel_mem (cycReduceSym w) hcr ⟨r, hrot_eq⟩

/-- **Theorem 24 (GRAND MASTER THEOREM — Unconditional All-Metabelian 3-Involution Closure)**:
For EVERY metabelian group `G` (`G'' = 1`, finite OR infinite!) and EVERY triple of distinct
non-identity involutions `x, y, z ∈ G`, the cubic Cayley graph `Cay3Inv G x y z`
UNCONDITIONALLY contains a genuine simple cycle of length `4`, `8`, or `16` — with
**ZERO girth restriction** and **ZERO finiteness assumption**. -/
theorem metabelian_cay3Inv_has_pow2_cycle {G : Type*} [Group G] {x y z : G}
    (T : InvTriple x y z) (hM : IsMetabelian G) :
    HasPow2Cycle (Cay3Inv G x y z T.hx T.hy T.hz) := by
  have hprod : evalWord x y z W16_meta = 1 := metabelian_W16_prod_eq_one T hM
  rcases hasPow2_of_word_len16 T W16_meta rfl (by decide) hprod with hpow | ⟨i, hi16, d, hd, hsub⟩
  · exact hpow
  · have hcheck : ∀ i : Fin 16, ∀ d ∈ ([3, 5, 6, 7] : List ℕ),
        matchesKnownRel (cycSub W16_meta i.val d) = true := by decide
    have hd_mem : d ∈ ([3, 5, 6, 7] : List ℕ) := by
      rcases hd with rfl | rfl | rfl | rfl <;> simp
    exact hasPow2_of_matchesKnownRel T (cycSub W16_meta i d) (hcheck ⟨i, hi16⟩ d hd_mem) hsub

end E64Wave10Agent7
