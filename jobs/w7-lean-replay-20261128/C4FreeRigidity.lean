/-
JSP-000101 (Erdős Problem #85):
All-Odd-k C₄-Free k²-Vertex Structural Rigidity, Universal High-Degree Bound,
and Exact Base-Case Obstruction (f(9) ≤ 3) + C₅ / Petersen Witnesses.

Self-contained zero-dependency Lean 4 formalization.
Verified with `lean -DwarningAsError=true`, zero `sorry`, standard axioms only.
-/

namespace JSP000101

/-! ### Section 1: Elementary List & Counting Helpers -/

private theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have h : (List.finRange n)[i.val]'(by rw [List.length_finRange]; exact i.isLt) = i := by
    simp [List.getElem_finRange]
  rw [← h]
  exact List.getElem_mem _

private theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  simp only [List.getElem_finRange] at heq
  have : i = j := congrArg Fin.val heq
  omega

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases p x
    · exact nodup_filter p hxs
    · exact List.nodup_cons.mpr ⟨fun hmem => hx (List.mem_filter.mp hmem).1, nodup_filter p hxs⟩

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_map_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, listSum]
    have ih := listSum_map_add f g xs
    omega

theorem listSum_map_const {α : Type} (c : Nat) :
    ∀ l : List α, listSum (l.map (fun _ => c)) = l.length * c
  | [] => by simp [listSum]
  | _ :: xs => by
    simp only [List.map_cons, listSum, List.length_cons]
    have ih := listSum_map_const c xs
    have hmul : (xs.length + 1) * c = c + xs.length * c := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem listSum_map_le {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → listSum (l.map f) ≤ listSum (l.map g)
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [List.map_cons, listSum]
    have hx : f x ≤ g x := h x (List.Mem.head xs)
    have hxs : listSum (xs.map f) ≤ listSum (xs.map g) :=
      listSum_map_le f g xs (fun y hy => h y (List.Mem.tail x hy))
    omega

theorem listSum_map_eq_of_le {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → listSum (l.map f) = listSum (l.map g) →
      ∀ x ∈ l, f x = g x
  | [], _, _, _, hmem => nomatch hmem
  | x :: xs, hle, heq, y, hy => by
    simp only [List.map_cons, listSum] at heq
    have hx : f x ≤ g x := hle x (List.Mem.head xs)
    have hxs : listSum (xs.map f) ≤ listSum (xs.map g) :=
      listSum_map_le f g xs (fun z hz => hle z (List.Mem.tail x hz))
    have hfx : f x = g x := by omega
    have hsum : listSum (xs.map f) = listSum (xs.map g) := by omega
    cases hy with
    | head => exact hfx
    | tail _ hy' =>
      exact listSum_map_eq_of_le f g xs (fun z hz => hle z (List.Mem.tail x hz)) hsum y hy'

theorem listSum_map_congr {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → listSum (l.map f) = listSum (l.map g)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, listSum]
    rw [h x (List.Mem.head xs), listSum_map_congr f g xs (fun y hy => h y (List.Mem.tail x hy))]

theorem listSum_swap {α β : Type} (f : α → β → Nat) :
    ∀ (la : List α) (lb : List β),
      listSum (la.map (fun a => listSum (lb.map (fun b => f a b)))) =
      listSum (lb.map (fun b => listSum (la.map (fun a => f a b))))
  | [], lb => by
    simp only [List.map_nil, listSum]
    have h0 : listSum (lb.map (fun _ => 0)) = lb.length * 0 := listSum_map_const 0 lb
    omega
  | a :: as, lb => by
    simp only [List.map_cons, listSum]
    rw [listSum_swap f as lb]
    rw [← listSum_map_add (fun b => f a b) (fun b => listSum (as.map (fun a' => f a' b))) lb]

theorem countP_eq_listSum {α : Type} (p : α → Bool) :
    ∀ l : List α, l.countP p = listSum (l.map (fun x => if p x then 1 else 0))
  | [] => rfl
  | x :: xs => by
    simp only [List.countP_cons, List.map_cons, listSum]
    have ih := countP_eq_listSum p xs
    cases hpx : p x <;> simp [ih] <;> omega

theorem countP_split {α : Type} (p q : α → Bool) :
    ∀ l : List α, l.countP p = l.countP (fun x => p x && q x) + l.countP (fun x => p x && !q x)
  | [] => rfl
  | x :: xs => by
    simp only [List.countP_cons]
    have ih := countP_split p q xs
    cases hpx : p x <;> cases hqx : q x <;> simp [ih] <;> omega

theorem countP_le_length {α : Type} (p : α → Bool) :
    ∀ l : List α, l.countP p ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.countP_cons, List.length_cons]
    have ih := countP_le_length p xs
    cases p x <;> simp <;> omega

theorem countP_mono {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [List.countP_cons]
    have ih := countP_mono p q xs (fun y hy hp => h y (List.Mem.tail x hy) hp)
    cases hpx : p x
    · cases q x <;> simp <;> omega
    · have hqx : q x = true := h x (List.Mem.head xs) hpx
      simp [hqx]
      omega

theorem countP_congr {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = q x) → l.countP p = l.countP q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.countP_cons]
    rw [h x (List.Mem.head xs), countP_congr p q xs (fun y hy => h y (List.Mem.tail x hy))]

theorem countP_eq_zero_iff {α : Type} (p : α → Bool) :
    ∀ l : List α, l.countP p = 0 ↔ ∀ x ∈ l, p x = false
  | [] => ⟨(fun _ _ h => nomatch h), (fun _ => rfl)⟩
  | x :: xs => by
    simp only [List.countP_cons]
    have ih := countP_eq_zero_iff p xs
    constructor
    · intro h y hy
      cases hpx : p x
      · cases hy with
        | head => exact hpx
        | tail _ hy' =>
          simp [hpx] at h
          exact h y hy'
      · simp [hpx] at h
    · intro h
      have hpx : p x = false := h x (List.Mem.head xs)
      have hxs : xs.countP p = 0 := ih.mpr (fun y hy => h y (List.Mem.tail x hy))
      simp [hpx, hxs]

theorem countP_pos_iff {α : Type} (p : α → Bool) (l : List α) :
    0 < l.countP p ↔ ∃ x ∈ l, p x = true := by
  constructor
  · intro h
    induction l with
    | nil => simp at h
    | cons a as ih =>
      simp only [List.countP_cons] at h
      cases hpa : p a
      · simp only [hpa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        obtain ⟨x, hx, hpx⟩ := ih h
        exact ⟨x, List.Mem.tail a hx, hpx⟩
      · exact ⟨a, List.Mem.head as, hpa⟩
  · intro ⟨x, hx, hpx⟩
    induction l with
    | nil => nomatch hx
    | cons a as ih =>
      simp only [List.countP_cons]
      cases hx with
      | head => simp [hpx]
      | tail _ hx' =>
        have hpos := ih hx'
        cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega

theorem countP_le_one_of_unique {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ l : List α, l.Nodup →
      (∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b) → l.countP p ≤ 1
  | [], _, _ => Nat.zero_le 1
  | x :: xs, hnd, huniq => by
    simp only [List.countP_cons]
    have ⟨hxnot, hndxs⟩ := List.nodup_cons.mp hnd
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact countP_le_one_of_unique p xs hndxs (fun a ha b hb hpa hpb =>
        huniq a (List.Mem.tail x ha) b (List.Mem.tail x hb) hpa hpb)
    · simp only [↓reduceIte]
      have hzero : xs.countP p = 0 := (countP_eq_zero_iff p xs).mpr (fun y hy => by
        cases hpy : p y
        · rfl
        · have heq : y = x := huniq y (List.Mem.tail x hy) x (List.Mem.head xs) hpy hpx
          subst heq
          exact False.elim (hxnot hy))
      omega

theorem countP_eq_one_of_mem_unique {α : Type} [DecidableEq α] (p : α → Bool)
    (l : List α) (hnd : l.Nodup) (a : α) (ha : a ∈ l) (hpa : p a = true)
    (huniq : ∀ b ∈ l, p b = true → b = a) : l.countP p = 1 := by
  have hle : l.countP p ≤ 1 := countP_le_one_of_unique p l hnd (fun x hx y hy hpx hpy => by
    rw [huniq x hx hpx, huniq y hy hpy])
  have hpos : 0 < l.countP p := (countP_pos_iff p l).mpr ⟨a, ha, hpa⟩
  omega

theorem exists_two_of_countP_ge_two {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ l : List α, l.Nodup → 2 ≤ l.countP p →
      ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ p a = true ∧ p b = true
  | [], _, h => by simp at h
  | x :: xs, hnd, h => by
    simp only [List.countP_cons] at h
    have ⟨hxnot, hndxs⟩ := List.nodup_cons.mp hnd
    cases hpx : p x
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨a, ha, b, hb, hab, hpa, hpb⟩ := exists_two_of_countP_ge_two p xs hndxs h
      exact ⟨a, List.Mem.tail x ha, b, List.Mem.tail x hb, hab, hpa, hpb⟩
    · simp only [hpx, ↓reduceIte] at h
      have hpos : 0 < xs.countP p := by omega
      obtain ⟨b, hb, hpb⟩ := (countP_pos_iff p xs).mp hpos
      have hne : x ≠ b := fun heq => hxnot (heq ▸ hb)
      exact ⟨x, List.Mem.head xs, b, List.Mem.tail x hb, hne, hpx, hpb⟩

theorem countP_filter_eq {α : Type} (p q : α → Bool) :
    ∀ l : List α, (l.filter q).countP p = l.countP (fun x => q x && p x)
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, List.countP_cons]
    have ih := countP_filter_eq p q xs
    cases hqx : q x <;> cases hpx : p x <;> simp [ih, List.countP_cons, hpx]

theorem length_filter_eq_countP {α : Type} (q : α → Bool) :
    ∀ l : List α, (l.filter q).length = l.countP q
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, List.countP_cons]
    have ih := length_filter_eq_countP q xs
    cases hqx : q x <;> simp [ih]

theorem countP_true_eq_length {α : Type} :
    ∀ l : List α, l.countP (fun _ => true) = l.length
  | [] => rfl
  | _ :: xs => by
    simp only [List.countP_cons, List.length_cons, ↓reduceIte]
    have ih := countP_true_eq_length xs
    omega

/-- Handshaking parity lemma for any symmetric irreflexive Boolean relation on a list. -/
theorem listSum_symm_irrefl_even {α : Type} (rel : α → α → Bool)
    (hsymm : ∀ x y, rel x y = rel y x) (hirrefl : ∀ x, rel x x = false) :
    ∀ l : List α, listSum (l.map (fun x => l.countP (fun y => rel x y))) % 2 = 0
  | [] => rfl
  | a :: xs => by
    simp only [List.map_cons, listSum]
    have ha_self : (a :: xs).countP (fun y => rel a y) = xs.countP (fun y => rel a y) := by
      simp [List.countP_cons, hirrefl]
    rw [ha_self]
    have hsplit :
        listSum (xs.map (fun x => xs.countP (fun y => rel x y) + (if rel x a then 1 else 0))) =
        listSum (xs.map (fun x => xs.countP (fun y => rel x y))) +
        listSum (xs.map (fun x => if rel x a then 1 else 0)) :=
      listSum_map_add (fun x => xs.countP (fun y => rel x y)) (fun x => if rel x a then 1 else 0) xs
    have hstep :
        listSum (xs.map (fun x => (a :: xs).countP (fun y => rel x y))) =
        listSum (xs.map (fun x => xs.countP (fun y => rel x y))) +
        xs.countP (fun y => rel a y) := by
      have hcongr :
          listSum (xs.map (fun x => (a :: xs).countP (fun y => rel x y))) =
          listSum (xs.map (fun x => xs.countP (fun y => rel x y) + (if rel x a then 1 else 0))) := by
        apply listSum_map_congr
        intro x _
        simp only [List.countP_cons]
      rw [hcongr, hsplit]
      have hsymm_cnt : listSum (xs.map (fun x => if rel x a then 1 else 0)) = xs.countP (fun y => rel a y) := by
        rw [countP_eq_listSum]
        apply listSum_map_congr
        intro x _
        rw [hsymm x a]
      rw [hsymm_cnt]
    rw [hstep]
    have ih := listSum_symm_irrefl_even rel hsymm hirrefl xs
    omega

/-! ### Section 2: Finite Simple Graphs and C₄-Freeness -/

structure SimpleGraphFin (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

def C4Free {n : Nat} (G : SimpleGraphFin n) : Prop :=
  ∀ a b c d : Fin n,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    G.adj a b = true → G.adj b c = true → G.adj c d = true → G.adj d a = false

def deg {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Nat :=
  (List.finRange n).countP (fun u => G.adj v u)

def commonNeighbors {n : Nat} (G : SimpleGraphFin n) (x y : Fin n) : Nat :=
  (List.finRange n).countP (fun z => G.adj x z && G.adj y z)

def sumDeg {n : Nat} (G : SimpleGraphFin n) : Nat :=
  listSum ((List.finRange n).map (deg G))

theorem sumDeg_even {n : Nat} (G : SimpleGraphFin n) : sumDeg G % 2 = 0 :=
  listSum_symm_irrefl_even G.adj G.symm G.loopless (List.finRange n)

theorem adj_ne {n : Nat} (G : SimpleGraphFin n) {u v : Fin n} (h : G.adj u v = true) : u ≠ v := by
  intro heq
  subst heq
  rw [G.loopless] at h
  exact Bool.noConfusion h

theorem c4Free_iff_commonNeighbors_le_one {n : Nat} (G : SimpleGraphFin n) :
    C4Free G ↔ ∀ x y : Fin n, x ≠ y → commonNeighbors G x y ≤ 1 := by
  constructor
  · intro hc4 x y hxy
    apply countP_le_one_of_unique _ (List.finRange n) (nodup_finRange n)
    intro a _ b _ hpa hpb
    apply Classical.byContradiction
    intro hab
    simp only [Bool.and_eq_true] at hpa hpb
    have hxa : x ≠ a := adj_ne G hpa.1
    have hya : y ≠ a := adj_ne G hpa.2
    have hxb : x ≠ b := adj_ne G hpb.1
    have hyb : y ≠ b := adj_ne G hpb.2
    have hcontra := hc4 x a y b hxa hxy hxb hya.symm hab hyb
      hpa.1 (G.symm y a ▸ hpa.2) hpb.2
    rw [G.symm b x] at hcontra
    rw [hpb.1] at hcontra
    exact Bool.noConfusion hcontra
  · intro hcn a b c d hab hac had hbc hbd hcd h1 h2 h3
    cases h4 : G.adj d a
    · rfl
    · exfalso
      have hle : commonNeighbors G a c ≤ 1 := hcn a c hac
      have hb_ok : (G.adj a b && G.adj c b) = true := by
        simp [h1, G.symm c b, h2]
      have hd_ok : (G.adj a d && G.adj c d) = true := by
        simp [G.symm a d, h4, h3]
      have hge2 : 2 ≤ commonNeighbors G a c := by
        rw [commonNeighbors, countP_split _ (fun z => decide (z = b))]
        have h1b : (List.finRange n).countP (fun z => (G.adj a z && G.adj c z) && decide (z = b)) = 1 := by
          apply countP_eq_one_of_mem_unique _ _ (nodup_finRange n) b (mem_finRange b)
          · simp [hb_ok]
          · intro z _ hz
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
            exact hz.2
        have h1d : 0 < (List.finRange n).countP (fun z => (G.adj a z && G.adj c z) && !decide (z = b)) := by
          rw [countP_pos_iff]
          exact ⟨d, mem_finRange d, by simp [hd_ok, hbd.symm]⟩
        omega
      omega

/-! ### Section 3: All-Odd-k Structural Rigidity Theorems on k² Vertices -/

def inW {n : Nat} (G : SimpleGraphFin n) (v w : Fin n) : Bool :=
  decide (w ≠ v) && !G.adj v w

def blockSize {n : Nat} (G : SimpleGraphFin n) (v u : Fin n) : Nat :=
  (List.finRange n).countP (fun w => inW G v w && G.adj u w)

def highDegCount {n : Nat} (G : SimpleGraphFin n) (k : Nat) : Nat :=
  (List.finRange n).countP (fun v => decide (deg G v = k + 1))

/-- Theorem 1 (Parity Forcing): For odd k, any graph on k² vertices with δ(G) ≥ k has a vertex of degree ≥ k + 1. -/
theorem exists_deg_ge_succ {k : Nat} (hk_odd : k % 2 = 1) (G : SimpleGraphFin (k * k))
    (hmin : ∀ v : Fin (k * k), k ≤ deg G v) :
    ∃ v : Fin (k * k), k + 1 ≤ deg G v := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ v ∈ List.finRange (k * k), deg G v = k := by
    intro v _
    have hle : ¬ (k + 1 ≤ deg G v) := fun h => hno ⟨v, h⟩
    have hge : k ≤ deg G v := hmin v
    omega
  have hsum : sumDeg G = k * k * k := by
    rw [sumDeg, listSum_map_congr (deg G) (fun _ => k) (List.finRange (k * k)) hall]
    rw [listSum_map_const, List.length_finRange]
  have heven : sumDeg G % 2 = 0 := sumDeg_even G
  rw [hsum] at heven
  have hodd : (k * k * k) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod k k, hk_odd]
  omega

/-- Fundamental degree decomposition of u ∈ N(v): deg(u) = 1 + |N(u) ∩ N(v)| + |N(u) ∩ W|. -/
theorem deg_neighbor_decomp {n : Nat} (G : SimpleGraphFin n) (v u : Fin n) (hvu : G.adj v u = true) :
    deg G u = 1 + commonNeighbors G v u + blockSize G v u := by
  rw [deg, countP_split _ (fun w => decide (w = v))]
  have hv_cnt : (List.finRange n).countP (fun w => G.adj u w && decide (w = v)) = 1 := by
    apply countP_eq_one_of_mem_unique _ _ (nodup_finRange n) v (mem_finRange v)
    · simp [G.symm u v, hvu]
    · intro b _ hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact hb.2
  rw [hv_cnt]
  rw [countP_split _ (fun w => G.adj v w)]
  have hnv : (List.finRange n).countP (fun w => (G.adj u w && !decide (w = v)) && G.adj v w) =
      commonNeighbors G v u := by
    rw [commonNeighbors]
    apply countP_congr
    intro w _
    cases hvw : G.adj v w
    · simp
    · have hwv : w ≠ v := (adj_ne G hvw).symm
      simp [hwv]
  have hw_cnt : (List.finRange n).countP (fun w => (G.adj u w && !decide (w = v)) && !G.adj v w) =
      blockSize G v u := by
    rw [blockSize]
    apply countP_congr
    intro w _
    simp only [inW]
    cases huw : G.adj u w <;> cases hvw : G.adj v w <;> cases dec : decide (w = v) <;>
      simp_all
  rw [hnv, hw_cnt]
  omega

/-- Size of W = V \ N[v] is n - 1 - deg(v). -/
theorem card_W {n : Nat} (G : SimpleGraphFin n) (v : Fin n) :
    (List.finRange n).countP (inW G v) + 1 + deg G v = n := by
  have htot : (List.finRange n).countP (fun _ => true) = n := by
    rw [countP_true_eq_length, List.length_finRange]
  rw [countP_split _ (fun w => decide (w = v))] at htot
  have hv1 : (List.finRange n).countP (fun w => true && decide (w = v)) = 1 := by
    apply countP_eq_one_of_mem_unique _ _ (nodup_finRange n) v (mem_finRange v)
    · simp
    · intro b _ hb
      simp only [Bool.true_and, decide_eq_true_eq] at hb
      exact hb
  rw [hv1] at htot
  rw [countP_split _ (fun w => G.adj v w)] at htot
  have hdeg : (List.finRange n).countP (fun w => (true && !decide (w = v)) && G.adj v w) = deg G v := by
    rw [deg]
    apply countP_congr
    intro w _
    cases hvw : G.adj v w
    · simp
    · have hwv : w ≠ v := (adj_ne G hvw).symm
      simp [hwv]
  have hw : (List.finRange n).countP (fun w => (true && !decide (w = v)) && !G.adj v w) =
      (List.finRange n).countP (inW G v) := by
    apply countP_congr
    intro w _
    simp only [inW]
    cases hvw : G.adj v w <;> cases dec : decide (w = v) <;> simp_all
  rw [hdeg, hw] at htot
  omega

/-- Double-counting bound on W: ∑_{u ∈ N(v)} |N(u) ∩ W| ≤ |W| in any C₄-free graph. -/
theorem sum_blockSize_le_card_W {n : Nat} (G : SimpleGraphFin n) (hc4 : C4Free G) (v : Fin n) :
    listSum (((List.finRange n).filter (fun u => G.adj v u)).map (blockSize G v)) ≤
      (List.finRange n).countP (inW G v) := by
  have hcn := (c4Free_iff_commonNeighbors_le_one G).mp hc4
  have hlhs : listSum (((List.finRange n).filter (fun u => G.adj v u)).map (blockSize G v)) =
      listSum ((List.finRange n).map (fun w =>
        listSum (((List.finRange n).filter (fun u => G.adj v u)).map
          (fun u => if inW G v w && G.adj u w then 1 else 0)))) := by
    rw [← listSum_swap]
    apply listSum_map_congr
    intro u _
    exact countP_eq_listSum (fun w => inW G v w && G.adj u w) (List.finRange n)
  rw [hlhs, countP_eq_listSum]
  apply listSum_map_le
  intro w _
  cases hwin : inW G v w
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, listSum_map_const, Nat.mul_zero]
    exact Nat.le_refl 0
  · simp only [Bool.true_and, ↓reduceIte]
    have hcnt : listSum (((List.finRange n).filter (fun u => G.adj v u)).map
        (fun u => if G.adj u w then 1 else 0)) = commonNeighbors G v w := by
      rw [← countP_eq_listSum, countP_filter_eq, commonNeighbors]
      apply countP_congr
      intro u _
      rw [G.symm u w]
    rw [hcnt]
    simp only [inW, Bool.and_eq_true, decide_eq_true_eq] at hwin
    exact hcn v w hwin.1.symm

/-- Lower bound on blockSize G v u for u ∈ N(v): k - 2 ≤ blockSize G v u. -/
theorem blockSize_ge {n k : Nat} (G : SimpleGraphFin n) (hc4 : C4Free G)
    (hmin : ∀ x : Fin n, k ≤ deg G x) (v u : Fin n) (hvu : G.adj v u = true) :
    k - 2 ≤ blockSize G v u := by
  have hde := deg_neighbor_decomp G v u hvu
  have hcn : commonNeighbors G v u ≤ 1 := (c4Free_iff_commonNeighbors_le_one G).mp hc4 v u (adj_ne G hvu)
  have hdu : k ≤ deg G u := hmin u
  omega

/-- Moore-type inequality: 1 + deg(v) + deg(v) * (k - 2) ≤ n in any C₄-free graph with δ(G) ≥ k. -/
theorem moore_c4_free_bound {n k : Nat} (G : SimpleGraphFin n) (hc4 : C4Free G)
    (hmin : ∀ x : Fin n, k ≤ deg G x) (v : Fin n) :
    1 + deg G v + deg G v * (k - 2) ≤ n := by
  have h1 : deg G v * (k - 2) ≤
      listSum (((List.finRange n).filter (fun u => G.adj v u)).map (blockSize G v)) := by
    have hlen : ((List.finRange n).filter (fun u => G.adj v u)).length = deg G v :=
      length_filter_eq_countP (fun u => G.adj v u) (List.finRange n)
    rw [← hlen, ← listSum_map_const (k - 2)]
    apply listSum_map_le
    intro u hu
    have hvu : G.adj v u = true := (List.mem_filter.mp hu).2
    exact blockSize_ge G hc4 hmin v u hvu
  have h2 := sum_blockSize_le_card_W G hc4 v
  have h3 := card_W G v
  omega

/-- Theorem 2 (Exact Degree Dichotomy): On k² vertices (k ≥ 2), every vertex has degree ≤ k + 1. -/
theorem deg_le_succ {k : Nat} (hk : 2 ≤ k) (G : SimpleGraphFin (k * k)) (hc4 : C4Free G)
    (hmin : ∀ x : Fin (k * k), k ≤ deg G x) (v : Fin (k * k)) :
    deg G v ≤ k + 1 := by
  have hmoore := moore_c4_free_bound G hc4 hmin v
  apply Classical.byContradiction
  intro hgt
  have hd : k + 2 ≤ deg G v := by omega
  have hmul : (k + 2) * (k - 2) ≤ deg G v * (k - 2) := Nat.mul_le_mul_right (k - 2) hd
  have halg : 1 + (k + 2) + (k + 2) * (k - 2) = k * k + k - 1 := by
    have h1 : (k + 2) * (k - 2) + (k + 2) * 2 = (k + 2) * k := by
      rw [← Nat.mul_add]
      have : k - 2 + 2 = k := by omega
      rw [this]
    have h2 : (k + 2) * k = k * k + 2 * k := by
      rw [Nat.add_mul]
    omega
  omega

/-- Theorem 3 & 5 & 6a (Equality Rigidity at v ∈ H):
    For deg(v) = k + 1 on k² vertices (k ≥ 2), every u ∈ N(v) satisfies:
    (a) blockSize G v u = k - 2,
    (b) commonNeighbors G v u = 1 (N(v) induces a perfect matching),
    (c) deg G u = k (so H is an independent set). -/
theorem rigidity_at_high_deg {k : Nat} (hk : 2 ≤ k) (G : SimpleGraphFin (k * k)) (hc4 : C4Free G)
    (hmin : ∀ x : Fin (k * k), k ≤ deg G x) (v : Fin (k * k)) (hv : deg G v = k + 1) :
    ∀ u : Fin (k * k), G.adj v u = true →
      blockSize G v u = k - 2 ∧ commonNeighbors G v u = 1 ∧ deg G u = k := by
  have hlen : ((List.finRange (k * k)).filter (fun u => G.adj v u)).length = k + 1 := by
    rw [length_filter_eq_countP]
    exact hv
  have hcardW : (List.finRange (k * k)).countP (inW G v) = (k + 1) * (k - 2) := by
    have hW := card_W G v
    have halg : (k + 1) * (k - 2) + 1 + (k + 1) = k * k := by
      have h1 : (k + 1) * (k - 2) + (k + 1) * 2 = (k + 1) * k := by
        rw [← Nat.mul_add]
        have : k - 2 + 2 = k := by omega
        rw [this]
      have h2 : (k + 1) * k = k * k + k := by rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  have hsum_ge : (k + 1) * (k - 2) ≤
      listSum (((List.finRange (k * k)).filter (fun u => G.adj v u)).map (blockSize G v)) := by
    rw [← hlen, ← listSum_map_const (k - 2)]
    apply listSum_map_le
    intro u hu
    exact blockSize_ge G hc4 hmin v u (List.mem_filter.mp hu).2
  have hsum_le : listSum (((List.finRange (k * k)).filter (fun u => G.adj v u)).map (blockSize G v)) ≤
      (k + 1) * (k - 2) := by
    rw [← hcardW]
    exact sum_blockSize_le_card_W G hc4 v
  have hsum_eq : listSum (((List.finRange (k * k)).filter (fun u => G.adj v u)).map (fun _ => k - 2)) =
      listSum (((List.finRange (k * k)).filter (fun u => G.adj v u)).map (blockSize G v)) := by
    rw [listSum_map_const, hlen]
    omega
  intro u hvu
  have hu_mem : u ∈ (List.finRange (k * k)).filter (fun x => G.adj v x) :=
    List.mem_filter.mpr ⟨mem_finRange u, hvu⟩
  have hbs : k - 2 = blockSize G v u :=
    listSum_map_eq_of_le (fun _ => k - 2) (blockSize G v) _
      (fun x hx => blockSize_ge G hc4 hmin v x (List.mem_filter.mp hx).2) hsum_eq u hu_mem
  have hde := deg_neighbor_decomp G v u hvu
  have hcn : commonNeighbors G v u ≤ 1 := (c4Free_iff_commonNeighbors_le_one G).mp hc4 v u (adj_ne G hvu)
  have hdu_ge : k ≤ deg G u := hmin u
  exact ⟨hbs.symm, by omega, by omega⟩

/-- Corollary (Theorem 3): H = {v | deg G v = k + 1} is an independent set. -/
theorem high_deg_independent {k : Nat} (hk : 2 ≤ k) (G : SimpleGraphFin (k * k)) (hc4 : C4Free G)
    (hmin : ∀ x : Fin (k * k), k ≤ deg G x) {v u : Fin (k * k)}
    (hv : deg G v = k + 1) (hu : deg G u = k + 1) : G.adj v u = false := by
  cases hvu : G.adj v u
  · rfl
  · have hdeg := (rigidity_at_high_deg hk G hc4 hmin v hv u hvu).2.2
    omega

/-- Theorem 4 (High-Degree Cardinality Parity): |H| is odd for every odd k ≥ 3. -/
theorem high_deg_card_odd {k : Nat} (hk_odd : k % 2 = 1) (hk : 3 ≤ k)
    (G : SimpleGraphFin (k * k)) (hc4 : C4Free G)
    (hmin : ∀ x : Fin (k * k), k ≤ deg G x) :
    highDegCount G k % 2 = 1 := by
  have hsum : sumDeg G = k * k * k + highDegCount G k := by
    rw [sumDeg, highDegCount, countP_eq_listSum]
    have hcongr : listSum ((List.finRange (k * k)).map (deg G)) =
        listSum ((List.finRange (k * k)).map (fun v => k + (if decide (deg G v = k + 1) then 1 else 0))) := by
      apply listSum_map_congr
      intro v _
      have hge := hmin v
      have hle := deg_le_succ (by omega : 2 ≤ k) G hc4 hmin v
      by_cases h : deg G v = k + 1
      · simp [h]
      · simp [h]; omega
    rw [hcongr, listSum_map_add, listSum_map_const, List.length_finRange]
  have heven := sumDeg_even G
  rw [hsum] at heven
  have hodd : (k * k * k) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod k k, hk_odd]
  omega

/-- Theorem 6b (Exact Partition of W): Every w ∈ W has a unique neighbor in N(v). -/
theorem w_unique_neighbor_in_nv {k : Nat} (hk : 2 ≤ k) (G : SimpleGraphFin (k * k)) (hc4 : C4Free G)
    (hmin : ∀ x : Fin (k * k), k ≤ deg G x) (v : Fin (k * k)) (hv : deg G v = k + 1)
    (w : Fin (k * k)) (hw : inW G v w = true) :
    commonNeighbors G v w = 1 := by
  have hcn := (c4Free_iff_commonNeighbors_le_one G).mp hc4
  have hlen : ((List.finRange (k * k)).filter (fun u => G.adj v u)).length = k + 1 := by
    rw [length_filter_eq_countP]; exact hv
  have hcardW : (List.finRange (k * k)).countP (inW G v) = (k + 1) * (k - 2) := by
    have hW := card_W G v
    have halg : (k + 1) * (k - 2) + 1 + (k + 1) = k * k := by
      have h1 : (k + 1) * (k - 2) + (k + 1) * 2 = (k + 1) * k := by
        rw [← Nat.mul_add]
        have : k - 2 + 2 = k := by omega
        rw [this]
      have h2 : (k + 1) * k = k * k + k := by rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  have hlhs_eq : listSum ((List.finRange (k * k)).map (fun x =>
      if inW G v x then commonNeighbors G v x else 0)) =
      listSum ((List.finRange (k * k)).map (fun x => if inW G v x then 1 else 0)) := by
    have h1 : listSum ((List.finRange (k * k)).map (fun x => if inW G v x then commonNeighbors G v x else 0)) =
        listSum (((List.finRange (k * k)).filter (fun u => G.adj v u)).map (blockSize G v)) := by
      have hswap : listSum (((List.finRange (k * k)).filter (fun u => G.adj v u)).map (blockSize G v)) =
          listSum ((List.finRange (k * k)).map (fun x =>
            listSum (((List.finRange (k * k)).filter (fun u => G.adj v u)).map
              (fun u => if inW G v x && G.adj u x then 1 else 0)))) := by
        rw [← listSum_swap]
        apply listSum_map_congr
        intro u _
        exact countP_eq_listSum _ _
      rw [hswap]
      apply listSum_map_congr
      intro x _
      cases hxin : inW G v x
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, listSum_map_const, Nat.mul_zero]
      · simp only [Bool.true_and, ↓reduceIte]
        rw [← countP_eq_listSum, countP_filter_eq, commonNeighbors]
        apply countP_congr
        intro u _
        rw [G.symm u x]
    rw [h1]
    have h2 : listSum (((List.finRange (k * k)).filter (fun u => G.adj v u)).map (blockSize G v)) =
        (k + 1) * (k - 2) := by
      rw [listSum_map_congr (blockSize G v) (fun _ => k - 2) _ (fun u hu =>
        (rigidity_at_high_deg hk G hc4 hmin v hv u (List.mem_filter.mp hu).2).1)]
      rw [listSum_map_const, hlen]
    rw [h2, ← countP_eq_listSum, hcardW]
  have hpt : (if inW G v w then commonNeighbors G v w else 0) = (if inW G v w then 1 else 0) :=
    listSum_map_eq_of_le
      (fun x => if inW G v x then commonNeighbors G v x else 0)
      (fun x => if inW G v x then 1 else 0)
      (List.finRange (k * k))
      (fun x _ => by
        cases hxin : inW G v x
        · simp [hxin]
        · simp only [hxin, ↓reduceIte]
          simp only [inW, Bool.and_eq_true, decide_eq_true_eq] at hxin
          exact hcn v x hxin.1.symm)
      hlhs_eq w (mem_finRange w)
  simpa [hw] using hpt

/-- Theorem 6c (Matched-Block Anti-Adjacency): If a, b ∈ N(v) are adjacent, no edge connects B(a) and B(b). -/
theorem no_edge_between_matched_blocks {n : Nat} (G : SimpleGraphFin n) (hc4 : C4Free G)
    {v a b w1 w2 : Fin n}
    (hva : G.adj v a = true) (hvb : G.adj v b = true) (hab : G.adj a b = true)
    (hw1 : inW G v w1 = true) (haw1 : G.adj a w1 = true)
    (hw2 : inW G v w2 = true) (hbw2 : G.adj b w2 = true) :
    G.adj w1 w2 = false := by
  have hne_ab : a ≠ b := adj_ne G hab
  have hne_aw1 : a ≠ w1 := adj_ne G haw1
  have hne_bw2 : b ≠ w2 := adj_ne G hbw2
  have hne_bw1 : b ≠ w1 := by
    intro heq; subst heq
    simp only [inW, Bool.and_eq_true, Bool.not_eq_true'] at hw1
    rw [hvb] at hw1; exact Bool.noConfusion hw1.2
  have hne_aw2 : a ≠ w2 := by
    intro heq; subst heq
    simp only [inW, Bool.and_eq_true, Bool.not_eq_true'] at hw2
    rw [hva] at hw2; exact Bool.noConfusion hw2.2
  have hne_w1w2 : w1 ≠ w2 := by
    intro heq; subst heq
    have hva_ne : v ≠ a := adj_ne G hva
    have hvb_ne : v ≠ b := adj_ne G hvb
    simp only [inW, Bool.and_eq_true, decide_eq_true_eq] at hw1
    have hcontra := hc4 v a w1 b hva_ne hw1.1.symm hvb_ne hne_aw1 hne_ab hne_bw1.symm
      hva haw1 (G.symm b w1 ▸ hbw2)
    rw [G.symm b v, hvb] at hcontra
    exact Bool.noConfusion hcontra
  have h4 := hc4 a b w2 w1 hne_ab hne_aw2 hne_aw1 hne_bw2 hne_bw1 hne_w1w2.symm
    hab hbw2
  cases h12 : G.adj w1 w2
  · rfl
  · have h21 : G.adj w2 w1 = true := G.symm w1 w2 ▸ h12
    have hfalse := h4 h21
    rw [G.symm w1 a, haw1] at hfalse
    exact Bool.noConfusion hfalse

/-! ### Section 4: Block Internal Degree, Isolated-Vertex Forcing, and Sharp |H| Bound -/

def inBlock {n : Nat} (G : SimpleGraphFin n) (v u w : Fin n) : Bool :=
  inW G v w && G.adj u w

/-- Theorem 7a: Inside each block B(u), every vertex w ∈ B(u) has at most 1 neighbor in B(u). -/
theorem block_max_deg_le_one {n : Nat} (G : SimpleGraphFin n) (hc4 : C4Free G)
    (v u w : Fin n) (huw : G.adj u w = true) :
    (List.finRange n).countP (fun x => inBlock G v u x && G.adj w x) ≤ 1 := by
  have hle : (List.finRange n).countP (fun x => inBlock G v u x && G.adj w x) ≤ commonNeighbors G u w := by
    rw [commonNeighbors]
    apply countP_mono
    intro x _ hx
    simp only [inBlock, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1.2, hx.2⟩
  have hcn := (c4Free_iff_commonNeighbors_le_one G).mp hc4 u w (adj_ne G huw)
  omega

/-- Theorem 7b (Odd Block Isolated-Vertex Forcing): For odd k ≥ 3, every block B(u) has a vertex
    with 0 neighbors inside B(u). -/
theorem exists_block_isolated_vertex {k : Nat} (hk_odd : k % 2 = 1) (hk : 3 ≤ k)
    (G : SimpleGraphFin (k * k)) (hc4 : C4Free G)
    (hmin : ∀ x : Fin (k * k), k ≤ deg G x)
    (v u : Fin (k * k)) (hv : deg G v = k + 1) (hvu : G.adj v u = true) :
    ∃ w0 : Fin (k * k), inBlock G v u w0 = true ∧
      (List.finRange (k * k)).countP (fun x => inBlock G v u x && G.adj w0 x) = 0 := by
  let B := (List.finRange (k * k)).filter (fun w => inBlock G v u w)
  have hBlen : B.length = k - 2 := by
    dsimp [B]
    rw [length_filter_eq_countP]
    exact (rigidity_at_high_deg (by omega : 2 ≤ k) G hc4 hmin v hv u hvu).1
  apply Classical.byContradiction
  intro hno
  have hall : ∀ w ∈ B, B.countP (fun x => G.adj w x) = 1 := by
    intro w hw
    have hwb : inBlock G v u w = true := (List.mem_filter.mp hw).2
    have hcnt_eq : B.countP (fun x => G.adj w x) =
        (List.finRange (k * k)).countP (fun x => inBlock G v u x && G.adj w x) :=
      countP_filter_eq (fun x => G.adj w x) (fun x => inBlock G v u x) (List.finRange (k * k))
    rw [hcnt_eq]
    have hle : (List.finRange (k * k)).countP (fun x => inBlock G v u x && G.adj w x) ≤ 1 := by
      simp only [inBlock, Bool.and_eq_true] at hwb
      exact block_max_deg_le_one G hc4 v u w hwb.2
    have hne0 : (List.finRange (k * k)).countP (fun x => inBlock G v u x && G.adj w x) ≠ 0 :=
      fun h0 => hno ⟨w, hwb, h0⟩
    omega
  have hsum : listSum (B.map (fun w => B.countP (fun x => G.adj w x))) = k - 2 := by
    rw [listSum_map_congr _ (fun _ => 1) B hall, listSum_map_const, hBlen]
    omega
  have heven : listSum (B.map (fun w => B.countP (fun x => G.adj w x))) % 2 = 0 :=
    listSum_symm_irrefl_even G.adj G.symm G.loopless B
  rw [hsum] at heven
  omega

/-- Degree decomposition of any vertex w ∈ B(u) across N(v) and all blocks B(u'). -/
theorem deg_w_block_decomp {k : Nat} (hk : 2 ≤ k) (G : SimpleGraphFin (k * k)) (hc4 : C4Free G)
    (hmin : ∀ x : Fin (k * k), k ≤ deg G x)
    (v : Fin (k * k)) (hv : deg G v = k + 1)
    (w : Fin (k * k)) (hw : inW G v w = true) :
    deg G w = 1 + listSum (((List.finRange (k * k)).filter (fun u' => G.adj v u')).map
      (fun u' => (List.finRange (k * k)).countP (fun x => inBlock G v u' x && G.adj w x))) := by
  have hsplit : deg G w = commonNeighbors G v w +
      (List.finRange (k * k)).countP (fun x => inW G v x && G.adj w x) := by
    rw [deg, countP_split _ (fun x => G.adj v x)]
    have h1 : (List.finRange (k * k)).countP (fun x => G.adj w x && G.adj v x) = commonNeighbors G v w := by
      rw [commonNeighbors]; apply countP_congr; intro x _; simp [Bool.and_comm]
    have h2 : (List.finRange (k * k)).countP (fun x => G.adj w x && !G.adj v x) =
        (List.finRange (k * k)).countP (fun x => inW G v x && G.adj w x) := by
      apply countP_congr; intro x _
      simp only [inW]
      cases hwx : G.adj w x
      · simp
      · have hxv : x ≠ v := by
          intro heq
          rw [heq] at hwx
          simp only [inW, Bool.and_eq_true, Bool.not_eq_true'] at hw
          rw [G.symm w v, hw.2] at hwx; exact Bool.noConfusion hwx
        cases G.adj v x <;> simp [hxv]
    rw [h1, h2]
  rw [hsplit, w_unique_neighbor_in_nv hk G hc4 hmin v hv w hw]
  have hdouble :
      listSum (((List.finRange (k * k)).filter (fun u' => G.adj v u')).map
        (fun u' => (List.finRange (k * k)).countP (fun x => inBlock G v u' x && G.adj w x))) =
      (List.finRange (k * k)).countP (fun x => inW G v x && G.adj w x) := by
    have hsw : listSum (((List.finRange (k * k)).filter (fun u' => G.adj v u')).map
        (fun u' => (List.finRange (k * k)).countP (fun x => inBlock G v u' x && G.adj w x))) =
        listSum ((List.finRange (k * k)).map (fun x =>
          listSum (((List.finRange (k * k)).filter (fun u' => G.adj v u')).map
            (fun u' => if inBlock G v u' x && G.adj w x then 1 else 0)))) := by
      rw [← listSum_swap]
      apply listSum_map_congr; intro u' _
      exact countP_eq_listSum _ _
    rw [hsw, countP_eq_listSum]
    apply listSum_map_congr
    intro x _
    cases hxin : inW G v x
    · simp only [inBlock, hxin, Bool.false_and, Bool.false_eq_true, ↓reduceIte, listSum_map_const, Nat.mul_zero]
    · cases hwx : G.adj w x
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, listSum_map_const, Nat.mul_zero]
      · simp only [inBlock, hxin, hwx, Bool.true_and, Bool.and_true, ↓reduceIte]
        rw [← countP_eq_listSum, countP_filter_eq]
        have hcn : (List.finRange (k * k)).countP (fun u' => G.adj v u' && G.adj u' x) =
            commonNeighbors G v x := by
          rw [commonNeighbors]; apply countP_congr; intro u' _; rw [G.symm u' x]
        rw [hcn]
        exact w_unique_neighbor_in_nv hk G hc4 hmin v hv x hxin
  rw [hdouble]

/-- Upper bound on neighbors of w ∈ B(u) inside any other block B(u'): always ≤ 1. -/
theorem block_cross_le_one {n : Nat} (G : SimpleGraphFin n) (hc4 : C4Free G)
    (v u' w : Fin n) (hw : inW G v w = true) (hu' : G.adj v u' = true) :
    (List.finRange n).countP (fun x => inBlock G v u' x && G.adj w x) ≤ 1 := by
  have hne : u' ≠ w := by
    intro heq; subst heq
    simp only [inW, Bool.and_eq_true, Bool.not_eq_true'] at hw
    rw [hu'] at hw; exact Bool.noConfusion hw.2
  have hle : (List.finRange n).countP (fun x => inBlock G v u' x && G.adj w x) ≤ commonNeighbors G u' w := by
    rw [commonNeighbors]; apply countP_mono
    intro x _ hx
    simp only [inBlock, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1.2, hx.2⟩
  have hcn := (c4Free_iff_commonNeighbors_le_one G).mp hc4 u' w hne
  omega

/-- Theorem 7c (Block Isolated Vertex Rigidity): Any w ∈ B(u) with 0 internal neighbors in B(u)
    has deg G w = k and has uniquely 1 neighbor in every non-matched block B(u'). -/
theorem block_isolated_rigidity {k : Nat} (hk : 2 ≤ k) (G : SimpleGraphFin (k * k)) (hc4 : C4Free G)
    (hmin : ∀ x : Fin (k * k), k ≤ deg G x)
    (v u w : Fin (k * k)) (hv : deg G v = k + 1) (hvu : G.adj v u = true)
    (hwb : inBlock G v u w = true)
    (hiso : (List.finRange (k * k)).countP (fun x => inBlock G v u x && G.adj w x) = 0) :
    deg G w = k ∧
    ∀ u' : Fin (k * k), G.adj v u' = true → u' ≠ u → G.adj u u' = false →
      (List.finRange (k * k)).countP (fun x => inBlock G v u' x && G.adj w x) = 1 := by
  have hwin : inW G v w = true := (Bool.and_eq_true _ _ ▸ hwb).1
  have huw : G.adj u w = true := (Bool.and_eq_true _ _ ▸ hwb).2
  have hcn_vu : commonNeighbors G v u = 1 := (rigidity_at_high_deg hk G hc4 hmin v hv u hvu).2.1
  have hcn_vu_pos : 0 < (List.finRange (k * k)).countP (fun z => G.adj v z && G.adj u z) := by
    unfold commonNeighbors at hcn_vu; omega
  obtain ⟨b, _, hbp⟩ := (countP_pos_iff _ _).mp hcn_vu_pos
  simp only [Bool.and_eq_true] at hbp
  have hvb : G.adj v b = true := hbp.1
  have hub : G.adj u b = true := hbp.2
  have hne_ub : u ≠ b := adj_ne G hub
  let NV := (List.finRange (k * k)).filter (fun u' => G.adj v u')
  let f : Fin (k * k) → Nat := fun u' => (List.finRange (k * k)).countP (fun x => inBlock G v u' x && G.adj w x)
  let g : Fin (k * k) → Nat := fun u' => if u' = u || u' = b then 0 else 1
  have hfle : ∀ u' ∈ NV, f u' ≤ g u' := by
    intro u' hu'
    have hvu' : G.adj v u' = true := (List.mem_filter.mp hu').2
    by_cases h1 : u' = u
    · rw [h1]; simp [f, g, hiso]
    · by_cases h2 : u' = b
      · rw [h2]
        have h0 : f b = 0 := by
          dsimp [f]
          rw [countP_eq_zero_iff]
          intro x _
          cases hxb : inBlock G v b x
          · simp
          · simp only [Bool.true_and]
            simp only [inBlock, Bool.and_eq_true] at hxb
            exact no_edge_between_matched_blocks G hc4 hvu hvb hub hwin huw hxb.1 hxb.2
        simp [g, h0]
      · simp only [g, h1, h2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        exact block_cross_le_one G hc4 v u' w hwin hvu'
  have hsumg : listSum (NV.map g) = k - 1 := by
    have hNVlen : NV.length = k + 1 := by dsimp [NV]; rw [length_filter_eq_countP]; exact hv
    have hNVnd : NV.Nodup := nodup_filter _ (nodup_finRange (k * k))
    have hu_in : u ∈ NV := List.mem_filter.mpr ⟨mem_finRange u, hvu⟩
    have hb_in : b ∈ NV := List.mem_filter.mpr ⟨mem_finRange b, hvb⟩
    have hcnt0 : NV.countP (fun u' => decide (u' = u) || decide (u' = b)) = 2 := by
      rw [countP_split _ (fun u' => decide (u' = u))]
      have hcu : NV.countP (fun u' => (decide (u' = u) || decide (u' = b)) && decide (u' = u)) = 1 := by
        apply countP_eq_one_of_mem_unique _ _ hNVnd u hu_in (by simp)
        intro x _ hx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.2
      have hcb : NV.countP (fun u' => (decide (u' = u) || decide (u' = b)) && !decide (u' = u)) = 1 := by
        apply countP_eq_one_of_mem_unique _ _ hNVnd b hb_in (by simp [hne_ub.symm])
        intro x _ hx
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not] at hx
        cases hx.1 with
        | inl hxu => exact False.elim (hx.2 hxu)
        | inr hxb => exact hxb
      omega
    have htot := countP_split (fun _ => true) (fun u' => decide (u' = u) || decide (u' = b)) NV
    rw [countP_true_eq_length, hNVlen] at htot
    have h1 : NV.countP (fun x => true && (decide (x = u) || decide (x = b))) = 2 := by
      rw [countP_congr _ (fun u' => decide (u' = u) || decide (u' = b)) NV (fun _ _ => by simp)]
      exact hcnt0
    have h2 : NV.countP (fun x => true && !(decide (x = u) || decide (x = b))) = listSum (NV.map g) := by
      rw [countP_eq_listSum]
      apply listSum_map_congr; intro x _
      dsimp [g]
      by_cases h1x : x = u <;> by_cases h2x : x = b <;> simp [h1x, h2x]
    rw [h1, h2] at htot
    omega
  have hde : deg G w = 1 + listSum (NV.map f) := deg_w_block_decomp hk G hc4 hmin v hv w hwin
  have hsum_le : listSum (NV.map f) ≤ k - 1 := by
    rw [← hsumg]
    exact listSum_map_le f g NV hfle
  have hdw_ge : k ≤ deg G w := hmin w
  have hdw_eq : deg G w = k := by omega
  have hsum_eq : listSum (NV.map f) = listSum (NV.map g) := by omega
  refine ⟨hdw_eq, ?_⟩
  intro u' hvu' hne_u hnotadj
  have hu'_in : u' ∈ NV := List.mem_filter.mpr ⟨mem_finRange u', hvu'⟩
  have hne_b : u' ≠ b := by
    intro heq; rw [heq] at hnotadj; rw [hub] at hnotadj; exact Bool.noConfusion hnotadj
  have hfg := listSum_map_eq_of_le f g NV hfle hsum_eq u' hu'_in
  simpa [g, hne_u, hne_b] using hfg

/-- Theorem 7d (Universal High-Degree Bound): For all odd k ≥ 3, 2 * |H| ≤ k² - 2k - 1. -/
theorem high_deg_card_le {k : Nat} (hk_odd : k % 2 = 1) (hk : 3 ≤ k)
    (G : SimpleGraphFin (k * k)) (hc4 : C4Free G)
    (hmin : ∀ x : Fin (k * k), k ≤ deg G x) :
    2 * highDegCount G k ≤ k * k - 2 * k - 1 := by
  obtain ⟨v, hv_ge⟩ := exists_deg_ge_succ hk_odd G hmin
  have hv_le := deg_le_succ (by omega : 2 ≤ k) G hc4 hmin v
  have hv : deg G v = k + 1 := by omega
  let isH : Fin (k * k) → Bool := fun x => decide (deg G x = k + 1)
  have hblock_H : ∀ u : Fin (k * k), G.adj v u = true →
      2 * (List.finRange (k * k)).countP (fun w => inBlock G v u w && isH w) + 1 ≤ k - 2 := by
    intro u hvu
    let B := (List.finRange (k * k)).filter (fun w => inBlock G v u w)
    let BH := B.filter isH
    let BnotH := B.filter (fun w => !isH w)
    have hBlen : B.length = k - 2 := by
      dsimp [B]; rw [length_filter_eq_countP]
      exact (rigidity_at_high_deg (by omega : 2 ≤ k) G hc4 hmin v hv u hvu).1
    have hBH_eq : BH.length = (List.finRange (k * k)).countP (fun w => inBlock G v u w && isH w) := by
      dsimp [BH, B]; rw [length_filter_eq_countP, countP_filter_eq]
    have hBsplit : BH.length + BnotH.length = B.length := by
      dsimp [BH, BnotH]
      rw [length_filter_eq_countP, length_filter_eq_countP]
      have h := countP_split (fun _ => true) isH B
      rw [countP_true_eq_length] at h
      have h1 : B.countP (fun x => true && isH x) = B.countP isH :=
        countP_congr _ _ B (fun _ _ => by simp)
      have h2 : B.countP (fun x => true && !isH x) = B.countP (fun x => !isH x) :=
        countP_congr _ _ B (fun _ _ => by simp)
      omega
    have hdeg_BH : ∀ w ∈ BH, BnotH.countP (fun y => G.adj w y) = 1 := by
      intro w hw
      have hwB : w ∈ B := (List.mem_filter.mp hw).1
      have hwb : inBlock G v u w = true := (List.mem_filter.mp hwB).2
      have hwH : deg G w = k + 1 := of_decide_eq_true (List.mem_filter.mp hw).2
      have huw : G.adj u w = true := (Bool.and_eq_true _ _ ▸ hwb).2
      have hle1 : (List.finRange (k * k)).countP (fun x => inBlock G v u x && G.adj w x) ≤ 1 :=
        block_max_deg_le_one G hc4 v u w huw
      have hne0 : (List.finRange (k * k)).countP (fun x => inBlock G v u x && G.adj w x) ≠ 0 := by
        intro h0
        have hdw := (block_isolated_rigidity (by omega : 2 ≤ k) G hc4 hmin v u w hv hvu hwb h0).1
        omega
      have hcntB : B.countP (fun y => G.adj w y) = 1 := by
        dsimp [B]; rw [countP_filter_eq]; omega
      have hcnt_eq : BnotH.countP (fun y => G.adj w y) = B.countP (fun y => G.adj w y) := by
        dsimp [BnotH]; rw [countP_filter_eq]
        apply countP_congr; intro y _
        cases hwy : G.adj w y
        · simp
        · have hyNotH : isH y = false := by
            dsimp [isH]
            cases hdec : decide (deg G y = k + 1)
            · rfl
            · have hyH : deg G y = k + 1 := of_decide_eq_true hdec
              have hno := high_deg_independent (by omega : 2 ≤ k) G hc4 hmin hwH hyH
              rw [hno] at hwy; exact Bool.noConfusion hwy
          simp [hyNotH]
      rw [hcnt_eq, hcntB]
    obtain ⟨w0, hw0b, hw0iso⟩ := exists_block_isolated_vertex hk_odd hk G hc4 hmin v u hv hvu
    have hw0_deg : deg G w0 = k :=
      (block_isolated_rigidity (by omega : 2 ≤ k) G hc4 hmin v u w0 hv hvu hw0b hw0iso).1
    have hw0_in : w0 ∈ BnotH := by
      dsimp [BnotH, B]
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_finRange w0, hw0b⟩, ?_⟩
      simp [isH, hw0_deg]
    have hlhs : listSum (BH.map (fun w => BnotH.countP (fun y => G.adj w y))) = BH.length := by
      rw [listSum_map_congr _ (fun _ => 1) BH hdeg_BH, listSum_map_const]; omega
    have hrhs_swap : listSum (BH.map (fun w => BnotH.countP (fun y => G.adj w y))) =
        listSum (BnotH.map (fun y => BH.countP (fun w => G.adj y w))) := by
      have h1 : listSum (BH.map (fun w => BnotH.countP (fun y => G.adj w y))) =
          listSum (BH.map (fun w => listSum (BnotH.map (fun y => if G.adj w y then 1 else 0)))) :=
        listSum_map_congr _ _ BH (fun w _ => countP_eq_listSum _ _)
      have h2 : listSum (BnotH.map (fun y => BH.countP (fun w => G.adj y w))) =
          listSum (BnotH.map (fun y => listSum (BH.map (fun w => if G.adj w y then 1 else 0)))) :=
        listSum_map_congr _ _ BnotH (fun y _ => by
          rw [countP_eq_listSum]
          apply listSum_map_congr; intro w _; rw [G.symm y w])
      rw [h1, h2, listSum_swap]
    have hupper : listSum (BnotH.map (fun y => BH.countP (fun w => G.adj y w))) ≤
        listSum (BnotH.map (fun y => if y = w0 then 0 else 1)) := by
      apply listSum_map_le
      intro y hy
      by_cases hy0 : y = w0
      · rw [hy0]
        simp only [↓reduceIte]
        have h0 : BH.countP (fun w => G.adj w0 w) = 0 := by
          dsimp [BH, B]
          rw [countP_filter_eq, countP_filter_eq]
          have hle0 : (List.finRange (k * k)).countP (fun w => inBlock G v u w && (isH w && G.adj w0 w)) ≤
              (List.finRange (k * k)).countP (fun w => inBlock G v u w && G.adj w0 w) := by
            apply countP_mono; intro w _ hw
            simp only [Bool.and_eq_true] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
          omega
        omega
      · simp only [hy0, ↓reduceIte]
        have hyB : y ∈ B := (List.mem_filter.mp hy).1
        have hyb : inBlock G v u y = true := (List.mem_filter.mp hyB).2
        have huy : G.adj u y = true := (Bool.and_eq_true _ _ ▸ hyb).2
        have hle1 := block_max_deg_le_one G hc4 v u y huy
        have hleB : BH.countP (fun w => G.adj y w) ≤
            (List.finRange (k * k)).countP (fun w => inBlock G v u w && G.adj y w) := by
          dsimp [BH, B]; rw [countP_filter_eq, countP_filter_eq]
          apply countP_mono; intro w _ hw
          simp only [Bool.and_eq_true] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
        omega
    have hsum_not0 : listSum (BnotH.map (fun y => if y = w0 then 0 else 1)) + 1 = BnotH.length := by
      have hnd : BnotH.Nodup := nodup_filter _ (nodup_filter _ (nodup_finRange (k * k)))
      have hsp := countP_split (fun _ => true) (fun y => decide (y = w0)) BnotH
      rw [countP_true_eq_length] at hsp
      have h1 : BnotH.countP (fun y => true && decide (y = w0)) = 1 := by
        apply countP_eq_one_of_mem_unique _ _ hnd w0 hw0_in (by simp)
        intro x _ hx; simp only [Bool.true_and, decide_eq_true_eq] at hx; exact hx
      have h2 : BnotH.countP (fun y => true && !decide (y = w0)) =
          listSum (BnotH.map (fun y => if y = w0 then 0 else 1)) := by
        rw [countP_eq_listSum]
        apply listSum_map_congr; intro y _
        by_cases hy0 : y = w0 <;> simp [hy0]
      omega
    omega
  let NV := (List.finRange (k * k)).filter (fun u => G.adj v u)
  have hH_decomp : highDegCount G k =
      1 + listSum (NV.map
        (fun u => (List.finRange (k * k)).countP (fun w => inBlock G v u w && isH w))) := by
    rw [highDegCount]
    rw [countP_split _ (fun x => decide (x = v))]
    have hv1 : (List.finRange (k * k)).countP (fun x => isH x && decide (x = v)) = 1 := by
      apply countP_eq_one_of_mem_unique _ _ (nodup_finRange (k * k)) v (mem_finRange v)
      · simp [isH, hv]
      · intro b _ hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb.2
    have hv1' : (List.finRange (k * k)).countP (fun x => decide (deg G x = k + 1) && decide (x = v)) = 1 := hv1
    rw [hv1']
    have hrest : (List.finRange (k * k)).countP (fun x => decide (deg G x = k + 1) && !decide (x = v)) =
        (List.finRange (k * k)).countP (fun x => inW G v x && isH x) := by
      apply countP_congr; intro x _
      dsimp [isH, inW]
      by_cases hxH : deg G x = k + 1
      · by_cases hxv : x = v
        · rw [hxv]; simp [hxH]
        · have hnotadj : G.adj v x = false :=
            high_deg_independent (by omega : 2 ≤ k) G hc4 hmin hv hxH
          simp [hxH, hxv, hnotadj]
      · simp [hxH]
    rw [hrest]
    have hsw : listSum (NV.map
        (fun u => (List.finRange (k * k)).countP (fun w => inBlock G v u w && isH w))) =
        (List.finRange (k * k)).countP (fun w => inW G v w && isH w) := by
      have h1 : listSum (NV.map
          (fun u => (List.finRange (k * k)).countP (fun w => inBlock G v u w && isH w))) =
          listSum ((List.finRange (k * k)).map (fun w =>
            listSum (NV.map
              (fun u => if inBlock G v u w && isH w then 1 else 0)))) := by
        rw [← listSum_swap]
        apply listSum_map_congr; intro u _; exact countP_eq_listSum _ _
      rw [h1, countP_eq_listSum]
      apply listSum_map_congr; intro w _
      cases hwin : inW G v w
      · simp only [inBlock, hwin, Bool.false_and, Bool.false_eq_true, ↓reduceIte, listSum_map_const, Nat.mul_zero]
      · cases hwH : isH w
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, listSum_map_const, Nat.mul_zero]
        · simp only [inBlock, hwin, hwH, Bool.true_and, Bool.and_true, ↓reduceIte]
          dsimp [NV]
          rw [← countP_eq_listSum, countP_filter_eq]
          have hcn : (List.finRange (k * k)).countP (fun u => G.adj v u && G.adj u w) =
              commonNeighbors G v w := by
            rw [commonNeighbors]; apply countP_congr; intro u _; rw [G.symm u w]
          rw [hcn]
          exact w_unique_neighbor_in_nv (by omega : 2 ≤ k) G hc4 hmin v hv w hwin
    rw [hsw]
  have hNVlen : NV.length = k + 1 := by dsimp [NV]; rw [length_filter_eq_countP]; exact hv
  have hsum_bd : listSum (NV.map (fun u =>
      2 * (List.finRange (k * k)).countP (fun w => inBlock G v u w && isH w) + 1)) ≤
      (k + 1) * (k - 2) := by
    rw [← hNVlen, ← listSum_map_const (k - 2)]
    apply listSum_map_le
    intro u hu
    exact hblock_H u (List.mem_filter.mp hu).2
  have hsum_expand : listSum (NV.map (fun u =>
      2 * (List.finRange (k * k)).countP (fun w => inBlock G v u w && isH w) + 1)) =
      2 * listSum (NV.map (fun u =>
        (List.finRange (k * k)).countP (fun w => inBlock G v u w && isH w))) + (k + 1) := by
    rw [listSum_map_add, listSum_map_const, hNVlen]
    have h2 : ∀ (f : Fin (k * k) → Nat) (l : List (Fin (k * k))),
        listSum (l.map (fun u => 2 * f u)) = 2 * listSum (l.map f) := by
      intro f l; induction l with
      | nil => rfl
      | cons a as ih => simp only [List.map_cons, listSum]; omega
    rw [h2]
    omega
  have halg : (k + 1) * (k - 2) + (k + 1) = k * k - 1 := by
    have h1 : (k + 1) * (k - 2) + (k + 1) * 2 = (k + 1) * k := by
      rw [← Nat.mul_add]
      have : k - 2 + 2 = k := by omega
      rw [this]
    have h2 : (k + 1) * k = k * k + k := by rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

/-! ### Section 5: Exact Base-Case Obstruction (k = 3, n = 9) and Witnesses (C₅, Petersen) -/

/-- Theorem 8 (Exact k = 3 Obstruction): No C₄-free graph on 9 vertices has minimum degree ≥ 3 (f(9) ≤ 3). -/
theorem no_c4_free_9_3 : ¬ ∃ G : SimpleGraphFin 9, C4Free G ∧ ∀ v : Fin 9, 3 ≤ deg G v := by
  rintro ⟨G, hc4, hmin⟩
  have hk_odd : (3 : Nat) % 2 = 1 := rfl
  obtain ⟨v, hv_ge⟩ := exists_deg_ge_succ (k := 3) hk_odd G hmin
  have hv_le := deg_le_succ (k := 3) (by omega) G hc4 hmin v
  have hv : deg G v = 4 := by omega
  have hv_pos : 0 < (List.finRange 9).countP (fun u => G.adj v u) := by
    unfold deg at hv; omega
  obtain ⟨a1, _, hva1⟩ := (countP_pos_iff _ _).mp hv_pos
  have hcn_a1 : commonNeighbors G v a1 = 1 :=
    (rigidity_at_high_deg (k := 3) (by omega) G hc4 hmin v hv a1 hva1).2.1
  have hcn_a1_pos : 0 < (List.finRange 9).countP (fun z => G.adj v z && G.adj a1 z) := by
    unfold commonNeighbors at hcn_a1; omega
  obtain ⟨b1, _, hb1p⟩ := (countP_pos_iff _ _).mp hcn_a1_pos
  simp only [Bool.and_eq_true] at hb1p
  have hvb1 : G.adj v b1 = true := hb1p.1
  have ha1b1 : G.adj a1 b1 = true := hb1p.2
  have hne_a1b1 : a1 ≠ b1 := adj_ne G ha1b1
  have hrem_cnt : (List.finRange 9).countP (fun x => G.adj v x && (!decide (x = a1) && !decide (x = b1))) = 2 := by
    have h1 := countP_split (fun x => G.adj v x) (fun x => decide (x = a1)) (List.finRange 9)
    have ha1_1 : (List.finRange 9).countP (fun x => G.adj v x && decide (x = a1)) = 1 := by
      apply countP_eq_one_of_mem_unique _ _ (nodup_finRange 9) a1 (mem_finRange a1) (by simp [hva1])
      intro x _ hx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.2
    have h2 := countP_split (fun x => G.adj v x && !decide (x = a1)) (fun x => decide (x = b1)) (List.finRange 9)
    have hb1_1 : (List.finRange 9).countP (fun x => (G.adj v x && !decide (x = a1)) && decide (x = b1)) = 1 := by
      apply countP_eq_one_of_mem_unique _ _ (nodup_finRange 9) b1 (mem_finRange b1)
        (by simp [hvb1, hne_a1b1.symm])
      intro x _ hx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.2
    have hcongr : (List.finRange 9).countP (fun x => (G.adj v x && !decide (x = a1)) && !decide (x = b1)) =
        (List.finRange 9).countP (fun x => G.adj v x && (!decide (x = a1) && !decide (x = b1))) := by
      apply countP_congr; intro x _; simp [Bool.and_assoc]
    rw [← deg] at h1
    omega
  obtain ⟨a2, _, b2, _, hne_a2b2, ha2p, hb2p⟩ :=
    exists_two_of_countP_ge_two (fun x => G.adj v x && (!decide (x = a1) && !decide (x = b1)))
      (List.finRange 9) (nodup_finRange 9) (by rw [hrem_cnt]; exact Nat.le_refl 2)
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ha2p hb2p
  have hva2 : G.adj v a2 = true := ha2p.1
  have hvb2 : G.adj v b2 = true := hb2p.1
  have hne_a2a1 : a2 ≠ a1 := ha2p.2.1
  have hne_a2b1 : a2 ≠ b1 := ha2p.2.2
  have hne_b2a1 : b2 ≠ a1 := hb2p.2.1
  have hne_b2b1 : b2 ≠ b1 := hb2p.2.2
  have hnot_a1a2 : G.adj a1 a2 = false := by
    cases h : G.adj a1 a2
    · rfl
    · exfalso
      have h2 : 2 ≤ commonNeighbors G v a1 := by
        rw [commonNeighbors, countP_split _ (fun z => decide (z = b1))]
        have h1 : (List.finRange 9).countP (fun z => (G.adj v z && G.adj a1 z) && decide (z = b1)) = 1 := by
          apply countP_eq_one_of_mem_unique _ _ (nodup_finRange 9) b1 (mem_finRange b1)
            (by simp [hvb1, ha1b1])
          intro z _ hz; simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; exact hz.2
        have hpos : 0 < (List.finRange 9).countP (fun z => (G.adj v z && G.adj a1 z) && !decide (z = b1)) :=
          (countP_pos_iff _ _).mpr ⟨a2, mem_finRange a2, by simp [hva2, h, hne_a2b1]⟩
        omega
      omega
  have hnot_a1b2 : G.adj a1 b2 = false := by
    cases h : G.adj a1 b2
    · rfl
    · exfalso
      have h2 : 2 ≤ commonNeighbors G v a1 := by
        rw [commonNeighbors, countP_split _ (fun z => decide (z = b1))]
        have h1 : (List.finRange 9).countP (fun z => (G.adj v z && G.adj a1 z) && decide (z = b1)) = 1 := by
          apply countP_eq_one_of_mem_unique _ _ (nodup_finRange 9) b1 (mem_finRange b1)
            (by simp [hvb1, ha1b1])
          intro z _ hz; simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; exact hz.2
        have hpos : 0 < (List.finRange 9).countP (fun z => (G.adj v z && G.adj a1 z) && !decide (z = b1)) :=
          (countP_pos_iff _ _).mpr ⟨b2, mem_finRange b2, by simp [hvb2, h, hne_b2b1]⟩
        omega
      omega
  have hcn_b1 : commonNeighbors G v b1 = 1 :=
    (rigidity_at_high_deg (k := 3) (by omega) G hc4 hmin v hv b1 hvb1).2.1
  have hnot_b1a2 : G.adj b1 a2 = false := by
    cases h : G.adj b1 a2
    · rfl
    · exfalso
      have h2 : 2 ≤ commonNeighbors G v b1 := by
        rw [commonNeighbors, countP_split _ (fun z => decide (z = a1))]
        have h1 : (List.finRange 9).countP (fun z => (G.adj v z && G.adj b1 z) && decide (z = a1)) = 1 := by
          apply countP_eq_one_of_mem_unique _ _ (nodup_finRange 9) a1 (mem_finRange a1)
            (by simp [hva1, G.symm b1 a1, ha1b1])
          intro z _ hz; simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; exact hz.2
        have hpos : 0 < (List.finRange 9).countP (fun z => (G.adj v z && G.adj b1 z) && !decide (z = a1)) :=
          (countP_pos_iff _ _).mpr ⟨a2, mem_finRange a2, by simp [hva2, h, hne_a2a1]⟩
        omega
      omega
  have hnot_b1b2 : G.adj b1 b2 = false := by
    cases h : G.adj b1 b2
    · rfl
    · exfalso
      have h2 : 2 ≤ commonNeighbors G v b1 := by
        rw [commonNeighbors, countP_split _ (fun z => decide (z = a1))]
        have h1 : (List.finRange 9).countP (fun z => (G.adj v z && G.adj b1 z) && decide (z = a1)) = 1 := by
          apply countP_eq_one_of_mem_unique _ _ (nodup_finRange 9) a1 (mem_finRange a1)
            (by simp [hva1, G.symm b1 a1, ha1b1])
          intro z _ hz; simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; exact hz.2
        have hpos : 0 < (List.finRange 9).countP (fun z => (G.adj v z && G.adj b1 z) && !decide (z = a1)) :=
          (countP_pos_iff _ _).mpr ⟨b2, mem_finRange b2, by simp [hvb2, h, hne_b2a1]⟩
        omega
      omega
  obtain ⟨w1, hw1b, hw1iso⟩ := exists_block_isolated_vertex (k := 3) hk_odd (by omega) G hc4 hmin v a1 hv hva1
  obtain ⟨w2, hw2b, hw2iso⟩ := exists_block_isolated_vertex (k := 3) hk_odd (by omega) G hc4 hmin v b1 hv hvb1
  have hw1_a2 : (List.finRange 9).countP (fun x => inBlock G v a2 x && G.adj w1 x) = 1 :=
    (block_isolated_rigidity (k := 3) (by omega) G hc4 hmin v a1 w1 hv hva1 hw1b hw1iso).2
      a2 hva2 hne_a2a1 hnot_a1a2
  have hw1_b2 : (List.finRange 9).countP (fun x => inBlock G v b2 x && G.adj w1 x) = 1 :=
    (block_isolated_rigidity (k := 3) (by omega) G hc4 hmin v a1 w1 hv hva1 hw1b hw1iso).2
      b2 hvb2 hne_b2a1 hnot_a1b2
  have hw2_a2 : (List.finRange 9).countP (fun x => inBlock G v a2 x && G.adj w2 x) = 1 :=
    (block_isolated_rigidity (k := 3) (by omega) G hc4 hmin v b1 w2 hv hvb1 hw2b hw2iso).2
      a2 hva2 hne_a2b1 hnot_b1a2
  have hw2_b2 : (List.finRange 9).countP (fun x => inBlock G v b2 x && G.adj w2 x) = 1 :=
    (block_isolated_rigidity (k := 3) (by omega) G hc4 hmin v b1 w2 hv hvb1 hw2b hw2iso).2
      b2 hvb2 hne_b2b1 hnot_b1b2
  obtain ⟨w3, _, hw3p⟩ := (countP_pos_iff (fun x => inBlock G v a2 x && G.adj w1 x) (List.finRange 9)).mp (by omega)
  obtain ⟨w4, _, hw4p⟩ := (countP_pos_iff (fun x => inBlock G v b2 x && G.adj w1 x) (List.finRange 9)).mp (by omega)
  obtain ⟨w3', _, hw3'p⟩ := (countP_pos_iff (fun x => inBlock G v a2 x && G.adj w2 x) (List.finRange 9)).mp (by omega)
  obtain ⟨w4', _, hw4'p⟩ := (countP_pos_iff (fun x => inBlock G v b2 x && G.adj w2 x) (List.finRange 9)).mp (by omega)
  simp only [Bool.and_eq_true] at hw3p hw4p hw3'p hw4'p
  have hBa2_1 : blockSize G v a2 = 1 := (rigidity_at_high_deg (k := 3) (by omega) G hc4 hmin v hv a2 hva2).1
  have hBb2_1 : blockSize G v b2 = 1 := (rigidity_at_high_deg (k := 3) (by omega) G hc4 hmin v hv b2 hvb2).1
  have hw3_eq : w3' = w3 := by
    apply Classical.byContradiction
    intro hne
    have h2 : 2 ≤ blockSize G v a2 := by
      rw [blockSize, countP_split _ (fun z => decide (z = w3))]
      have h1 : (List.finRange 9).countP (fun z => inBlock G v a2 z && decide (z = w3)) = 1 := by
        apply countP_eq_one_of_mem_unique _ _ (nodup_finRange 9) w3 (mem_finRange w3)
          (by simp [hw3p.1])
        intro z _ hz; simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; exact hz.2
      have hpos : 0 < (List.finRange 9).countP (fun z => inBlock G v a2 z && !decide (z = w3)) :=
        (countP_pos_iff _ _).mpr ⟨w3', mem_finRange w3', by simp [hw3'p.1, hne]⟩
      have hcongr1 : (List.finRange 9).countP (fun z => (inW G v z && G.adj a2 z) && decide (z = w3)) = 1 := h1
      have hcongr2 : 0 < (List.finRange 9).countP (fun z => (inW G v z && G.adj a2 z) && !decide (z = w3)) := hpos
      omega
    omega
  have hw4_eq : w4' = w4 := by
    apply Classical.byContradiction
    intro hne
    have h2 : 2 ≤ blockSize G v b2 := by
      rw [blockSize, countP_split _ (fun z => decide (z = w4))]
      have h1 : (List.finRange 9).countP (fun z => inBlock G v b2 z && decide (z = w4)) = 1 := by
        apply countP_eq_one_of_mem_unique _ _ (nodup_finRange 9) w4 (mem_finRange w4)
          (by simp [hw4p.1])
        intro z _ hz; simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; exact hz.2
      have hpos : 0 < (List.finRange 9).countP (fun z => inBlock G v b2 z && !decide (z = w4)) :=
        (countP_pos_iff _ _).mpr ⟨w4', mem_finRange w4', by simp [hw4'p.1, hne]⟩
      have hcongr1 : (List.finRange 9).countP (fun z => (inW G v z && G.adj b2 z) && decide (z = w4)) = 1 := h1
      have hcongr2 : 0 < (List.finRange 9).countP (fun z => (inW G v z && G.adj b2 z) && !decide (z = w4)) := hpos
      omega
    omega
  rw [hw3_eq] at hw3'p
  rw [hw4_eq] at hw4'p
  have hne_w1w2 : w1 ≠ w2 := by
    intro heq; rw [heq] at hw1b
    simp only [inBlock, Bool.and_eq_true] at hw1b hw2b
    have hcn_vw1 : commonNeighbors G v w2 = 1 :=
      w_unique_neighbor_in_nv (k := 3) (by omega) G hc4 hmin v hv w2 hw1b.1
    have h2 : 2 ≤ commonNeighbors G v w2 := by
      rw [commonNeighbors, countP_split _ (fun z => decide (z = a1))]
      have h1 : (List.finRange 9).countP (fun z => (G.adj v z && G.adj w2 z) && decide (z = a1)) = 1 := by
        apply countP_eq_one_of_mem_unique _ _ (nodup_finRange 9) a1 (mem_finRange a1)
          (by simp [hva1, G.symm w2 a1, hw1b.2])
        intro z _ hz; simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; exact hz.2
      have hpos : 0 < (List.finRange 9).countP (fun z => (G.adj v z && G.adj w2 z) && !decide (z = a1)) :=
        (countP_pos_iff _ _).mpr ⟨b1, mem_finRange b1, by simp [hvb1, G.symm w2 b1, hw2b.2, hne_a1b1.symm]⟩
      omega
    omega
  have hne_w3w4 : w3 ≠ w4 := by
    intro heq
    have h3in := hw3p.1; have h4in := hw4p.1
    rw [heq] at h3in
    simp only [inBlock, Bool.and_eq_true] at h3in h4in
    have hcn_vw3 : commonNeighbors G v w4 = 1 :=
      w_unique_neighbor_in_nv (k := 3) (by omega) G hc4 hmin v hv w4 h3in.1
    have h2 : 2 ≤ commonNeighbors G v w4 := by
      rw [commonNeighbors, countP_split _ (fun z => decide (z = a2))]
      have h1 : (List.finRange 9).countP (fun z => (G.adj v z && G.adj w4 z) && decide (z = a2)) = 1 := by
        apply countP_eq_one_of_mem_unique _ _ (nodup_finRange 9) a2 (mem_finRange a2)
          (by simp [hva2, G.symm w4 a2, h3in.2])
        intro z _ hz; simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; exact hz.2
      have hpos : 0 < (List.finRange 9).countP (fun z => (G.adj v z && G.adj w4 z) && !decide (z = a2)) :=
        (countP_pos_iff _ _).mpr ⟨b2, mem_finRange b2, by simp [hvb2, G.symm w4 b2, h4in.2, hne_a2b2.symm]⟩
      omega
    omega
  have hle1 : commonNeighbors G w1 w2 ≤ 1 := (c4Free_iff_commonNeighbors_le_one G).mp hc4 w1 w2 hne_w1w2
  have hge2 : 2 ≤ commonNeighbors G w1 w2 := by
    rw [commonNeighbors, countP_split _ (fun z => decide (z = w3))]
    have h1 : (List.finRange 9).countP (fun z => (G.adj w1 z && G.adj w2 z) && decide (z = w3)) = 1 := by
      apply countP_eq_one_of_mem_unique _ _ (nodup_finRange 9) w3 (mem_finRange w3)
        (by simp [hw3p.2, hw3'p.2])
      intro z _ hz; simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; exact hz.2
    have hpos : 0 < (List.finRange 9).countP (fun z => (G.adj w1 z && G.adj w2 z) && !decide (z = w3)) :=
      (countP_pos_iff _ _).mpr ⟨w4, mem_finRange w4, by simp [hw4p.2, hw4'p.2, hne_w3w4.symm]⟩
    omega
  omega

/-- Explicit C₅ witness (n = 5, δ = 2, C₄-free => f(5) ≥ 3). -/
def c5Adj (u v : Fin 5) : Bool :=
  decide ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)

def c5Graph : SimpleGraphFin 5 where
  adj := c5Adj
  symm := by decide
  loopless := by decide

theorem c5_witness : C4Free c5Graph ∧ ∀ v : Fin 5, 2 ≤ deg c5Graph v := by
  refine ⟨?_, by decide⟩
  rw [c4Free_iff_commonNeighbors_le_one]
  decide

/-- Explicit Petersen witness (n = 10, δ = 3, C₄-free => f(10) ≥ 4). -/
def petersenAdj (u v : Fin 10) : Bool :=
  let a := u.val
  let b := v.val
  decide (
    (a < 5 ∧ b < 5 ∧ ((a + 1) % 5 = b ∨ (b + 1) % 5 = a)) ∨
    (a < 5 ∧ b = a + 5) ∨
    (b < 5 ∧ a = b + 5) ∨
    (5 ≤ a ∧ 5 ≤ b ∧ (((a - 5 + 2) % 5 = b - 5) ∨ ((b - 5 + 2) % 5 = a - 5)))
  )

def petersenGraph : SimpleGraphFin 10 where
  adj := petersenAdj
  symm := by decide
  loopless := by decide

theorem petersen_witness : C4Free petersenGraph ∧ ∀ v : Fin 10, 3 ≤ deg petersenGraph v := by
  refine ⟨?_, by decide⟩
  rw [c4Free_iff_commonNeighbors_le_one]
  decide

end JSP000101

#print axioms JSP000101.exists_deg_ge_succ
#print axioms JSP000101.deg_le_succ
#print axioms JSP000101.rigidity_at_high_deg
#print axioms JSP000101.high_deg_card_odd
#print axioms JSP000101.no_edge_between_matched_blocks
#print axioms JSP000101.exists_block_isolated_vertex
#print axioms JSP000101.high_deg_card_le
#print axioms JSP000101.no_c4_free_9_3
#print axioms JSP000101.c5_witness
#print axioms JSP000101.petersen_witness
