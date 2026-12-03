/-
Wave2AuditCore.lean
Pure Lean 4.36.0 core (Init only, zero Mathlib imports, -DwarningAsError=true).
Core wall-reducing lemmas from Wave 2:
  1. Hurwitz Q_8 unit norm = 1 and multiplicative closure of unit norm.
  2. Fixed-index cyclotomic ceiling: p - 1 = e * f with f <= e + 1 implies p <= e^2 + e + 1.
-/

namespace Wave2AuditCore

structure QuatInt where
  w : Int
  x : Int
  y : Int
  z : Int
deriving DecidableEq

def qNorm (q : QuatInt) : Int :=
  q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z

def qMul (p q : QuatInt) : QuatInt :=
  ⟨p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
   p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
   p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
   p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w⟩

def q8Units : List QuatInt :=
  [⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩,
   ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩,
   ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩,
   ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩]

theorem q8_units_norm_one :
    q8Units.all (fun q => qNorm q == 1) = true := by
  decide

theorem q8_unit_mul_norm_one :
    q8Units.all (fun p => q8Units.all (fun q => qNorm (qMul p q) == 1)) = true := by
  decide

theorem fixed_index_cyclotomic_ceiling (p e f : Nat)
    (hp : p = e * f + 1) (hf : f ≤ e + 1) :
    p ≤ e * e + e + 1 := by
  have hmul : e * f ≤ e * (e + 1) := Nat.mul_le_mul_left e hf
  have hexp : e * (e + 1) = e * e + e := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

end Wave2AuditCore

#print axioms Wave2AuditCore.q8_units_norm_one
#print axioms Wave2AuditCore.q8_unit_mul_norm_one
#print axioms Wave2AuditCore.fixed_index_cyclotomic_ceiling
