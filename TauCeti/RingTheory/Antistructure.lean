/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Ring.Units
public import Mathlib.RingTheory.RingInvo

/-!
# Antistructures on a ring

An antistructure on a ring `R` in the sense of Wall, also called an `ε`-involution, is a ring
isomorphism `σ` from `R` to `Rᵐᵒᵖ` together with a unit `ε` such that `σ (σ r) = ε r ε⁻¹` and
`σ ε = ε⁻¹`. The isomorphism need not square to the identity; a ring involution is the case
`ε = 1`.

## Main definitions

* `TauCeti.Antistructure R`: an antistructure on `R`.
* `TauCeti.Antistructure.conj`: its conjugation `σ`, as a function `R → R`.
* `TauCeti.Antistructure.ofRingInvo`: the antistructure with unit `1` of a ring involution.
* `TauCeti.Antistructure.op`: the opposite antistructure on `Rᵐᵒᵖ`, with the same conjugation and
  the unit `ε⁻¹`.
* The negation `-A`, with the same conjugation and the unit `-ε`; `-(-A) = A`.

## References

* C. T. C. Wall, *On the axiomatic foundations of the theory of Hermitian forms*, Proc. Cambridge
  Philos. Soc. 67 (1970), 243–250.
-/

public section

open MulOpposite

namespace TauCeti

/-- An antistructure on a ring `R` (Wall), also called an `ε`-involution: a ring isomorphism
`σ` from `R` to `Rᵐᵒᵖ` together with a unit `ε` such that `σ (σ r) = ε r ε⁻¹` and `σ ε = ε⁻¹`.
The isomorphism need not square to the identity. -/
structure Antistructure (R : Type*) [Semiring R] where
  /-- The conjugation, as a ring isomorphism from `R` to `Rᵐᵒᵖ`. -/
  toRingEquiv : R ≃+* Rᵐᵒᵖ
  /-- The unit `ε` of the antistructure. -/
  unit : Rˣ
  conj_conj' (r : R) : (toRingEquiv (toRingEquiv r).unop).unop = unit * r * ↑unit⁻¹
  conj_unit' : (toRingEquiv unit).unop = ↑unit⁻¹

namespace Antistructure

section Semiring

variable {R : Type*} [Semiring R] (A : Antistructure R)

/-- The conjugation `σ` of an antistructure, as a function `R → R`. -/
def conj (r : R) : R :=
  (A.toRingEquiv r).unop

@[ext]
theorem ext {A B : Antistructure R} (h : ∀ r, A.conj r = B.conj r) (hu : A.unit = B.unit) :
    A = B := by
  obtain ⟨σ, u, _, _⟩ := A
  obtain ⟨τ, v, _, _⟩ := B
  obtain rfl : σ = τ := RingEquiv.ext fun r ↦ unop_injective (h r)
  obtain rfl : u = v := hu
  rfl

@[simp]
theorem unop_toRingEquiv (r : R) : (A.toRingEquiv r).unop = A.conj r :=
  (rfl)

@[simp]
theorem conj_conj (r : R) : A.conj (A.conj r) = A.unit * r * ↑A.unit⁻¹ :=
  A.conj_conj' r

@[simp]
theorem conj_unit : A.conj A.unit = ↑A.unit⁻¹ :=
  A.conj_unit'

@[simp]
theorem conj_mul (r s : R) : A.conj (r * s) = A.conj s * A.conj r := by
  simp only [conj, map_mul, unop_mul]

@[simp]
theorem conj_add (r s : R) : A.conj (r + s) = A.conj r + A.conj s := by
  simp only [conj, map_add, unop_add]

@[simp]
theorem conj_one : A.conj 1 = 1 := by
  simp only [conj, map_one, unop_one]

@[simp]
theorem conj_zero : A.conj 0 = 0 := by
  simp only [conj, map_zero, unop_zero]

@[simp]
theorem conj_unit_inv : A.conj ↑A.unit⁻¹ = A.unit := by
  have h : A.conj ↑A.unit⁻¹ * A.conj A.unit = 1 := by
    rw [← conj_mul, Units.mul_inv, conj_one]
  rwa [conj_unit, Units.mul_inv_eq_one] at h

/-- A ring involution is an antistructure with unit `1`. -/
def ofRingInvo (σ : RingInvo R) : Antistructure R where
  toRingEquiv := σ
  unit := 1
  conj_conj' r := by
    rw [Units.val_one, inv_one, Units.val_one, one_mul, mul_one]
    exact σ.involution r
  conj_unit' := by simp

@[simp]
theorem ofRingInvo_conj (σ : RingInvo R) (r : R) : (ofRingInvo σ).conj r = (σ r).unop :=
  (rfl)

@[simp]
theorem ofRingInvo_unit (σ : RingInvo R) : (ofRingInvo σ).unit = 1 :=
  (rfl)

/-- The opposite antistructure on `Rᵐᵒᵖ`: the conjugation `op r ↦ op (σ r)` with the unit
`op ε⁻¹`. The unit is inverted because in `Rᵐᵒᵖ` the identity `σ (σ r) = ε r ε⁻¹` reads
`σ (σ r) = ε⁻¹ r ε`. -/
protected def op : Antistructure Rᵐᵒᵖ where
  toRingEquiv := RingEquiv.op A.toRingEquiv
  unit := Units.opEquiv.symm (op A.unit⁻¹)
  conj_conj' r := unop_injective <| by simp [← map_inv, ← op_inv, mul_assoc]
  conj_unit' := unop_injective <| by simp [← map_inv, ← op_inv]

@[simp]
theorem op_conj (r : Rᵐᵒᵖ) : A.op.conj r = op (A.conj r.unop) := by
  simp [Antistructure.op, ← unop_toRingEquiv]

@[simp]
theorem val_unit_op : (A.op.unit : Rᵐᵒᵖ) = op ↑A.unit⁻¹ := by
  simp [Antistructure.op, -op_inv]

@[simp]
theorem val_inv_unit_op : (↑A.op.unit⁻¹ : Rᵐᵒᵖ) = op ↑A.unit := by
  simp [Antistructure.op, ← map_inv, ← op_inv]

end Semiring

section Ring

variable {R : Type*} [Ring R] (A : Antistructure R)

@[simp]
theorem conj_neg (r : R) : A.conj (-r) = -A.conj r := by
  simp only [conj, map_neg, unop_neg]

@[simp]
theorem conj_sub (r s : R) : A.conj (r - s) = A.conj r - A.conj s := by
  simp only [conj, map_sub, unop_sub]

/-- The antistructure with the same conjugation and the unit `-ε`. -/
instance : Neg (Antistructure R) where
  neg A :=
    { toRingEquiv := A.toRingEquiv
      unit := -A.unit
      conj_conj' r := by simp
      conj_unit' := by simp }

@[simp]
theorem neg_conj (r : R) : (-A).conj r = A.conj r :=
  (rfl)

@[simp]
theorem unit_neg : (-A).unit = -A.unit :=
  (rfl)

instance : InvolutiveNeg (Antistructure R) where
  neg_neg A := by ext <;> simp

/-- The opposite of the negated antistructure is the negated opposite: both have the unit
`op (-ε⁻¹)`. -/
@[simp]
theorem op_neg : (-A).op = -A.op := by
  ext <;> simp

end Ring

end Antistructure

end TauCeti
