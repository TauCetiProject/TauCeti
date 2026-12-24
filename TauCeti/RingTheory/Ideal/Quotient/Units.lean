/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Units of quotient rings

Two facts about the units of `R ⧸ I`: when a unit whose value is the class of an element `α : R` is
trivial, and the Chinese remainder theorem for the units modulo a product of two coprime ideals.

## Main definitions

* `Ideal.unitsQuotientMulEquivProd`: the equivalence `(R ⧸ I * J)ˣ ≃* (R ⧸ I)ˣ × (R ⧸ J)ˣ` for two
  coprime ideals of a commutative ring, whose components are the two reductions.

## Main results

* `Ideal.Quotient.units_eq_one_iff_sub_one_mem`: a unit whose value is the class of `α` is trivial
  exactly when `α - 1 ∈ I`.
-/

public section

namespace Ideal

/-- A unit of `R ⧸ I` whose value is the class of `α` is trivial exactly when `α - 1 ∈ I`. -/
theorem Quotient.units_eq_one_iff_sub_one_mem {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
    {a : (R ⧸ I)ˣ} {α : R} (ha : (a : R ⧸ I) = Quotient.mk I α) : a = 1 ↔ α - 1 ∈ I := by
  simp [Units.ext_iff, ha, Quotient.mk_eq_one_iff_sub_mem]

variable {R : Type*} [CommRing R] {I J : Ideal R}

/-- **The Chinese remainder theorem for unit groups.** For coprime ideals `I` and `J`, the units
modulo `I * J` are the pairs of a unit modulo `I` and a unit modulo `J`. -/
noncomputable def unitsQuotientMulEquivProd (h : IsCoprime I J) :
    (R ⧸ I * J)ˣ ≃* (R ⧸ I)ˣ × (R ⧸ J)ˣ :=
  (Units.mapEquiv (quotientMulEquivQuotientProd I J h).toMulEquiv).trans MulEquiv.prodUnits

/-- The equivalence on units is the ring-level Chinese remainder equivalence, on units. -/
theorem unitsQuotientMulEquivProd_def (h : IsCoprime I J) :
    unitsQuotientMulEquivProd h =
      (Units.mapEquiv (quotientMulEquivQuotientProd I J h).toMulEquiv).trans MulEquiv.prodUnits :=
  (rfl)

/-- The first component of the Chinese remainder equivalence on units is reduction modulo `I`. -/
@[simp]
theorem unitsQuotientMulEquivProd_fst (h : IsCoprime I J) (u : (R ⧸ I * J)ˣ) :
    (unitsQuotientMulEquivProd h u).1 =
      Units.map (Quotient.factor (mul_le_left : I * J ≤ I)).toMonoidHom u :=
  Units.ext <| by simp [unitsQuotientMulEquivProd, MulEquiv.prodUnits]

/-- The second component of the Chinese remainder equivalence on units is reduction modulo `J`. -/
@[simp]
theorem unitsQuotientMulEquivProd_snd (h : IsCoprime I J) (u : (R ⧸ I * J)ˣ) :
    (unitsQuotientMulEquivProd h u).2 =
      Units.map (Quotient.factor (mul_le_right : I * J ≤ J)).toMonoidHom u :=
  Units.ext <| by simp [unitsQuotientMulEquivProd, MulEquiv.prodUnits]

end Ideal
