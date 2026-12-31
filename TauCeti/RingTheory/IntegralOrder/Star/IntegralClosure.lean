/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.Star.Order
public import Mathlib.RingTheory.Nilpotent.Defs
import TauCeti.RingTheory.Etale.Reduced
import TauCeti.RingTheory.IntegralOrder.Etale

/-!
# The star-order of integral elements

Let `E` be a finite reduced commutative `ℚ`-algebra, that is a finite product of number fields, with
an involution `x ↦ star x`. The integral closure of `ℤ` in `E` is a `ℤ`-order, and it is stable
under the involution, because a ring automorphism preserves integrality. This file bundles it as a
star-order `TauCeti.StarOrder.integralClosure E`. For a CM field with complex conjugation it is the
ring of integers.

## Main definitions

* `TauCeti.StarOrder.integralClosure E`: the star-order of the elements of `E` integral over `ℤ`.

## Main results

* `TauCeti.StarOrder.le_integralClosure`: it is the largest star-order of `E`.
-/

public section

namespace TauCeti.StarOrder

variable (E : Type*) [CommRing E] [StarRing E] [Algebra ℚ E] [Module.Finite ℚ E]
  [IsReduced E]

/-- The integral closure of `ℤ` in a finite reduced commutative `ℚ`-algebra with involution, as a
star-order. -/
protected def integralClosure : StarOrder E :=
  have : Algebra.Etale ℚ E :=
    algebraEtale_iff_finite_and_isReduced.mpr ⟨inferInstance, inferInstance⟩
  ofSubalgebra (_root_.integralClosure ℤ E) IntegralOrder.integralClosure_isOrder_of_etale <|
    SetLike.ext fun x ↦ by
      rw [Subalgebra.mem_star_iff, mem_integralClosure_iff, mem_integralClosure_iff]
      exact ⟨fun h ↦ by simpa [starRingEnd_apply] using h.map (starRingEnd E).toIntAlgHom,
        fun h ↦ h.map (starRingEnd E).toIntAlgHom⟩

@[simp]
theorem toSubalgebra_integralClosure :
    (StarOrder.integralClosure E).toSubalgebra = _root_.integralClosure ℤ E :=
  toSubalgebra_ofSubalgebra ..

variable {E}

@[simp]
theorem mem_integralClosure {x : E} : x ∈ StarOrder.integralClosure E ↔ IsIntegral ℤ x := by
  rw [← mem_toSubalgebra, toSubalgebra_integralClosure, mem_integralClosure_iff]

/-- **The star-order of integral elements contains every star-order.** -/
theorem le_integralClosure (O : StarOrder E) : O ≤ StarOrder.integralClosure E := fun _ hx ↦
  mem_integralClosure.mpr (O.isOrder.isIntegral hx)

end TauCeti.StarOrder
