/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.Star.Order
public import TauCeti.RingTheory.Subring.RationalBaseChange
public import Mathlib.Algebra.Star.TensorProduct

/-!
# Rationalization of a star-order

A full star-order in a rational algebra spans that algebra over the rationals. The canonical
scalar-extension isomorphism preserves the given involution, so the rational algebra of the
order is recovered together with its star structure.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.StarOrder

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℚ B] (O : StarOrder B)

/-- The rationalization identification preserves the involution. -/
@[simp]
theorem ratBaseChangeEquiv_star (x : ℚ ⊗[ℤ] O) :
    O.toSubalgebra.toSubring.ratBaseChangeEquiv O.isOrder.span_eq_top
      (star x : ℚ ⊗[ℤ] O) =
        star (O.toSubalgebra.toSubring.ratBaseChangeEquiv O.isOrder.span_eq_top x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    rw [TensorProduct.star_tmul, Subring.ratBaseChangeEquiv_tmul O.toSubalgebra.toSubring
      O.isOrder.span_eq_top (star r) (star a : O),
      Subring.ratBaseChangeEquiv_tmul O.toSubalgebra.toSubring O.isOrder.span_eq_top r a]
    simp
  | add x y hx hy => simp [hx, hy]

/-- The rationalization of a full star-order as an algebra with involution. -/
def rationalizationStarAlgEquiv : (ℚ ⊗[ℤ] O) ≃⋆ₐ[ℚ] B :=
  StarAlgEquiv.ofAlgEquiv
    (O.toSubalgebra.toSubring.ratBaseChangeEquiv O.isOrder.span_eq_top) O.ratBaseChangeEquiv_star

@[simp]
theorem rationalizationStarAlgEquiv_tmul (r : ℚ) (a : O) :
    O.rationalizationStarAlgEquiv (r ⊗ₜ[ℤ] a) = r • (a : B) :=
  Subring.ratBaseChangeEquiv_tmul O.toSubalgebra.toSubring O.isOrder.span_eq_top r a

end TauCeti.StarOrder
