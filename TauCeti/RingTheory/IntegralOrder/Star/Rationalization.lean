/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.Star.Order
public import TauCeti.Algebra.TensorProduct.Subalgebra
public import Mathlib.Algebra.Star.TensorProduct

/-!
# Rationalization of a star-order

A full star-order in a rational algebra spans that algebra over the rationals. The canonical
scalar-extension isomorphism preserves the given involution, so the rational algebra of the
order is recovered together with its star structure.
-/

public section

noncomputable section

open scoped TensorProduct nonZeroDivisors

namespace TauCeti.StarOrder

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℚ B] (O : StarOrder B)

/-- The canonical algebra equivalence from the rationalization of a full star-order to its
ambient rational algebra. -/
def rationalizationAlgEquiv : (ℚ ⊗[ℤ] O) ≃ₐ[ℚ] B :=
  (O.toSubalgebra.isBaseChange_val (K := ℚ) ℤ⁰ O.isOrder.span_eq_top).algEquiv

@[simp]
theorem rationalizationAlgEquiv_tmul (r : ℚ) (a : O) :
    O.rationalizationAlgEquiv (r ⊗ₜ[ℤ] a) = r • (a : B) := by
  exact IsBaseChange.algEquiv_tmul _ _ _

/-- The rationalization identification preserves the involution. -/
@[simp]
theorem rationalizationAlgEquiv_star (x : ℚ ⊗[ℤ] O) :
    O.rationalizationAlgEquiv (star x) = star (O.rationalizationAlgEquiv x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a => simp
  | add x y hx hy => simp [hx, hy]

end TauCeti.StarOrder
