/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Continuous linear equivalences on products

Mathlib records the linear equivalences underlying `ContinuousLinearEquiv.prodComm` and
`ContinuousLinearEquiv.prodAssoc`. This file adds the matching lemma for
`ContinuousLinearEquiv.prodCongr`: it is built from `LinearEquiv.prodCongr`.

For a continuous linear endomorphism `A`, a displacement `x` and a base point `t`
give the pair `u = t + A x`, `v = u - x`. Taking `A` to be half the identity
recovers the two endpoints from their difference and midpoint.
-/

public section

namespace ContinuousLinearEquiv

variable {R : Type*} [Semiring R]
  {M₁ : Type*} [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R M₃]
  {M₄ : Type*} [TopologicalSpace M₄] [AddCommMonoid M₄] [Module R M₄]

/-- The linear equivalence underlying `e.prodCongr e'` is the product of those underlying `e`
and `e'`. -/
@[simp]
theorem prodCongr_toLinearEquiv (e : M₁ ≃L[R] M₂) (e' : M₃ ≃L[R] M₄) :
    (e.prodCongr e').toLinearEquiv = e.toLinearEquiv.prodCongr e'.toLinearEquiv :=
  (rfl)

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable {R E : Type*} [Semiring R] [AddCommGroup E] [Module R E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The continuous linear change of variables from displacement and base point
to the ordered pair with that displacement. -/
def prodSliceCoords (A : E →L[R] E) : (E × E) ≃L[R] (E × E) :=
  ((ContinuousLinearEquiv.refl R E).skewProd (.refl R E) A).trans
    ((ContinuousLinearEquiv.prodComm R E E).trans
      ((ContinuousLinearEquiv.refl R E).skewProd (.neg R) (.id R E)))

@[simp] theorem prodSliceCoords_apply (A : E →L[R] E) (p : E × E) :
    A.prodSliceCoords p = (p.2 + A p.1, p.2 + A p.1 - p.1) := by
  simp [prodSliceCoords, sub_eq_add_neg, add_comm]

@[simp] theorem prodSliceCoords_symm_apply (A : E →L[R] E) (p : E × E) :
    A.prodSliceCoords.symm p = (p.1 - p.2, p.1 - A (p.1 - p.2)) := by
  simp [prodSliceCoords]

end ContinuousLinearMap
