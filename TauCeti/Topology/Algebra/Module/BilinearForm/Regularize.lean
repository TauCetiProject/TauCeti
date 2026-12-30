/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.LinearAlgebra.BilinearForm.Regularize

/-!
# Regularizing a degenerate continuous bilinear form

Let `B` and `g` be continuous bilinear forms on a topological vector space `V`, given as continuous
linear maps into the dual, and let `z` be a finite family of vectors. The regularization of `B` is
the continuous bilinear form

`B_z (v, w) = B (v, w) + ∑ i, g (z i, v) g (z i, w)`.

Its algebraic bilinear form is `LinearMap.BilinForm.regularize`, whose results say when `B_z` is
injective and how the solutions of `B_z (v, ·) = α` solve `B (v, ·) = α`.

## Main definitions

* `ContinuousLinearMap.regularize`: the regularization of `B` by `g` and `z`.

## Main results

* `ContinuousLinearMap.toBilinForm_regularize`: the algebraic form of the regularization is the
  regularization of the algebraic form.
* `ContinuousLinearMap.injective_regularize_iff`: the two regularizations are injective together.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 V ι : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [Fintype ι]

/-- The regularization `B (v, w) + ∑ i, g (z i, v) g (z i, w)` of a continuous bilinear form `B` by
a continuous bilinear form `g` and a finite family of vectors `z`. This is
`LinearMap.BilinForm.regularize` for continuous forms. -/
def regularize (B g : V →L[𝕜] V →L[𝕜] 𝕜) (z : ι → V) : V →L[𝕜] V →L[𝕜] 𝕜 :=
  B + ∑ i, (g (z i)).smulRight (g (z i))

/-- The regularization as a sum of continuous linear maps into the dual. -/
theorem regularize_eq_add_sum (B g : V →L[𝕜] V →L[𝕜] 𝕜) (z : ι → V) :
    B.regularize g z = B + ∑ i, (g (z i)).smulRight (g (z i)) := by
  rfl

@[simp]
theorem regularize_apply (B g : V →L[𝕜] V →L[𝕜] 𝕜) (z : ι → V) (v w : V) :
    B.regularize g z v w = B v w + ∑ i, g (z i) v * g (z i) w := by
  simp [regularize]

/-- The algebraic form of the regularization is the regularization of the algebraic form. -/
@[simp]
theorem toBilinForm_regularize (B g : V →L[𝕜] V →L[𝕜] 𝕜) (z : ι → V) :
    (B.regularize g z).toBilinForm = B.toBilinForm.regularize g.toBilinForm z := by
  ext v w
  simp

/-- The regularization is injective exactly when that of the algebraic forms is. -/
theorem injective_regularize_iff {B g : V →L[𝕜] V →L[𝕜] 𝕜} {z : ι → V} :
    Function.Injective (B.regularize g z) ↔
      Function.Injective (B.toBilinForm.regularize g.toBilinForm z) := by
  rw [← toBilinForm_regularize]
  -- `ContinuousLinearMap.toBilinForm` only forgets continuity.
  exact (coe_injective.of_comp_iff (B.regularize g z)).symm

end ContinuousLinearMap
