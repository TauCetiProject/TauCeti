/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.StarProjection.Jacobian
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative

/-!
# The derivative of the Jacobian along a plane

Let `A s : E → F` be a curve of linear maps with derivative `B ∘ A t` at `t`, as the differentials
of a flow are, and let `S` be a `k`-plane. Then the Jacobian `J_S (A s)` of
`Euclidean.grassmannian.jacobian` has derivative `tr (P ∘ B) · J_S (A t)` at `t`, where `P` is the
orthogonal projection onto the image `A t (S)`
(`Euclidean.grassmannian.hasDerivAt_jacobian_of_hasDerivAt_comp`).

The case `A t = 1` is `ContinuousLinearMap.hasDerivAt_normDet_domRestrict_of_eq_one`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §39.
-/

public section

namespace Euclidean.grassmannian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {k : ℕ}

/-- **The derivative of the Jacobian along a plane.** If `A` has derivative `B ∘ A t` at `t`, then,
for the plane `S = range P`, the function `s ↦ J_S (A s)` has derivative `tr (P' ∘ B) · J_S (A t)`
at `t`, where `P'` is the orthogonal projection onto `A t (S)`. -/
theorem hasDerivAt_jacobian_of_hasDerivAt_comp {A : ℝ → E →L[ℝ] F} {B : F →L[ℝ] F} {t : ℝ}
    (hA : HasDerivAt A (B ∘L A t) t) (P : grassmannian ℝ E k) :
    HasDerivAt (fun s ↦ jacobian (A s) P)
      (LinearMap.trace ℝ F
          (((A t ∘L (P : E →L[ℝ] E)).range.starProjection ∘L B : F →L[ℝ] F) : F →ₗ[ℝ] F) *
        jacobian (A t) P) t := by
  have hD : HasDerivAt (fun s ↦ (A s).domRestrict (P : E →L[ℝ] E).range)
      (B ∘L (A t).domRestrict (P : E →L[ℝ] E).range) t := by
    simpa only [ContinuousLinearMap.domRestrict, ContinuousLinearMap.comp_zero, add_zero,
      ContinuousLinearMap.comp_assoc] using
      hA.clm_comp (hasDerivAt_const t (P : E →L[ℝ] E).range.subtypeL)
  have hrange : (A t ∘L (P : E →L[ℝ] E)).range =
      ((A t).toLinearMap.domRestrict (P : E →L[ℝ] E).range).range := by
    rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, ContinuousLinearMap.toLinearMap_comp]
  simpa only [jacobian_def, hrange, ContinuousLinearMap.toLinearMap_domRestrict] using
    ContinuousLinearMap.hasDerivAt_normDet_of_hasDerivAt_comp hD

end Euclidean.grassmannian
