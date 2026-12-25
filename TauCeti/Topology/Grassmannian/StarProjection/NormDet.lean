/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Topology.Grassmannian.StarProjection.Basic
public import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative

/-!
# Continuity of the plane Jacobian

The norm determinant on a plane is continuous in the linear map and the unoriented plane.
This lets one integrate plane Jacobians against measures on the Grassmannian.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §39.

Adapted from Riccardo Brasca's
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory)
formalization, commits
`2decfffcae50e5accd553d9ae986520ab2437a1a`,
`c796522d2e5923ab88447ab34cccab03995f048e`, and
`c6842a2473492459cd0b601de59a96c63c76f998`.
-/

public noncomputable section

open scoped Real

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The area Jacobian of a linear map on a plane varies continuously with the map and the
unoriented plane. -/
theorem grassmannian.continuous_normDet_domRestrict
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {k : ℕ} :
    Continuous (fun z : (E →L[ℝ] V) × grassmannian ℝ E k ↦
      (z.1.toLinearMap.domRestrict z.2.val.range).normDet) := by
  have hadj : Continuous (fun z : (E →L[ℝ] V) × grassmannian ℝ E k ↦ z.1.adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp continuous_fst
  have hc : Continuous (fun z : (E →L[ℝ] V) × grassmannian ℝ E k ↦
      √(LinearMap.det ((1 : E →L[ℝ] E) +
        z.2.val * (z.1.adjoint.comp z.1 - 1)).toLinearMap)) :=
    (ContinuousLinearMap.continuous_det.comp
      (continuous_const.add ((continuous_subtypeVal.comp continuous_snd).mul
        ((hadj.clm_comp continuous_fst).sub continuous_const)))).sqrt
  refine hc.congr fun z ↦ ?_
  obtain ⟨_, hp⟩ := grassmannian.eq_starProjection_range z.2.property
  rw [ContinuousLinearMap.normDet_domRestrict_eq_sqrt_det, ← hp]

end Euclidean
