/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Vectors with prescribed real coordinates against a predual basis

Let `F` be a finite-dimensional Hausdorff real topological vector space and `b` a basis of its
continuous dual, with predual vectors `eⱼ = b.predualVector j`. For complex functions `gⱼ` and a
real factor `c`, `Module.Basis.sumReSmulPredualVector` is the function `y ↦ c • ∑ⱼ Re (gⱼ y) • eⱼ`
into `F`. A continuous functional `ℓ` reads it through the coordinates of `ℓ` in `b`
(`Module.Basis.apply_sumReSmulPredualVector`), and it is continuous when every `gⱼ` is
(`Module.Basis.continuous_sumReSmulPredualVector`).

These functions are the chart readings of sections assembled from the real parts of complex
functions, for instance from the localizations of a bundle distribution.
-/

public section

noncomputable section

namespace Module.Basis

variable {ι E F : Type*} [Fintype ι] [AddCommGroup F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F] [FiniteDimensional ℝ F]

/-- The function `y ↦ c • ∑ⱼ Re (gⱼ y) • eⱼ` assembled from the real parts of complex functions
`gⱼ`, one for each vector of a basis `b` of the continuous dual of `F`, against the predual
vectors `eⱼ` of `b`. -/
def sumReSmulPredualVector (b : Basis ι ℝ (F →L[ℝ] ℝ)) (c : ℝ) (g : ι → E → ℂ) (y : E) : F :=
  c • ∑ j, (g j y).re • b.predualVector j

theorem sumReSmulPredualVector_apply (b : Basis ι ℝ (F →L[ℝ] ℝ)) (c : ℝ) (g : ι → E → ℂ)
    (y : E) : b.sumReSmulPredualVector c g y = c • ∑ j, (g j y).re • b.predualVector j :=
  (rfl)

/-- A continuous functional reads `y ↦ c • ∑ⱼ Re (gⱼ y) • eⱼ` through its coordinates in `b`. -/
@[simp]
theorem apply_sumReSmulPredualVector (b : Basis ι ℝ (F →L[ℝ] ℝ)) (c : ℝ) (g : ι → E → ℂ)
    (y : E) (ℓ : F →L[ℝ] ℝ) :
    ℓ (b.sumReSmulPredualVector c g y) = c * ∑ j, (g j y).re * b.repr ℓ j := by
  simp [sumReSmulPredualVector_apply, map_sum]

theorem continuous_sumReSmulPredualVector [TopologicalSpace E] (b : Basis ι ℝ (F →L[ℝ] ℝ))
    (c : ℝ) {g : ι → E → ℂ} (hg : ∀ j, Continuous (g j)) :
    Continuous (b.sumReSmulPredualVector c g) :=
  continuous_const.smul (continuous_finsetSum _ fun j _ ↦
    (Complex.continuous_re.comp (hg j)).smul continuous_const)

end Module.Basis
