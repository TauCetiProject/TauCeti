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

For a basis `b` of `F` and a basis `b'` of its continuous dual, the coordinates in `b'` of the dual
basis of `b` form the inverse of the matrix `(b'ⱼ(bₗ))` of the values of `b'` on `b`
(`Module.Basis.sum_repr_coord_mul_apply`).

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

namespace Module.Basis

variable {𝕜 ι κ F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype ι]
  [DecidableEq κ] [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]
  [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]

/-- The coordinates in a basis `b'` of the continuous dual of `F` of the dual basis of a basis `b`
of `F` form the inverse of the matrix of the values of `b'` on `b`. -/
theorem sum_repr_coord_mul_apply (b' : Basis ι 𝕜 (F →L[𝕜] 𝕜)) (b : Basis κ 𝕜 F) (l l' : κ) :
    ∑ j, b'.repr (LinearMap.toContinuousLinearMap (b.coord l)) j * b' j (b l') =
      if l = l' then 1 else 0 := by
  have h := congrArg (fun L : F →L[𝕜] 𝕜 ↦ L (b l'))
    (b'.sum_repr (LinearMap.toContinuousLinearMap (b.coord l)))
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply] at h
  rw [h]
  exact if_congr eq_comm rfl rfl

end Module.Basis
