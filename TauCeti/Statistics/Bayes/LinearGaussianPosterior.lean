/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.LinearGaussianMAP
public import TauCeti.Statistics.Bayes.Posterior
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.QuadraticForm
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The posterior of a linear Gaussian inverse problem

An unknown `u` with the Gaussian prior `N(m₀, C)` is observed through `y = A u + η` with noise
`η ∼ N(0, Γ)` and `Γ` positive definite. At every data point `y`, the posterior, the prior
reweighted by `exp(-Φ(u; y))` with the Gaussian potential `Φ(u; y) = ½ ⟪y - A u, Γ⁻¹ (y - A u)⟫`,
is the Gaussian law `N(m₀ + K (y - A m₀), P⁺)`, where `K = C Aᵀ (A C Aᵀ + Γ)⁻¹` is the Kalman gain
and `P⁺ = C - K A C` the measurement update. The prior covariance `C` is only assumed positive
semidefinite: for a singular `C` neither the prior nor the posterior has a Lebesgue density, and
for `C = 0` both are the point mass at `m₀`.

A singular `Γ` is excluded because its matrix inverse is `0` by convention: the potential then
vanishes and the posterior is the prior.

## Main results

* `TauCeti.bayesPosterior_linearGaussian`: the posterior is `N(m₀ + K (y - A m₀), P⁺)`.
* `TauCeti.integral_id_bayesPosterior_linearGaussian`: the posterior mean is `m₀ + K (y - A m₀)`.
* `TauCeti.minimizer_generalizedTikhonov_iff_eq_integral_bayesPosterior`: for `m₀ = 0` and positive
  definite `C`, the maximum a posteriori estimator is the posterior mean.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Theorem 2.4, (2.16a)–(2.17a), p. 464.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Texts in Applied Mathematics 63,
  Springer, 2015, Theorem 2.54, p. 29.
-/

public section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability WithLp
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Γ : Matrix κ κ ℝ} {C : Matrix ι ι ℝ}

/-- The Gaussian potential of a linear observation map is continuous in the unknown. -/
private theorem continuous_gaussianPotential_toEuclideanLin (A : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ)
    (y : EuclideanSpace ℝ κ) :
    Continuous fun u ↦ gaussianPotential Γ A.toEuclideanLin u y := by
  have hA : Continuous A.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  have hΓ : Continuous (Γ⁻¹).toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  simp only [gaussianPotential_def]
  fun_prop

/-- **Completion of the square.** For positive definite `C` and `Γ`, the negative log-density of the
prior `N(m, C)` plus the Gaussian potential of `A` is, up to an additive constant, the negative
log-density of the Gaussian law with the filtered mean `m + K (y - A m)` and the covariance
`P⁺`. -/
private theorem exists_inner_div_two_add_gaussianPotential_eq (hΓ : Γ.PosDef) (hC : C.PosDef)
    (A : Matrix κ ι ℝ) (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ∃ c : ℝ, ∀ u, ⟪u - m, (C⁻¹).toEuclideanLin (u - m)⟫ / 2 +
        gaussianPotential Γ A.toEuclideanLin u y =
      ⟪u - (m + (kalmanGain A Γ C).toEuclideanLin (y - A.toEuclideanLin m)),
        ((measurementUpdate A Γ C)⁻¹).toEuclideanLin
          (u - (m + (kalmanGain A Γ C).toEuclideanLin (y - A.toEuclideanLin m)))⟫ / 2 + c := by
  have hΓs : (Γ⁻¹).IsSymm := by simpa using hΓ.inv.isHermitian
  have hMs : ((measurementUpdate A Γ C)⁻¹).IsSymm := by
    simpa using (hC.measurementUpdate hΓ A).inv.isHermitian
  -- With `v = u - m` and `r = y - A m`, the sum is `½ v·M v - (Aᵀ Γ⁻¹ r)·v + const`, where `M` is
  -- the inverse of the measurement update, and `w = K r` solves `M w = Aᵀ Γ⁻¹ r`.
  set r : κ → ℝ := ofLp y - A *ᵥ ofLp m with hr
  have hw := inv_measurementUpdate_mulVec_add_kalmanGain (C := A) hC hΓ 0 r
  simp only [mulVec_zero, sub_zero, zero_add] at hw
  set M := (measurementUpdate A Γ C)⁻¹ with hM
  set w := kalmanGain A Γ C *ᵥ r
  refine ⟨w ⬝ᵥ M *ᵥ w / 2 - ((Aᵀ * Γ⁻¹) *ᵥ r) ⬝ᵥ w + r ⬝ᵥ Γ⁻¹ *ᵥ r / 2, fun u ↦ ?_⟩
  have h1 := hΓs.dotProduct_sub_mulVec_div_two_add A C⁻¹ r (ofLp u - ofLp m)
  have h2 := hMs.dotProduct_mulVec_div_two_sub_sub hw (ofLp u - ofLp m)
  have h3 : r - A *ᵥ (ofLp u - ofLp m) = ofLp y - A *ᵥ ofLp u := by
    rw [mulVec_sub, hr]
    abel
  rw [← inv_measurementUpdate hC hΓ, ← hM, h3] at h1
  simp only [gaussianPotential_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, Matrix.ofLp_toLpLin, ofLp_sub, ← sub_sub]
  rw [dotProduct_comm (C⁻¹ *ᵥ _), dotProduct_comm (M *ᵥ _)]
  linarith

/-- The linear Gaussian posterior for the standard Gaussian prior `N(0, 1)`. -/
private theorem bayesPosterior_linearGaussian_zero_one (hΓ : Γ.PosDef) (A : Matrix κ ι ℝ)
    (y : EuclideanSpace ℝ κ) :
    bayesPosterior (multivariateGaussian 0 1) (gaussianPotential Γ A.toEuclideanLin) y =
      multivariateGaussian ((kalmanGain A Γ 1).toEuclideanLin y) (measurementUpdate A Γ 1) := by
  obtain ⟨c, hc⟩ := exists_inner_div_two_add_gaussianPotential_eq hΓ PosDef.one A 0 y
  simp only [map_zero, sub_zero, zero_add] at hc
  -- Both laws are tilts of Lebesgue measure, by functions that differ by a constant.
  rw [bayesPosterior_eq_tilted (continuous_gaussianPotential_toEuclideanLin A Γ y).measurable,
    multivariateGaussian_eq_tilted PosDef.one,
    multivariateGaussian_eq_tilted (PosDef.one.measurementUpdate hΓ A),
    tilted_tilted (integrable_exp_neg_inner_div_two PosDef.one 0), ← Measure.tilted_add_const _ _ c]
  congr 1
  funext u
  have := hc u
  simp only [Pi.add_apply, sub_zero]
  linarith

/-- **The linear Gaussian posterior.** For the prior `N(m₀, C)` with a positive semidefinite,
possibly singular covariance `C`, the observation map `u ↦ A u` and the noise `N(0, Γ)` with `Γ`
positive definite, the posterior at every data point `y` is the Gaussian law
`N(m₀ + K (y - A m₀), P⁺)` with the Kalman gain `K = C Aᵀ (A C Aᵀ + Γ)⁻¹` and the measurement
update `P⁺ = C - K A C`. -/
theorem bayesPosterior_linearGaussian (A : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (hΓ : Γ.PosDef)
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) (m₀ : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    bayesPosterior (multivariateGaussian m₀ C) (gaussianPotential Γ A.toEuclideanLin) y =
      multivariateGaussian (m₀ + (kalmanGain A Γ C).toEuclideanLin (y - A.toEuclideanLin m₀))
        (measurementUpdate A Γ C) := by
  obtain ⟨L, rfl⟩ : ∃ L : Matrix ι ι ℝ, C = L * 1 * Lᵀ := by
    obtain ⟨B, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hC
    exact ⟨Bᵀ, by simp [conjTranspose_eq_transpose_of_trivial]⟩
  -- The prior is the image of `N(0, 1)` under `z ↦ L z + m₀`, and the potential pulls back to the
  -- potential of `A L` at the data `y - A m₀`. So the posterior is the image of the posterior of
  -- `N(0, 1)`, where the square can be completed.
  have hL : Measurable fun z : EuclideanSpace ℝ ι ↦ L.toEuclideanLin z + m₀ := by
    have : Continuous L.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    fun_prop
  have hprior := map_affine_multivariateGaussian 0 PosSemidef.one L m₀
  rw [map_zero, zero_add] at hprior
  have hpot (z : EuclideanSpace ℝ ι) :
      gaussianPotential Γ A.toEuclideanLin (L.toEuclideanLin z + m₀) y =
        gaussianPotential Γ (A * L).toEuclideanLin z (y - A.toEuclideanLin m₀) := by
    have h : y - A.toEuclideanLin (L.toEuclideanLin z + m₀) =
        y - A.toEuclideanLin m₀ - (A * L).toEuclideanLin z := by
      rw [map_add, toLpLin_mul_same, LinearMap.comp_apply]
      abel
    rw [gaussianPotential_def, gaussianPotential_def, h]
  have hpost := bayesPosterior_linearGaussian_zero_one hΓ (A * L) (y - A.toEuclideanLin m₀)
  rw [bayesPosterior_eq_tilted (continuous_gaussianPotential_toEuclideanLin _ Γ _).measurable]
    at hpost
  have hmap := Measure.map_tilted (multivariateGaussian 0 1) hL
    (continuous_gaussianPotential_toEuclideanLin A Γ y).measurable.neg
  simp only [Function.comp_def, Pi.neg_apply, hpot] at hmap
  rw [hpost, hprior, map_affine_multivariateGaussian _
    (PosSemidef.one.measurementUpdate hΓ.posSemidef _)] at hmap
  rw [bayesPosterior_eq_tilted (continuous_gaussianPotential_toEuclideanLin A Γ y).measurable,
    measurementUpdate_mul_mul_transpose, kalmanGain_mul_mul_transpose, toLpLin_mul_same,
    LinearMap.comp_apply, add_comm m₀, hmap]
  rfl

/-- **The posterior mean** of a linear Gaussian problem is the filtered mean
`m₀ + K (y - A m₀)`. -/
theorem integral_id_bayesPosterior_linearGaussian (A : Matrix κ ι ℝ) (hΓ : Γ.PosDef)
    (hC : C.PosSemidef) (m₀ : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ∫ u, u ∂bayesPosterior (multivariateGaussian m₀ C) (gaussianPotential Γ A.toEuclideanLin) y =
      m₀ + (kalmanGain A Γ C).toEuclideanLin (y - A.toEuclideanLin m₀) := by
  rw [bayesPosterior_linearGaussian A Γ hΓ C hC, integral_id_multivariateGaussian]

/-- **The maximum a posteriori estimator is the posterior mean.** For the prior `N(0, C)` with `C`
positive definite and the noise `N(0, Γ)`, `u` minimizes the generalized Tikhonov functional
`½ ⟪y - A u, Γ⁻¹ (y - A u)⟫ + ½ ⟪u, C⁻¹ u⟫` exactly when it is the mean of the posterior. For a
singular `Γ` the matrix inverse `Γ⁻¹` is `0` and both are `0`. -/
theorem minimizer_generalizedTikhonov_iff_eq_integral_bayesPosterior (A : Matrix κ ι ℝ)
    (hΓ : Γ.PosSemidef) (hC : C.PosDef) (y : EuclideanSpace ℝ κ) (u : EuclideanSpace ℝ ι) :
    (∀ v, gaussianPotential Γ A.toEuclideanLin u y + ⟪u, (C⁻¹).toEuclideanLin u⟫ / 2 ≤
        gaussianPotential Γ A.toEuclideanLin v y + ⟪v, (C⁻¹).toEuclideanLin v⟫ / 2) ↔
      u = ∫ v, v ∂bayesPosterior (multivariateGaussian 0 C)
        (gaussianPotential Γ A.toEuclideanLin) y := by
  by_cases hU : IsUnit Γ
  · have hΓ' : Γ.PosDef := hΓ.posDef_iff_isUnit.2 hU
    rw [minimizer_generalizedTikhonov_iff A Γ hΓ' C hC,
      integral_id_bayesPosterior_linearGaussian A hΓ' hC.posSemidef, map_zero, sub_zero, zero_add]
  · -- The potential vanishes, so the posterior is the prior.
    have hpot (v : EuclideanSpace ℝ ι) : gaussianPotential Γ A.toEuclideanLin v y = 0 := by
      simp [gaussianPotential_def, nonsing_inv_apply_not_isUnit _
        ((isUnit_iff_isUnit_det _).not.1 hU)]
    have hpot₀ (v : EuclideanSpace ℝ ι) :
        gaussianPotential 1 (0 : Matrix κ ι ℝ).toEuclideanLin v 0 = 0 := by
      simp [gaussianPotential_def]
    have h := minimizer_generalizedTikhonov_iff (0 : Matrix κ ι ℝ) 1 PosDef.one C hC 0 u
    rw [bayesPosterior_eq_tilted (continuous_gaussianPotential_toEuclideanLin A Γ y).measurable]
    simp only [hpot₀] at h
    simpa [hpot] using h

end TauCeti
