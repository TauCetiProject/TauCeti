/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.LinearAlgebra.Matrix.Control.Riccati
public import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Analysis.Convolution.Density
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Statistics.Bayes.Gaussian.Density
import TauCeti.Statistics.Bayes.LinearGaussian.Posterior

/-!
# The evidence of a linear Gaussian inverse problem

An unknown `u` with the Gaussian prior `N(m₀, C)` is observed through `y = A u + η` with
independent noise `η ∼ N(0, Γ)` and `Γ` positive definite. The data `y` then have the law
`N(A m₀, A C Aᵀ + Γ)`, and the density of this law is the average of the densities of `N(A u, Γ)`
over the prior. Here this is proved at every data point `y`, not only at almost every one. With the
posterior computed in `TauCeti.bayesPosterior_linearGaussian`, this gives Bayes' formula

`N(A u, Γ)(y) N(m₀, C)(du) = N(A m₀, A C Aᵀ + Γ)(y) N(m₀ + K (y - A m₀), P⁺)(du)`

as an equality of measures, with the densities at `y` written explicitly. The prior covariance `C`
may be singular.

For one real observation `⟪x, u⟫ + η`, `η ∼ N(0, v)`, the evidence is a real Gaussian density, and
the posterior covariance is `C - (C x) (C x)ᵀ / (v + x ⬝ C x)`, which differs from `C` by a matrix
of rank at most one.

## Main results

* `Matrix.lintegral_multivariateGaussianPDF_linearGaussian`: the average of the density of
  `N(A u, Γ)` at `y` over the prior is the density of `N(A m₀, A C Aᵀ + Γ)` at `y`.
* `Matrix.withDensity_multivariateGaussianPDF_linearGaussian`: the prior weighted by the density of
  the observation is the evidence times the posterior.
* `Matrix.PosSemidef.withDensity_gaussianPDF_inner_multivariateGaussian`: the case of one real
  observation.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Theorem 2.4, p. 464.
* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §2.3.3,
  equations (2.113)–(2.117).
-/

public section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Γ : Matrix κ κ ℝ} {C : Matrix ι ι ℝ}

/-- **The evidence of a linear Gaussian problem.** Averaging the density of `N(A u, Γ)` at `y` over
the prior `u ∼ N(m₀, C)` gives the density of `N(A m₀, A C Aᵀ + Γ)` at `y`, for every `y`. The noise
covariance `Γ` is positive definite and the prior covariance `C` may be singular. -/
theorem _root_.Matrix.lintegral_multivariateGaussianPDF_linearGaussian (A : Matrix κ ι ℝ)
    (hΓ : Γ.PosDef) (hC : C.PosSemidef) (m₀ : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ∫⁻ u, multivariateGaussianPDF (A.toEuclideanLin u) Γ y ∂multivariateGaussian m₀ C =
      multivariateGaussianPDF (A.toEuclideanLin m₀) (innovationCov A Γ C) y := by
  have hA : Continuous A.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  have hS : (innovationCov A Γ C).PosDef := hC.posDef_innovationCov hΓ A
  have hmap := map_affine_multivariateGaussian m₀ hC A 0
  simp only [add_zero] at hmap
  have hlaw : ((multivariateGaussian m₀ C).prod (multivariateGaussian 0 Γ)).map
      (fun z ↦ z.2 + A.toEuclideanLin z.1) =
      multivariateGaussian (A.toEuclideanLin m₀) (innovationCov A Γ C) := by
    have hc := multivariateGaussian_conv_multivariateGaussian (A.toEuclideanLin m₀) 0
      (show (A * C * A.transpose).PosSemidef by simpa using hC.mul_mul_conjTranspose_same A)
      hΓ.posSemidef
    rw [add_zero, ← innovationCov_def, ← hmap, Measure.conv,
      ← Measure.map_id (μ := multivariateGaussian 0 Γ),
      Measure.map_prod_map _ _ hA.measurable measurable_id,
      Measure.map_map measurable_add (hA.measurable.prodMap measurable_id)] at hc
    simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, add_comm] using hc
  have hcont (m : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) :
      Continuous (multivariateGaussianPDF m S) := by
    rw [multivariateGaussianPDF_def]
    exact ENNReal.continuous_ofReal.comp (continuous_multivariateGaussianPDFReal _ _)
  have heq := lintegral_mul_sub_eq_of_continuous (μ := volume) (ν := multivariateGaussian m₀ C)
    (w := fun _ ↦ 1) measurable_const (by simp) hA.measurable (hcont 0 Γ)
    (multivariateGaussianPDF_ne_top 0 Γ 0) (multivariateGaussianPDF_le_apply_mean hΓ.posSemidef 0)
    (hcont (A.toEuclideanLin m₀) (innovationCov A Γ C)) (by
      intro s hs
      simp only [mul_one]
      rw [← withDensity_apply _ hs, ← multivariateGaussian_eq_withDensity hS, ← hlaw,
        ← multivariateGaussian_eq_withDensity hΓ, ← lintegral_indicator_one hs,
        lintegral_map (measurable_one.indicator hs) (by fun_prop)]) y
  simpa only [one_mul, multivariateGaussianPDF_sub, zero_add] using heq

/-- **Bayes' formula for a linear Gaussian problem.** The prior `N(m₀, C)` weighted by the density
of `N(A u, Γ)` at the data point `y` is the density of `N(A m₀, A C Aᵀ + Γ)` at `y` times the
posterior `N(m₀ + K (y - A m₀), P⁺)`, for every `y`. The noise covariance `Γ` is positive definite
and the prior covariance `C` may be singular. -/
theorem _root_.Matrix.withDensity_multivariateGaussianPDF_linearGaussian (A : Matrix κ ι ℝ)
    (hΓ : Γ.PosDef) (hC : C.PosSemidef) (m₀ : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    (multivariateGaussian m₀ C).withDensity
        (fun u ↦ multivariateGaussianPDF (A.toEuclideanLin u) Γ y) =
      multivariateGaussianPDF (A.toEuclideanLin m₀) (innovationCov A Γ C) y •
        multivariateGaussian (m₀ + (kalmanGain A Γ C).toEuclideanLin (y - A.toEuclideanLin m₀))
          (measurementUpdate A Γ C) := by
  have hw := likelihood_gaussianPotential hΓ.det_pos A.toEuclideanLin y
  simp only [multivariateGaussianPDF_sub, zero_add] at hw
  have hS := hC.posDef_innovationCov hΓ A
  rw [← bayesPosterior_linearGaussian A Γ hΓ C hC m₀ y,
    bayesPosterior_eq_smul_withDensity_of_likelihood_eq (ae_of_all _ hw),
    lintegral_multivariateGaussianPDF_linearGaussian A hΓ hC, smul_smul,
    ENNReal.mul_inv_cancel (multivariateGaussianPDF_pos hS.det_pos _ _).ne'
      (multivariateGaussianPDF_ne_top _ _ _), one_smul]

/-- **Bayes' formula for one real observation.** Let `u ∼ N(m₀, C)`, with `C` positive semidefinite,
possibly singular, and observe `⟪x, u⟫` with independent noise `N(0, v)`, `v ≠ 0`. The prior
weighted by the density of `N(⟪x, u⟫, v)` at `y` is the density of `N(⟪x, m₀⟫, v + x ⬝ C x)` at `y`
times the Gaussian law with mean `m₀ + ((y - ⟪x, m₀⟫) / (v + x ⬝ C x)) C x` and covariance
`C - (C x) (C x)ᵀ / (v + x ⬝ C x)`. -/
theorem _root_.Matrix.PosSemidef.withDensity_gaussianPDF_inner_multivariateGaussian
    (hC : C.PosSemidef) (m₀ x : EuclideanSpace ℝ ι) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    (multivariateGaussian m₀ C).withDensity (fun u ↦ gaussianPDF ⟪x, u⟫ v y) =
      gaussianPDF ⟪x, m₀⟫ (v + (x ⬝ᵥ C *ᵥ x).toNNReal) y •
        multivariateGaussian
          (m₀ + ((y - ⟪x, m₀⟫) / (v + x ⬝ᵥ C *ᵥ x)) • C.toEuclideanLin x)
          (C - (v + x ⬝ᵥ C *ᵥ x)⁻¹ • vecMulVec (C *ᵥ x) (C *ᵥ x)) := by
  have hq : 0 ≤ x ⬝ᵥ C *ᵥ x := by simpa using hC.dotProduct_mulVec_nonneg x.ofLp
  have hΓ : (of fun _ _ ↦ (v : ℝ) : Matrix Unit Unit ℝ).PosDef := by
    rw [← diagonal_unique fun _ : Unit ↦ (v : ℝ)]
    exact PosDef.diagonal fun _ ↦ NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hs : (v : ℝ) + x ⬝ᵥ C *ᵥ x = ((v + (x ⬝ᵥ C *ᵥ x).toNNReal : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ hq]
  have hA (u : EuclideanSpace ℝ ι) :
      (replicateRow Unit x.ofLp).toEuclideanLin u () = ⟪x, u⟫ := by
    simp [toLpLin_apply, mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have h := withDensity_multivariateGaussianPDF_linearGaussian (replicateRow Unit x.ofLp) hΓ hC m₀
    (toLp 2 fun _ ↦ y)
  rw [innovationCov_replicateRow, kalmanGain_replicateRow,
    hC.isHermitian.isSymm.measurementUpdate_replicateRow, hs] at h
  simp only [EuclideanSpace.multivariateGaussianPDF_of_unique, PUnit.default_eq_unit, hA] at h
  rw [h, hs]
  congr 3
  ext i
  have h0 : (toLp 2 fun _ ↦ y : EuclideanSpace ℝ Unit) -
      (replicateRow Unit x.ofLp).toEuclideanLin m₀ = toLp 2 fun _ ↦ y - ⟪x, m₀⟫ := by
    ext
    simp [← hA]
  rw [h0]
  simp [toLpLin_apply, mulVec, dotProduct]
  ring

end TauCeti
