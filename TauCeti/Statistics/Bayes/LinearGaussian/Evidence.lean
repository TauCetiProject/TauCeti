/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.LinearAlgebra.Matrix.Control.Riccati
public import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.MeasureTheory.Group.Convolution.Translation
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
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
the posterior covariance is the rank-one update `C - (C x) (C x)ᵀ / (v + x ⬝ C x)`.

## Main results

* `TauCeti.lintegral_multivariateGaussianPDF_linearGaussian`: the average of the density of
  `N(A u, Γ)` at `y` over the prior is the density of `N(A m₀, A C Aᵀ + Γ)` at `y`.
* `TauCeti.withDensity_multivariateGaussianPDF_linearGaussian`: the prior weighted by the density of
  the observation is the evidence times the posterior.
* `TauCeti.withDensity_gaussianPDF_inner_multivariateGaussian`: the case of one real observation.
* `Matrix.PosSemidef.sub_inv_smul_vecMulVec_mulVec`: the posterior covariance after one real
  observation is positive semidefinite.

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

/-- The density of `N(A u, Γ)` at `y` is a constant times `exp (-Φ(u; y))`, with `Φ` the Gaussian
potential. -/
private theorem multivariateGaussianPDFReal_eq_mul_exp_gaussianPotential (Γ : Matrix κ κ ℝ)
    (A : Matrix κ ι ℝ) (u : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    multivariateGaussianPDFReal (A.toEuclideanLin u) Γ y =
      multivariateGaussianPDFReal 0 Γ 0 *
        Real.exp (-gaussianPotential Γ A.toEuclideanLin u y) := by
  simp [multivariateGaussianPDFReal_def, gaussianPotential_def, neg_div]

/-- The average over `u` of the density of `N(A u, Γ)` at `y` is continuous in `y`. -/
private theorem continuous_lintegral_multivariateGaussianPDF (A : Matrix κ ι ℝ) (hΓ : Γ.PosDef)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    Continuous fun y ↦ ∫⁻ u, multivariateGaussianPDF (A.toEuclideanLin u) Γ y ∂μ := by
  have hA : Continuous A.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  have hΓ' : Continuous (Γ⁻¹).toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  -- The density is bounded by its value at the mean, uniformly in `u` and `y`.
  have hle (y : EuclideanSpace ℝ κ) (u : EuclideanSpace ℝ ι) :
      ‖multivariateGaussianPDFReal (A.toEuclideanLin u) Γ y‖ ≤
        multivariateGaussianPDFReal 0 Γ 0 := by
    rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _),
      multivariateGaussianPDFReal_eq_mul_exp_gaussianPotential]
    exact mul_le_of_le_one_right (multivariateGaussianPDFReal_nonneg _ _ _)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (gaussianPotential_nonneg _ u y hΓ.posSemidef)))
  have hmeas (y : EuclideanSpace ℝ κ) : AEStronglyMeasurable
      (fun u ↦ multivariateGaussianPDFReal (A.toEuclideanLin u) Γ y) μ := by
    simp only [multivariateGaussianPDFReal_eq_mul_exp_gaussianPotential, gaussianPotential_def]
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have hreal (y : EuclideanSpace ℝ κ) :
      ∫⁻ u, multivariateGaussianPDF (A.toEuclideanLin u) Γ y ∂μ =
        ENNReal.ofReal (∫ u, multivariateGaussianPDFReal (A.toEuclideanLin u) Γ y ∂μ) := by
    simp only [multivariateGaussianPDF_def]
    exact (ofReal_integral_eq_lintegral_ofReal (.of_bound (hmeas y) _ (.of_forall (hle y)))
      (.of_forall fun u ↦ multivariateGaussianPDFReal_nonneg _ _ _)).symm
  simp only [hreal]
  exact ENNReal.continuous_ofReal.comp (continuous_of_dominated hmeas
    (fun y ↦ .of_forall (hle y)) (integrable_const _) (.of_forall fun u ↦ by fun_prop))

/-- **The evidence of a linear Gaussian problem.** Averaging the density of `N(A u, Γ)` at `y` over
the prior `u ∼ N(m₀, C)` gives the density of `N(A m₀, A C Aᵀ + Γ)` at `y`, for every `y`. The noise
covariance `Γ` is positive definite and the prior covariance `C` may be singular. -/
theorem lintegral_multivariateGaussianPDF_linearGaussian (A : Matrix κ ι ℝ) (hΓ : Γ.PosDef)
    (hC : C.PosSemidef) (m₀ : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ∫⁻ u, multivariateGaussianPDF (A.toEuclideanLin u) Γ y ∂multivariateGaussian m₀ C =
      multivariateGaussianPDF (A.toEuclideanLin m₀) (innovationCov A Γ C) y := by
  have hA : Continuous A.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  have hΓ' : Continuous (Γ⁻¹).toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  have hS : (innovationCov A Γ C).PosDef := hC.posDef_innovationCov hΓ A
  have hm : AEMeasurable (Function.uncurry fun u y ↦
      multivariateGaussianPDF (A.toEuclideanLin u) Γ y)
      ((multivariateGaussian m₀ C).prod volume) := by
    simp only [Function.uncurry_def, multivariateGaussianPDF_def,
      multivariateGaussianPDFReal_eq_mul_exp_gaussianPotential, gaussianPotential_def]
    fun_prop
  -- Both sides are densities of the law of `A u + η`.
  have hlaw : volume.withDensity (fun z ↦ ∫⁻ u, multivariateGaussianPDF (A.toEuclideanLin u) Γ z
        ∂multivariateGaussian m₀ C) =
      volume.withDensity (multivariateGaussianPDF (A.toEuclideanLin m₀) (innovationCov A Γ C)) := by
    have hbind := Measure.bind_map_add_eq_conv (multivariateGaussian m₀ C)
      (multivariateGaussian 0 Γ) hA.measurable
    have hmap := map_affine_multivariateGaussian m₀ hC A 0
    simp only [add_zero] at hmap
    simp only [map_const_add_multivariateGaussian, add_zero, hmap] at hbind
    rw [multivariateGaussian_conv_multivariateGaussian _ _
        (by simpa using hC.mul_mul_conjTranspose_same A) hΓ.posSemidef,
      add_zero, ← innovationCov_def] at hbind
    simp only [multivariateGaussian_eq_withDensity hΓ, multivariateGaussian_eq_withDensity hS]
      at hbind
    rw [← hbind, Measure.bind_withDensity _ _ hm]
  -- They are continuous, so they agree at every point.
  have hcont := continuous_lintegral_multivariateGaussianPDF A hΓ (multivariateGaussian m₀ C)
  have hcont' : Continuous
      (multivariateGaussianPDF (A.toEuclideanLin m₀) (innovationCov A Γ C)) := by
    rw [multivariateGaussianPDF_def]
    exact ENNReal.continuous_ofReal.comp (continuous_multivariateGaussianPDFReal _ _)
  refine congrFun (Measure.eq_of_ae_eq ((withDensity_eq_iff hcont.aemeasurable
    hcont'.aemeasurable ?_).1 hlaw) hcont hcont') y
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hlaw,
    ← multivariateGaussian_eq_withDensity hS]
  exact measure_ne_top _ _

/-- **Bayes' formula for a linear Gaussian problem.** The prior `N(m₀, C)` weighted by the density
of `N(A u, Γ)` at the data point `y` is the density of `N(A m₀, A C Aᵀ + Γ)` at `y` times the
posterior `N(m₀ + K (y - A m₀), P⁺)`, for every `y`. The noise covariance `Γ` is positive definite
and the prior covariance `C` may be singular. -/
theorem withDensity_multivariateGaussianPDF_linearGaussian (A : Matrix κ ι ℝ) (hΓ : Γ.PosDef)
    (hC : C.PosSemidef) (m₀ : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    (multivariateGaussian m₀ C).withDensity
        (fun u ↦ multivariateGaussianPDF (A.toEuclideanLin u) Γ y) =
      multivariateGaussianPDF (A.toEuclideanLin m₀) (innovationCov A Γ C) y •
        multivariateGaussian (m₀ + (kalmanGain A Γ C).toEuclideanLin (y - A.toEuclideanLin m₀))
          (measurementUpdate A Γ C) := by
  set Φ := gaussianPotential Γ A.toEuclideanLin
  have hm : Measurable (likelihood Φ y) := measurable_likelihood
    (continuous_gaussianPotential Γ (LinearMap.continuous_of_finiteDimensional _) y).measurable
  have hdens (u : EuclideanSpace ℝ ι) : multivariateGaussianPDF (A.toEuclideanLin u) Γ y =
      ENNReal.ofReal (multivariateGaussianPDFReal 0 Γ 0) * likelihood Φ y u := by
    simp only [multivariateGaussianPDF_def]
    rw [multivariateGaussianPDFReal_eq_mul_exp_gaussianPotential,
      ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _), likelihood_def]
  have hZ : evidence (multivariateGaussian m₀ C) Φ y ≠ 0 :=
    (evidence_pos (IsProbabilityMeasure.ne_zero _) (continuous_gaussianPotential Γ
      (LinearMap.continuous_of_finiteDimensional _) y).measurable).ne'
  have hpost := bayesPosterior_linearGaussian A Γ hΓ C hC m₀ y
  have hZ' : evidence (multivariateGaussian m₀ C) Φ y ≠ ∞ := fun h ↦ by
    rw [bayesPosterior_eq_zero h] at hpost
    exact IsProbabilityMeasure.ne_zero _ hpost.symm
  have hwd : (multivariateGaussian m₀ C).withDensity (likelihood Φ y) =
      evidence (multivariateGaussian m₀ C) Φ y •
        multivariateGaussian (m₀ + (kalmanGain A Γ C).toEuclideanLin (y - A.toEuclideanLin m₀))
          (measurementUpdate A Γ C) := by
    rw [← hpost, bayesPosterior_def, smul_smul, ENNReal.mul_inv_cancel hZ hZ', one_smul]
  rw [← lintegral_multivariateGaussianPDF_linearGaussian A hΓ hC, lintegral_congr hdens,
    lintegral_const_mul _ hm, ← evidence_def, ← smul_smul, ← hwd, ← withDensity_smul _ hm]
  exact congrArg _ (funext hdens)

private theorem of_const_unit_eq_diagonal (v : ℝ) :
    (of fun _ _ ↦ v : Matrix Unit Unit ℝ) = diagonal fun _ ↦ v := by
  ext
  simp

/-- Over a one-point index type the multivariate Gaussian density is the real one. -/
private theorem multivariateGaussianPDF_unit {v : ℝ≥0} (m y : EuclideanSpace ℝ Unit) :
    multivariateGaussianPDF m (of fun _ _ ↦ (v : ℝ)) y = gaussianPDF (m ()) v (y ()) := by
  have hdet : (of fun _ _ ↦ (v : ℝ) : Matrix Unit Unit ℝ).det = v := by simp
  rw [multivariateGaussianPDF_def, gaussianPDF_def]
  simp only
  rw [multivariateGaussianPDFReal_def, gaussianPDFReal_def]
  simp only [hdet]
  congr 2
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), Real.mul_rpow (by positivity)
      v.coe_nonneg]
    norm_num
  · simp [PiLp.inner_apply, toLpLin_apply]
    ring

omit [DecidableEq ι] in
/-- One step of the Kalman filter for a single real observation `⟪x, u⟫` with noise variance `v`:
the innovation covariance, the gain and the updated covariance, with `s = v + x ⬝ C x`. -/
private theorem kalman_replicateRow (hC : C.PosSemidef) (x : ι → ℝ) (v : ℝ) :
    innovationCov (replicateRow Unit x) (of fun _ _ ↦ v) C =
        of (fun _ _ ↦ v + x ⬝ᵥ C *ᵥ x) ∧
      kalmanGain (replicateRow Unit x) (of fun _ _ ↦ v) C =
        replicateCol Unit ((v + x ⬝ᵥ C *ᵥ x)⁻¹ • C *ᵥ x) ∧
      measurementUpdate (replicateRow Unit x) (of fun _ _ ↦ v) C =
        C - (v + x ⬝ᵥ C *ᵥ x)⁻¹ • vecMulVec (C *ᵥ x) (C *ᵥ x) := by
  have hCA : C * (replicateRow Unit x)ᵀ = replicateCol Unit (C *ᵥ x) := by
    ext i j
    simp [Matrix.mul_apply, mulVec, dotProduct]
  have hAC : replicateRow Unit x * C = replicateRow Unit (C *ᵥ x) := by
    have := congrArg transpose hCA
    rwa [transpose_mul, transpose_transpose, hC.isHermitian.isSymm.eq] at this
  have hS : innovationCov (replicateRow Unit x) (of fun _ _ ↦ v) C =
      of fun _ _ ↦ v + x ⬝ᵥ C *ᵥ x := by
    ext i j
    rw [innovationCov_def, Matrix.mul_assoc, hCA]
    simp [Matrix.mul_apply, dotProduct, add_comm]
  have hK : kalmanGain (replicateRow Unit x) (of fun _ _ ↦ v) C =
      replicateCol Unit ((v + x ⬝ᵥ C *ᵥ x)⁻¹ • C *ᵥ x) := by
    ext i j
    rw [kalmanGain_def, hCA, hS]
    simp [Matrix.mul_apply, mul_comm]
  refine ⟨hS, hK, ?_⟩
  ext i j
  rw [measurementUpdate_def, Matrix.mul_assoc, hAC, hK]
  simp [Matrix.mul_apply, vecMulVec_apply]

omit [DecidableEq ι] in
/-- The posterior covariance `C - (C x) (C x)ᵀ / (v + x ⬝ C x)` after one real observation with
noise variance `v ≥ 0` is positive semidefinite. -/
theorem _root_.Matrix.PosSemidef.sub_inv_smul_vecMulVec_mulVec (hC : C.PosSemidef) (x : ι → ℝ)
    {v : ℝ} (hv : 0 ≤ v) :
    (C - (v + x ⬝ᵥ C *ᵥ x)⁻¹ • vecMulVec (C *ᵥ x) (C *ᵥ x)).PosSemidef := by
  have hΓ : (of fun _ _ ↦ v : Matrix Unit Unit ℝ).PosSemidef := by
    rw [of_const_unit_eq_diagonal]
    exact PosSemidef.diagonal fun _ ↦ hv
  rw [← (kalman_replicateRow hC x v).2.2]
  exact hC.measurementUpdate hΓ _

/-- **Bayes' formula for one real observation.** Let `u ∼ N(m₀, C)`, with `C` positive semidefinite,
possibly singular, and observe `⟪x, u⟫` with independent noise `N(0, v)`, `v ≠ 0`. The prior
weighted by the density of `N(⟪x, u⟫, v)` at `y` is the density of `N(⟪x, m₀⟫, v + x ⬝ C x)` at `y`
times the Gaussian law with mean `m₀ + ((y - ⟪x, m₀⟫) / (v + x ⬝ C x)) C x` and covariance
`C - (C x) (C x)ᵀ / (v + x ⬝ C x)`. -/
theorem withDensity_gaussianPDF_inner_multivariateGaussian (hC : C.PosSemidef)
    (m₀ x : EuclideanSpace ℝ ι) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    (multivariateGaussian m₀ C).withDensity (fun u ↦ gaussianPDF ⟪x, u⟫ v y) =
      gaussianPDF ⟪x, m₀⟫ (v + (x ⬝ᵥ C *ᵥ x).toNNReal) y •
        multivariateGaussian
          (m₀ + ((y - ⟪x, m₀⟫) / (v + x ⬝ᵥ C *ᵥ x)) • C.toEuclideanLin x)
          (C - (v + x ⬝ᵥ C *ᵥ x)⁻¹ • vecMulVec (C *ᵥ x) (C *ᵥ x)) := by
  have hq : 0 ≤ x ⬝ᵥ C *ᵥ x := by simpa using hC.dotProduct_mulVec_nonneg x.ofLp
  have hΓ : (of fun _ _ ↦ (v : ℝ) : Matrix Unit Unit ℝ).PosDef := by
    rw [of_const_unit_eq_diagonal]
    exact PosDef.diagonal fun _ ↦ NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  obtain ⟨hS, hK, hP⟩ := kalman_replicateRow hC x.ofLp (v : ℝ)
  have hs : (v : ℝ) + x ⬝ᵥ C *ᵥ x = ((v + (x ⬝ᵥ C *ᵥ x).toNNReal : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ hq]
  have hA (u : EuclideanSpace ℝ ι) :
      (replicateRow Unit x.ofLp).toEuclideanLin u () = ⟪x, u⟫ := by
    simp [toLpLin_apply, mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have h := withDensity_multivariateGaussianPDF_linearGaussian (replicateRow Unit x.ofLp) hΓ hC m₀
    (toLp 2 fun _ ↦ y)
  rw [hS, hK, hP, hs] at h
  simp only [multivariateGaussianPDF_unit, hA] at h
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
