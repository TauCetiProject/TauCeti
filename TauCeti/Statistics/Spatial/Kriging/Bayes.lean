/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Statistics.Spatial.Kriging.Conditional
public import TauCeti.Statistics.Spatial.Kriging.Universal

import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Woodbury
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.RandomField.GaussianField.Basic
import TauCeti.Statistics.Spatial.Kriging.ClosedForm
import TauCeti.Topology.Instances.Matrix

/-!
# Bayesian kriging and its flat-prior limit

Consider a random field `Z(t) = f(t) ⬝ β + ε(t)` with known regressors `f : T → Fin p → ℝ` and a
centred Gaussian residual field `ε`. In universal kriging the trend coefficient `β` is an unknown
constant. Here it is random, with law `N(μ, a²V)`, and independent of `ε`. Then `Z` is again a
Gaussian field, and its law given the observations `𝐳` at finitely many sites is found by Gaussian
conditioning. With `𝐊`, `𝐤`, `k₀` the covariances of `ε`, `𝐅` the design matrix and `f₀ = f(x₀)`,
the covariances of `Z` are

`𝐊ₐ = 𝐊 + a²𝐅V𝐅ᵀ`, `𝐤ₐ = 𝐤 + a²𝐅Vf₀`, `k₀ₐ = k₀ + a²f₀ᵀVf₀`,

and for positive semidefinite `V` and nonsingular `𝐊ₐ`,
`Z(x₀)` given `𝐳` is Gaussian with mean `f₀ᵀμ + 𝐤ₐᵀ𝐊ₐ⁻¹(𝐳 − 𝐅μ)` and variance
`k₀ₐ − 𝐤ₐᵀ𝐊ₐ⁻¹𝐤ₐ`. If `𝐊` and `V` are positive definite and `𝐅` has full column rank,
then as `a → ∞` the prior on `β` becomes flat and these converge to the universal kriging predictor
and its mean squared error.

## Main results

* `ProbabilityTheory.IsGaussianProcess.condDistrib_bayesKriging`: the conditional law for
  nonsingular `𝐊`. Its variant `condDistrib_bayesKriging_of_isUnit_det` requires only nonsingular
  `𝐊ₐ` and both allow positive semidefinite `V`.
* `Matrix.IsSymm.tendsto_bayesKriging`: for symmetric `K` and `V` with `V` and `FᵀK⁻¹F` invertible,
  the two expressions converge to the universal kriging formulas. For covariance data satisfying
  the hypotheses of `TauCeti.isBLUP_universalKriging`, these give the predictor and its mean
  squared error.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, §1.5, (12)–(13), p. 9.
* P. J. Diggle, P. J. Ribeiro, *Model-based Geostatistics*, Springer Series in Statistics,
  Springer, 2007, pp. 137–138.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace TauCeti

section Trend

variable {Ω T ι : Type*} [MeasurableSpace Ω] [Fintype ι] {p : ℕ} {P : Measure Ω}
  {ε : T → Ω → ℝ} {β : Ω → EuclideanSpace ℝ (Fin p)}

variable {μ : Fin p → ℝ}

/-- **Bayesian kriging**, assuming only that the covariance matrix `𝐊ₐ = 𝐊 + a²𝐅V𝐅ᵀ` of the
observations is nonsingular: for a centred Gaussian field `ε` and an independent trend coefficient
`β ∼ N(μ, a²V)`, the conditional law of `f(x₀)ᵀβ + ε(x₀)` given the observations is Gaussian with
mean `f(x₀)ᵀμ + 𝐤ₐᵀ𝐊ₐ⁻¹(𝐳 − 𝐅μ)` and variance `k₀ₐ − 𝐤ₐᵀ𝐊ₐ⁻¹𝐤ₐ`, where `𝐤ₐ = 𝐤 + a²𝐅Vf(x₀)` and
`k₀ₐ = k₀ + a²f(x₀)ᵀVf(x₀)`. -/
theorem _root_.ProbabilityTheory.IsGaussianProcess.condDistrib_bayesKriging_of_isUnit_det
    [IsFiniteMeasure P] [DecidableEq ι]
    (hε : IsGaussianProcess ε P) (hc : ∀ t, P[ε t] = 0) (f : T → Fin p → ℝ) (x : ι → T) (x₀ : T)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef) (a : ℝ)
    (hβ : HasLaw β (multivariateGaussian (WithLp.toLp 2 μ) (a ^ 2 • V)) P)
    (hind : IndepFun β (fun ω t ↦ ε t ω) P)
    (hK : IsUnit (obsCov P ε x + a ^ 2 • (designMatrix f x * V * (designMatrix f x)ᵀ)).det) :
    let K := obsCov P ε x
    let F := designMatrix f x
    let k := crossCov P ε x x₀
    let Ka := K + a ^ 2 • (F * V * Fᵀ)
    let ka := k + a ^ 2 • (F *ᵥ (V *ᵥ f x₀))
    let k0a := Var[ε x₀; P] + a ^ 2 * (f x₀ ⬝ᵥ (V *ᵥ f x₀))
    let obs : Ω → ι → ℝ := fun ω i ↦ f (x i) ⬝ᵥ WithLp.ofLp (β ω) + ε (x i) ω
    condDistrib (fun ω ↦ f x₀ ⬝ᵥ WithLp.ofLp (β ω) + ε x₀ ω) obs P =ᵐ[P.map obs]
      fun z ↦ gaussianReal (f x₀ ⬝ᵥ μ + ka ⬝ᵥ (Ka⁻¹ *ᵥ (z - F *ᵥ μ)))
        (k0a - ka ⬝ᵥ (Ka⁻¹ *ᵥ ka)).toNNReal := by
  intro K F k Ka ka k0a _
  have hW : (a ^ 2 • V).PosSemidef := hV.smul (sq_nonneg a)
  let Z : T → Ω → ℝ := fun t ω ↦ f t ⬝ᵥ WithLp.ofLp (β ω) + ε t ω
  have hZ : IsGaussianProcess Z P :=
    hε.dotProduct_add hβ.hasGaussianLaw hind f
  have hF (u : Fin p → ℝ) (i : ι) : (F *ᵥ u) i = f (x i) ⬝ᵥ u :=
    congrFun (designMatrix_mulVec f x u) i
  have hL := hε.isSecondOrderField.memLp
  have hI (t : T) : IndepFun β (ε t) P :=
    hind.comp (ψ := fun e : T → ℝ ↦ e t) measurable_id (by fun_prop)
  have hcov (s t : T) : cov[Z s, Z t; P] = cov[ε s, ε t; P] + a ^ 2 * (f s ⬝ᵥ (V *ᵥ f t)) := by
    rw [(hL s).covariance_dotProduct_add_dotProduct_add (hL t) hβ.hasGaussianLaw.memLp_two
      (hI s) (hI t), hβ.map_eq, Probability.covMatrix_multivariateGaussian _ hW,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hKa : obsCov P Z x = Ka := by
    ext i j
    have hFx (i : ι) : F i = f (x i) := funext fun j ↦ designMatrix_apply f x i j
    rw [obsCov_apply, hcov]
    simp only [Ka, K, Matrix.add_apply, Matrix.smul_apply, mul_mul_apply, transpose_transpose, hFx,
      obsCov_apply, smul_eq_mul]
  have hka : crossCov P Z x x₀ = ka := by
    ext i
    rw [crossCov_apply, hcov]
    simp only [ka, k, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF, crossCov_apply]
  have hk0 : Var[Z x₀; P] = k0a := by
    rw [← covariance_self (hZ.isSecondOrderField.memLp x₀).aestronglyMeasurable.aemeasurable, hcov,
      covariance_self (hL x₀).aestronglyMeasurable.aemeasurable]
  have hm (t : T) : P[Z t] = f t ⬝ᵥ μ := by
    rw [((hL t).integrable one_le_two).integral_dotProduct_add hβ.hasGaussianLaw.integrable,
      Probability.integral_of_hasLaw_multivariateGaussian hβ, WithLp.ofLp_toLp, hc, add_zero]
  have hm' : (fun i ↦ P[Z (x i)]) = F *ᵥ μ := funext fun i ↦ (hm _).trans (hF μ i).symm
  have h := condDistrib_eq_simpleKriging x x₀ hZ (by rwa [hKa])
  simp only [hKa, hka, hk0, hm', hm x₀] at h
  exact h

/-- **Bayesian kriging**: for a centred Gaussian field `ε` with nonsingular covariance matrix `𝐊` at
the sites and an independent trend coefficient `β ∼ N(μ, a²V)`, the conditional law of
`f(x₀)ᵀβ + ε(x₀)` given the observations is Gaussian with mean `f(x₀)ᵀμ + 𝐤ₐᵀ𝐊ₐ⁻¹(𝐳 − 𝐅μ)` and
variance `k₀ₐ − 𝐤ₐᵀ𝐊ₐ⁻¹𝐤ₐ`, where `𝐊ₐ = 𝐊 + a²𝐅V𝐅ᵀ`, `𝐤ₐ = 𝐤 + a²𝐅Vf(x₀)` and
`k₀ₐ = k₀ + a²f(x₀)ᵀVf(x₀)`. -/
theorem _root_.ProbabilityTheory.IsGaussianProcess.condDistrib_bayesKriging
    [IsFiniteMeasure P] [DecidableEq ι]
    (hε : IsGaussianProcess ε P) (hc : ∀ t, P[ε t] = 0) (f : T → Fin p → ℝ) (x : ι → T) (x₀ : T)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef) (a : ℝ)
    (hβ : HasLaw β (multivariateGaussian (WithLp.toLp 2 μ) (a ^ 2 • V)) P)
    (hind : IndepFun β (fun ω t ↦ ε t ω) P)
    (hK : IsUnit (obsCov P ε x).det) :
    let K := obsCov P ε x
    let F := designMatrix f x
    let k := crossCov P ε x x₀
    let Ka := K + a ^ 2 • (F * V * Fᵀ)
    let ka := k + a ^ 2 • (F *ᵥ (V *ᵥ f x₀))
    let k0a := Var[ε x₀; P] + a ^ 2 * (f x₀ ⬝ᵥ (V *ᵥ f x₀))
    let obs : Ω → ι → ℝ := fun ω i ↦ f (x i) ⬝ᵥ WithLp.ofLp (β ω) + ε (x i) ω
    condDistrib (fun ω ↦ f x₀ ⬝ᵥ WithLp.ofLp (β ω) + ε x₀ ω) obs P =ᵐ[P.map obs]
      fun z ↦ gaussianReal (f x₀ ⬝ᵥ μ + ka ⬝ᵥ (Ka⁻¹ *ᵥ (z - F *ᵥ μ)))
        (k0a - ka ⬝ᵥ (Ka⁻¹ *ᵥ ka)).toNNReal := by
  have hs := hε.isSecondOrderField
  have hFV := (hV.mul_mul_conjTranspose_same (designMatrix f x)).smul (sq_nonneg a)
  rw [conjTranspose_eq_transpose_of_trivial] at hFV
  exact hε.condDistrib_bayesKriging_of_isUnit_det hc f x x₀ hV a hβ hind
    ((posDef_obsCov_of_isUnit_det hs x hK).add_posSemidef hFV).det_pos.ne'.isUnit

end Trend

section Limit

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- For `a ≠ 0`, the Bayesian weight and variance formulas reduce to the universal kriging formulas
with `(a²V)⁻¹ + FᵀK⁻¹F` in place of `FᵀK⁻¹F`. -/
private theorem bayesKriging_eq {K : Matrix ι ι ℝ} (hK : K.IsSymm) (hKu : IsUnit K.det)
    {F : Matrix ι κ ℝ} {V : Matrix κ κ ℝ} (hV : V.IsSymm) (hVu : IsUnit V.det) {a : ℝ}
    (ha : a ≠ 0) (hS : IsUnit ((a ^ 2 • V)⁻¹ + Fᵀ * K⁻¹ * F).det) (k : ι → ℝ) (k₀ : ℝ)
    (f₀ : κ → ℝ) :
    let Ka := K + a ^ 2 • (F * V * Fᵀ)
    let ka := k + a ^ 2 • (F *ᵥ (V *ᵥ f₀))
    let S := (a ^ 2 • V)⁻¹ + Fᵀ * K⁻¹ * F
    let g := f₀ - Fᵀ *ᵥ (K⁻¹ *ᵥ k)
    Ka⁻¹ *ᵥ ka = K⁻¹ *ᵥ k + K⁻¹ *ᵥ (F *ᵥ (S⁻¹ *ᵥ g)) ∧
      k₀ + a ^ 2 * (f₀ ⬝ᵥ (V *ᵥ f₀)) - ka ⬝ᵥ (Ka⁻¹ *ᵥ ka) =
        k₀ - k ⬝ᵥ (K⁻¹ *ᵥ k) + g ⬝ᵥ (S⁻¹ *ᵥ g) := by
  intro Ka ka S g
  have hC : IsUnit (a ^ 2 • V).det := by
    rw [det_smul]; exact ((isUnit_iff_ne_zero.2 (pow_ne_zero 2 ha)).pow _).mul hVu
  have hKa : Ka = K + F * (a ^ 2 • V) * Fᵀ := by
    simp only [Ka, Matrix.mul_smul, Matrix.smul_mul]
  have hka : ka = k + F *ᵥ ((a ^ 2 • V) *ᵥ f₀) := by
    simp only [ka, smul_mulVec, mulVec_smul]
  refine ⟨by rw [hKa, hka, hKu.inv_add_mul_mul_mulVec_add hC hS], ?_⟩
  have h := hK.dotProduct_mulVec_sub_dotProduct_inv_add_mul_mul (hV.smul _) hKu hC hS k f₀
  rw [← hKa, ← hka, smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  linear_combination h

/-- **The flat-prior limit of Bayesian kriging**. As `a → ∞`, the mean and variance formulas
converge at every data vector `z` to `w ⬝ z` and `k₀ − kᵀK⁻¹k + gᵀ(FᵀK⁻¹F)⁻¹g`, respectively,
where `g = f₀ − FᵀK⁻¹k` and `w = K⁻¹k + K⁻¹F(FᵀK⁻¹F)⁻¹g`. The limits are independent of `μ` and
`V`. For covariance data satisfying the hypotheses of `TauCeti.isBLUP_universalKriging`, they
give the universal kriging predictor and its mean squared error.

The matrix `FᵀK⁻¹F` is invertible if `K` is positive definite and `F` has full column rank
(`Matrix.PosDef.isUnit_det_transpose_mul_inv_mul`). -/
theorem _root_.Matrix.IsSymm.tendsto_bayesKriging
    {K : Matrix ι ι ℝ} (hK : K.IsSymm) {F : Matrix ι κ ℝ}
    (hF : IsUnit (Fᵀ * K⁻¹ * F).det) {V : Matrix κ κ ℝ} (hV : V.IsSymm) (hVu : IsUnit V.det)
    (k : ι → ℝ) (k₀ : ℝ) (f₀ μ : κ → ℝ) (z : ι → ℝ) :
    let Ka : ℝ → Matrix ι ι ℝ := fun a ↦ K + a ^ 2 • (F * V * Fᵀ)
    let ka : ℝ → ι → ℝ := fun a ↦ k + a ^ 2 • (F *ᵥ (V *ᵥ f₀))
    let k0a : ℝ → ℝ := fun a ↦ k₀ + a ^ 2 * (f₀ ⬝ᵥ (V *ᵥ f₀))
    let g := f₀ - Fᵀ *ᵥ (K⁻¹ *ᵥ k)
    let w := K⁻¹ *ᵥ k + K⁻¹ *ᵥ (F *ᵥ ((Fᵀ * K⁻¹ * F)⁻¹ *ᵥ g))
    Tendsto (fun a ↦ f₀ ⬝ᵥ μ + ka a ⬝ᵥ ((Ka a)⁻¹ *ᵥ (z - F *ᵥ μ))) atTop (𝓝 (w ⬝ᵥ z)) ∧
      Tendsto (fun a ↦ k0a a - ka a ⬝ᵥ ((Ka a)⁻¹ *ᵥ ka a)) atTop
        (𝓝 (k₀ - k ⬝ᵥ (K⁻¹ *ᵥ k) + g ⬝ᵥ ((Fᵀ * K⁻¹ * F)⁻¹ *ᵥ g))) := by
  intro Ka ka k0a g w
  by_cases hKu : IsUnit K.det
  swap
  · -- For singular `K` the junk value `K⁻¹ = 0` forces the trend space to be zero.
    have hK0 : K⁻¹ = 0 := nonsing_inv_apply_not_isUnit _ hKu
    have hκ : IsEmpty κ := by
      by_contra h
      rw [not_isEmpty_iff] at h
      simp [hK0] at hF
    have hKa (a : ℝ) : Ka a = K := by ext; simp [Ka, Matrix.mul_apply]
    simp [hKa, hK0, w, k0a, dotProduct]
  set M := Fᵀ * K⁻¹ * F
  set S : ℝ → Matrix κ κ ℝ := fun a ↦ (a ^ 2 • V)⁻¹ + M
  have hSM : Tendsto S atTop (𝓝 M) := by
    simpa only [S, Function.comp_apply, zero_add] using
      (V.tendsto_inv_smul.comp (tendsto_pow_atTop two_ne_zero)).add_const M
  have hSi : Tendsto (fun a ↦ (S a)⁻¹ *ᵥ g) atTop (𝓝 (M⁻¹ *ᵥ g)) :=
    ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp
      ((continuousAt_id.matrix_inv hF.ne_zero).tendsto.comp hSM)
  have hform : ∀ᶠ a in atTop,
      (Ka a)⁻¹ *ᵥ ka a = K⁻¹ *ᵥ k + K⁻¹ *ᵥ (F *ᵥ ((S a)⁻¹ *ᵥ g)) ∧
      k0a a - ka a ⬝ᵥ ((Ka a)⁻¹ *ᵥ ka a) = k₀ - k ⬝ᵥ (K⁻¹ *ᵥ k) + g ⬝ᵥ ((S a)⁻¹ *ᵥ g) := by
    filter_upwards [((continuous_id.matrix_det.tendsto M).comp hSM).eventually_ne hF.ne_zero,
      eventually_ne_atTop 0] with a ha ha0
    exact bayesKriging_eq hK hKu hV hVu ha0 (isUnit_iff_ne_zero.2 ha) k k₀ f₀
  have hlim : Tendsto (fun a ↦ K⁻¹ *ᵥ k + K⁻¹ *ᵥ (F *ᵥ ((S a)⁻¹ *ᵥ g))) atTop (𝓝 w) :=
    (((continuous_const.matrix_mulVec
      (continuous_const.matrix_mulVec continuous_id)).tendsto _).comp hSi).const_add _
  constructor
  · -- The limiting weights are unbiased, so the prior mean `μ` drops out.
    have h0 : w ⬝ᵥ z = f₀ ⬝ᵥ μ + w ⬝ᵥ (z - F *ᵥ μ) :=
      F.dotProduct_eq_of_transpose_mulVec_eq (hF.transpose_mulVec_universalKriging k f₀) μ z
    rw [h0]
    refine Tendsto.congr' ?_ (((continuous_id.dotProduct continuous_const).tendsto w |>.comp
      hlim).const_add _)
    filter_upwards [hform] with a ⟨h1, _⟩
    have h3 : (Ka a)⁻¹.IsSymm :=
      (hK.add ((hV.mul_mul_transpose F).smul _)).inv
    simp only [Function.comp_apply, id_eq]
    rw [← h1, h3.dotProduct_mulVec_comm, dotProduct_comm (z - F *ᵥ μ)]
  · refine Tendsto.congr' (hform.mono fun a h ↦ h.2.symm) ?_
    exact (((continuous_const.dotProduct continuous_id).tendsto _).comp hSi).const_add _

end Limit

end TauCeti
