/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Statistics.Spatial.Kriging.Conditional
public import TauCeti.Statistics.Spatial.Kriging.Universal

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Woodbury
import TauCeti.Probability.Distributions.Gaussian.Multivariate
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

and `Z(x₀)` given `𝐳` is Gaussian with mean `f₀ᵀμ + 𝐤ₐᵀ𝐊ₐ⁻¹(𝐳 − 𝐅μ)` and variance
`k₀ₐ − 𝐤ₐᵀ𝐊ₐ⁻¹𝐤ₐ`. As `a → ∞` the prior on `β` becomes flat, and these converge to the universal
kriging predictor and its mean squared error.

## Main results

* `ProbabilityTheory.IsGaussianProcess.dotProduct_add`: a Gaussian process with an independent
  Gaussian linear trend is a Gaussian process.
* `TauCeti.integral_dotProduct_add`, `TauCeti.covariance_dotProduct_add_dotProduct_add`: means and
  covariances of random variables with such a trend.
* `TauCeti.condDistrib_bayesKriging`: the conditional law of `Z(x₀)` given the observations, for
  nonsingular `𝐊`; `TauCeti.condDistrib_bayesKriging_of_isUnit_det` assumes only that `𝐊ₐ` is
  nonsingular.
* `TauCeti.tendsto_bayesKriging`: the limits of the predictive mean and variance as `a → ∞`. They
  are the predictor and the mean squared error of `TauCeti.isBLUP_universalKriging`.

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

/-- A Gaussian process plus an independent Gaussian linear trend `f(t) ⬝ β` is a Gaussian
process. -/
theorem _root_.ProbabilityTheory.IsGaussianProcess.dotProduct_add
    (hε : IsGaussianProcess ε P) (hβ : HasGaussianLaw β P)
    (hind : IndepFun β (fun ω t ↦ ε t ω) P) (f : T → Fin p → ℝ) :
    IsGaussianProcess (fun t ω ↦ f t ⬝ᵥ WithLp.ofLp (β ω) + ε t ω) P where
  hasGaussianLaw I := by
    have hI : IndepFun β (fun ω (i : I) ↦ ε i ω) P :=
      hind.comp (φ := id) (ψ := fun (e : T → ℝ) (i : I) ↦ e i) measurable_id (by fun_prop)
    have h : HasGaussianLaw (fun ω ↦ (β ω, fun i : I ↦ ε i ω)) P :=
      hI.hasGaussianLaw hβ (hε.hasGaussianLaw I)
    refine (h.map_fun (ContinuousLinearMap.pi fun i : I ↦
      (innerSL ℝ (WithLp.toLp 2 (f i))).comp (.fst ℝ _ _) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).comp
          (.snd ℝ _ _))).congr (.of_forall fun ω ↦ ?_)
    ext i
    simp [PiLp.inner_apply, dotProduct, mul_comm, Finset.restrict]

variable {μ : Fin p → ℝ} {W : Matrix (Fin p) (Fin p) ℝ}

/-- If `β ∼ N(μ, W)` is independent of `X` and of `Y`, and these are square integrable, then
`Cov(u ⬝ β + X, v ⬝ β + Y) = Cov(X, Y) + uᵀ W v`. -/
theorem covariance_dotProduct_add_dotProduct_add {X Y : Ω → ℝ} (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) (hβ : HasLaw β (multivariateGaussian (WithLp.toLp 2 μ) W) P)
    (hW : W.PosSemidef) (hβX : IndepFun β X P) (hβY : IndepFun β Y P) (u v : Fin p → ℝ) :
    cov[fun ω ↦ u ⬝ᵥ WithLp.ofLp (β ω) + X ω, fun ω ↦ v ⬝ᵥ WithLp.ofLp (β ω) + Y ω; P] =
      cov[X, Y; P] + u ⬝ᵥ (W *ᵥ v) := by
  have hβG : HasGaussianLaw β P := hβ.hasGaussianLaw
  have := hβG.isProbabilityMeasure
  have hD (u : Fin p → ℝ) : MemLp (fun ω ↦ u ⬝ᵥ WithLp.ofLp (β ω)) 2 P := by
    refine HasGaussianLaw.memLp_two ((hβG.map_fun (innerSL ℝ (WithLp.toLp 2 u))).congr
      (.of_forall fun ω ↦ ?_))
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hDE {X : Ω → ℝ} (hX : MemLp X 2 P) (h : IndepFun β X P) (u : Fin p → ℝ) :
      cov[fun ω ↦ u ⬝ᵥ WithLp.ofLp (β ω), X; P] = 0 :=
    (h.comp (φ := fun b ↦ u ⬝ᵥ WithLp.ofLp b) (by fun_prop)
      measurable_id).covariance_eq_zero (hD u) hX
  have hDD : cov[fun ω ↦ u ⬝ᵥ WithLp.ofLp (β ω), fun ω ↦ v ⬝ᵥ WithLp.ofLp (β ω); P] =
      u ⬝ᵥ (W *ᵥ v) := by
    have h := hβ.covariance_inner_multivariateGaussian hW (WithLp.toLp 2 u) (WithLp.toLp 2 v)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h
  -- Write the two variables as sums of functions, for bilinearity.
  change cov[(fun ω ↦ u ⬝ᵥ WithLp.ofLp (β ω)) + X, (fun ω ↦ v ⬝ᵥ WithLp.ofLp (β ω)) + Y; P] = _
  rw [covariance_add_left (hD u) hX ((hD v).add hY), covariance_add_right (hD u) (hD v) hY,
    covariance_add_right hX (hD v) hY, hDD, hDE hY hβY, covariance_comm X, hDE hX hβX]
  ring

/-- If `β ∼ N(μ, W)` and `X` is integrable, then `E[v ⬝ β + X] = v ⬝ μ + E[X]`. -/
theorem integral_dotProduct_add {X : Ω → ℝ} (hX : Integrable X P)
    (hβ : HasLaw β (multivariateGaussian (WithLp.toLp 2 μ) W) P) (v : Fin p → ℝ) :
    P[fun ω ↦ v ⬝ᵥ WithLp.ofLp (β ω) + X ω] = v ⬝ᵥ μ + P[X] := by
  have hv : HasGaussianLaw (fun ω ↦ inner ℝ (WithLp.toLp 2 v) (β ω)) P :=
    hβ.hasGaussianLaw.map_fun (innerSL ℝ (WithLp.toLp 2 v))
  have h : (fun ω ↦ v ⬝ᵥ WithLp.ofLp (β ω)) = fun ω ↦ inner ℝ (WithLp.toLp 2 v) (β ω) := by
    ext ω
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hm : P[β] = WithLp.toLp 2 μ := by
    rw [hβ.integral_eq]
    simp
  rw [integral_add (h ▸ hv.integrable) hX, h,
    integral_inner hβ.hasGaussianLaw.integrable, hm]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- **Bayesian kriging**, assuming only that the covariance matrix `𝐊ₐ = 𝐊 + a²𝐅V𝐅ᵀ` of the
observations is nonsingular: for a centred Gaussian field `ε` and an independent trend coefficient
`β ∼ N(μ, a²V)`, the conditional law of `f(x₀)ᵀβ + ε(x₀)` given the observations is Gaussian with
mean `f(x₀)ᵀμ + 𝐤ₐᵀ𝐊ₐ⁻¹(𝐳 − 𝐅μ)` and variance `k₀ₐ − 𝐤ₐᵀ𝐊ₐ⁻¹𝐤ₐ`, where `𝐤ₐ = 𝐤 + a²𝐅Vf(x₀)` and
`k₀ₐ = k₀ + a²f(x₀)ᵀVf(x₀)`. -/
theorem condDistrib_bayesKriging_of_isUnit_det [IsFiniteMeasure P] [DecidableEq ι]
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
  have := hε.isProbabilityMeasure
  have hL (t : T) : MemLp (ε t) 2 P := (hε.hasGaussianLaw_eval t).memLp_two
  have hI (t : T) : IndepFun β (ε t) P :=
    hind.comp (ψ := fun e : T → ℝ ↦ e t) measurable_id (by fun_prop)
  have hcov (s t : T) : cov[Z s, Z t; P] = cov[ε s, ε t; P] + a ^ 2 * (f s ⬝ᵥ (V *ᵥ f t)) := by
    rw [covariance_dotProduct_add_dotProduct_add (hL s) (hL t) hβ hW (hI s) (hI t),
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
    rw [← covariance_self (hZ.hasGaussianLaw_eval x₀).aemeasurable, hcov,
      covariance_self (hε.hasGaussianLaw_eval x₀).aemeasurable]
  have hm (t : T) : P[Z t] = f t ⬝ᵥ μ := by
    rw [integral_dotProduct_add ((hL t).integrable one_le_two) hβ, hc, add_zero]
  have hm' : (fun i ↦ P[Z (x i)]) = F *ᵥ μ := funext fun i ↦ (hm _).trans (hF μ i).symm
  have h := condDistrib_eq_simpleKriging x x₀ hZ (by rwa [hKa])
  simp only [hKa, hka, hk0, hm', hm x₀] at h
  exact h

/-- **Bayesian kriging**: for a centred Gaussian field `ε` with nonsingular covariance matrix `𝐊` at
the sites and an independent trend coefficient `β ∼ N(μ, a²V)`, the conditional law of
`f(x₀)ᵀβ + ε(x₀)` given the observations is Gaussian with mean `f(x₀)ᵀμ + 𝐤ₐᵀ𝐊ₐ⁻¹(𝐳 − 𝐅μ)` and
variance `k₀ₐ − 𝐤ₐᵀ𝐊ₐ⁻¹𝐤ₐ`, where `𝐊ₐ = 𝐊 + a²𝐅V𝐅ᵀ`, `𝐤ₐ = 𝐤 + a²𝐅Vf(x₀)` and
`k₀ₐ = k₀ + a²f(x₀)ᵀVf(x₀)`. -/
theorem condDistrib_bayesKriging [IsFiniteMeasure P] [DecidableEq ι]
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
  have hs := isSecondOrderField_iff.2 fun t ↦ (hε.hasGaussianLaw_eval t).memLp_two
  have hFV := (hV.mul_mul_conjTranspose_same (designMatrix f x)).smul (sq_nonneg a)
  rw [conjTranspose_eq_transpose_of_trivial] at hFV
  exact condDistrib_bayesKriging_of_isUnit_det hε hc f x x₀ hV a hβ hind
    ((posDef_obsCov_of_isUnit_det hs x hK).add_posSemidef hFV).det_pos.ne'.isUnit

end Trend

section Limit

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem tendsto_inv_sq_smul_add (V M : Matrix κ κ ℝ) :
    Tendsto (fun a : ℝ ↦ (a ^ 2 • V)⁻¹ + M) atTop (𝓝 M) := by
  have h : Tendsto (fun a : ℝ ↦ (a ^ 2)⁻¹ • V⁻¹ + M) atTop (𝓝 ((0 : ℝ) • V⁻¹ + M)) :=
    ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).smul_const _).add_const _
  simpa only [nonsing_inv_smul, zero_smul, zero_add] using h

/-- For `a ≠ 0` the weights and the variance of Bayesian kriging are those of universal kriging with
`(a²V)⁻¹ + FᵀK⁻¹F` in place of `FᵀK⁻¹F`. -/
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
  refine ⟨by rw [hKa, hka, inv_add_mul_mul_mulVec_add hKu hC hS], ?_⟩
  have h := dotProduct_mulVec_sub_dotProduct_inv_add_mul_mul hK (hV.smul _) hKu hC hS k f₀
  rw [← hKa, ← hka, smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  linear_combination h

/-- The universal kriging weights `w` are unbiased, `Fᵀ w = f₀`, so the predictor does not change
when the data are centred at any trend `F μ`. -/
private theorem universalKriging_dotProduct_eq {K : Matrix ι ι ℝ} {F : Matrix ι κ ℝ}
    (hF : IsUnit (Fᵀ * K⁻¹ * F).det) (k : ι → ℝ) (f₀ μ : κ → ℝ) (z : ι → ℝ) :
    let w := K⁻¹ *ᵥ k + K⁻¹ *ᵥ (F *ᵥ ((Fᵀ * K⁻¹ * F)⁻¹ *ᵥ (f₀ - Fᵀ *ᵥ (K⁻¹ *ᵥ k))))
    w ⬝ᵥ z = f₀ ⬝ᵥ μ + w ⬝ᵥ (z - F *ᵥ μ) := by
  intro w
  have hw : Fᵀ *ᵥ w = f₀ := by
    have h := mulVec_nonsing_inv_mulVec hF (f₀ - Fᵀ *ᵥ (K⁻¹ *ᵥ k))
    simp only [← mulVec_mulVec] at h
    simp only [w, mulVec_add, h, add_sub_cancel]
  rw [dotProduct_sub, ← dotProduct_transpose_mulVec, hw, dotProduct_comm μ]
  ring

/-- **The flat-prior limit of Bayesian kriging**: as `a → ∞`, the predictive mean converges at every
data vector `z` to the universal kriging predictor `w ⬝ z`, and the predictive variance to the
universal kriging mean squared error `k₀ − kᵀK⁻¹k + gᵀ(FᵀK⁻¹F)⁻¹g`, where `g = f₀ − FᵀK⁻¹k` and
`w = K⁻¹k + K⁻¹F(FᵀK⁻¹F)⁻¹g`. The limits do not depend on the prior mean `μ` and matrix `V`.

The matrix `FᵀK⁻¹F` is invertible if `K` is positive definite and `F` has full column rank
(`Matrix.PosDef.isUnit_det_transpose_mul_inv_mul`). -/
theorem tendsto_bayesKriging {K : Matrix ι ι ℝ} (hK : K.IsSymm) {F : Matrix ι κ ℝ}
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
  have hSM : Tendsto S atTop (𝓝 M) := tendsto_inv_sq_smul_add V M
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
    have h0 : w ⬝ᵥ z = f₀ ⬝ᵥ μ + w ⬝ᵥ (z - F *ᵥ μ) := universalKriging_dotProduct_eq hF k f₀ μ z
    rw [h0]
    refine Tendsto.congr' ?_ (((continuous_id.dotProduct continuous_const).tendsto w |>.comp
      hlim).const_add _)
    filter_upwards [hform] with a ⟨h1, _⟩
    have h3 : (Ka a)⁻¹.IsSymm :=
      (hK.add ((by simp [IsSymm, hV.eq, Matrix.mul_assoc] : (F * V * Fᵀ).IsSymm).smul _)).inv
    simp only [Function.comp_apply, id_eq]
    rw [← h1, h3.dotProduct_mulVec_comm, dotProduct_comm (z - F *ᵥ μ)]
  · refine Tendsto.congr' (hform.mono fun a h ↦ h.2.symm) ?_
    exact (((continuous_const.dotProduct continuous_id).tendsto _).comp hSi).const_add _

end Limit

end TauCeti
