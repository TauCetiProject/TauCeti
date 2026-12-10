/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Posterior
import TauCeti.Algebra.BigOperators.Finset.SquaredDeviation
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Statistics.Bayes.NormalPosterior

/-!
# The normal–normal conjugate update

Let a location `θ` have the prior law `N(m, v)` and let `x : Fin n → ℝ` be `n` independent
observations of law `N(θ, s)` given `θ`, with known variance `s ≠ 0`. Then the posterior law of
`θ` given `x` is Gaussian: its precision is the sum `1 / v + n / s` of the precisions of the prior
and of the observations, so its variance is `v s / (n v + s)`, and its mean is
`m + v / (n v + s) · ∑ i, (x i - m)`, the precision-weighted average of the prior mean and the
observations.

This file identifies Mathlib's posterior kernel `κ†μ` with this Gaussian law, for almost every
observation under the marginal law `κ ∘ₘ μ`; at an observation of a null set the posterior kernel
is not determined. The prior variance `v = 0` is allowed: then prior and posterior are the point
mass at `m`. For `n = 0` the formula returns the prior.

## Main results

* `TauCeti.posterior_gaussianReal_gaussianReal`: the posterior of a Gaussian location under a
  Gaussian prior, after `n` independent Gaussian observations of known variance.

## Implementation notes

For `v ≠ 0`, the likelihood of `θ` is a function of `x` times `exp (-n (θ - xbar)² / (2s))`,
with `xbar` the sample mean, so the product of prior density and likelihood is a multiple of the
posterior density by the completed square of
`TauCeti.gaussianPDFReal_mul_exp_eq_mul_gaussianPDFReal`.
Tonelli's theorem turns this into the equality of the two joint laws of `(x, θ)` on rectangles,
and `ProbabilityTheory.ae_eq_posterior_of_compProd_eq` concludes.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin, *Bayesian Data
  Analysis*, 3rd ed., CRC Press, 2013, §2.5, equations (2.11)–(2.12), pp. 41–42.
* K. P. Murphy, *Conjugate Bayesian analysis of the Gaussian distribution*, note, 2007, §2.3,
  equations (20) and (24).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TauCeti

variable {n : ℕ}

/-- The product of the prior density `N(m, v)` at `θ` and the likelihood of `n` observations
`N(θ, s)` at `x` is, as a function of `θ`, a nonnegative multiple of the posterior density. -/
private theorem exists_gaussianPDFReal_mul_prod_gaussianPDFReal_eq (m : ℝ) {v s : ℝ≥0}
    (hv : v ≠ 0) (hs : s ≠ 0) (x : Fin n → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ θ, gaussianPDFReal m v θ * ∏ i, gaussianPDFReal θ s (x i) =
      c * gaussianPDFReal (m + v / (n * v + s) * ∑ i, (x i - m)) (v * s / (n * v + s)) θ := by
  set S := ∑ j, x j with hS_def
  set xbar : ℝ := S / n
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  have hs' : (s : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hs
  have hnvs : (n : ℝ) * v + s ≠ 0 := by positivity
  have hS : (n : ℝ) * xbar = S := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hS_def, xbar]
    · exact mul_div_cancel₀ S (by positivity)
  -- The likelihood is a function of `x` times `exp (-n (θ - xbar)² / (2s))`.
  set R : ℝ := (√(2 * π * s))⁻¹ ^ n * exp (-(∑ i, (x i - xbar) ^ 2) / (2 * s))
  have hlik (θ : ℝ) : ∏ i, gaussianPDFReal θ s (x i) = R * exp (-n * (θ - xbar) ^ 2 / (2 * s)) := by
    simp only [gaussianPDFReal_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum, R, mul_assoc, ← Real.exp_add]
    congr 2
    rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_sq_sub_mean, Finset.card_univ,
      Fintype.card_fin]
    ring
  -- The posterior variance and mean of the completed square, in the form of the statement.
  have hvar : ((n / s + v⁻¹)⁻¹ : ℝ≥0) = v * s / (n * v + s) := by
    apply NNReal.eq
    push_cast
    field_simp
  have hmean : ((n : ℝ) / s * xbar + m / v) / ((n : ℝ) / s + (v : ℝ)⁻¹) =
      m + v / (n * v + s) * ∑ i, (x i - m) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hS_def, ← hS]
    field_simp
    ring
  refine ⟨R * ((√(2 * π * v))⁻¹ * √(2 * π * ((n / s + v⁻¹)⁻¹ : ℝ≥0)) *
    exp (-((n / s) * (v : ℝ)⁻¹ * (xbar - m) ^ 2 / (n / s + (v : ℝ)⁻¹)) / 2)), by positivity,
    fun θ ↦ ?_⟩
  rw [hlik, mul_left_comm, gaussianPDFReal_mul_exp_eq_mul_gaussianPDFReal m xbar hv s n θ, hvar,
    hmean]
  ring

/-- The `ℝ≥0∞`-valued form of `exists_gaussianPDFReal_mul_prod_gaussianPDFReal_eq`. -/
private theorem exists_gaussianPDF_mul_prod_gaussianPDF_eq (m : ℝ) {v s : ℝ≥0}
    (hv : v ≠ 0) (hs : s ≠ 0) (x : Fin n → ℝ) :
    ∃ c : ℝ≥0∞, ∀ θ, gaussianPDF m v θ * ∏ i, gaussianPDF θ s (x i) =
      c * gaussianPDF (m + v / (n * v + s) * ∑ i, (x i - m)) (v * s / (n * v + s)) θ := by
  obtain ⟨c, hc, h⟩ := exists_gaussianPDFReal_mul_prod_gaussianPDFReal_eq m hv hs x
  refine ⟨ENNReal.ofReal c, fun θ ↦ ?_⟩
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), h, ENNReal.ofReal_mul hc]

/-- Bayes' formula for one observation `x`: the evidence `∫ prior · likelihood` times the posterior
mass of `A` is the integral of `prior · likelihood` over `A`. -/
private theorem lintegral_mul_gaussianReal_apply (m : ℝ) {v s : ℝ≥0} (hv : v ≠ 0) (hs : s ≠ 0)
    (x : Fin n → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ θ, gaussianPDF m v θ * ∏ i, gaussianPDF θ s (x i)) *
        gaussianReal (m + v / (n * v + s) * ∑ i, (x i - m)) (v * s / (n * v + s)) A =
      ∫⁻ θ in A, gaussianPDF m v θ * ∏ i, gaussianPDF θ s (x i) := by
  obtain ⟨c, hc⟩ := exists_gaussianPDF_mul_prod_gaussianPDF_eq m hv hs x
  have hw : v * s / (n * v + s) ≠ 0 :=
    div_ne_zero (mul_ne_zero hv hs) (by positivity)
  simp_rw [hc]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ hw,
    mul_one, gaussianReal_of_var_ne_zero _ hw, withDensity_apply _ hA,
    lintegral_const_mul _ (measurable_gaussianPDF _ _)]

/-- The two joint laws of `(x, θ)` agree on rectangles `B × A`: drawing `θ` from the prior and `x`
from the likelihood puts the same mass on `A × B` as drawing `x` from the marginal law and `θ` from
the claimed posterior puts on `B × A`. -/
private theorem lintegral_setLIntegral_gaussianReal_eq (m : ℝ) {v s : ℝ≥0} (hv : v ≠ 0)
    (hs : s ≠ 0) {A : Set ℝ} {B : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ θ, ∫⁻ x in B, gaussianReal (m + v / (n * v + s) * ∑ i, (x i - m)) (v * s / (n * v + s)) A
        ∂(Measure.pi fun _ ↦ gaussianReal θ s) ∂gaussianReal m v =
      ∫⁻ θ in A, (Measure.pi fun _ ↦ gaussianReal θ s) B ∂gaussianReal m v := by
  set η : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦
    gaussianReal (m + v / (n * v + s) * ∑ i, (x i - m)) (v * s / (n * v + s)) A
  have hηm : Measurable η := (Measure.measurable_coe hA).comp <| measurable_gaussianReal.comp <|
    (by fun_prop : Measurable fun x : Fin n → ℝ ↦ m + v / (n * v + s) * ∑ i, (x i - m)).prodMk
      measurable_const
  have hL : Measurable fun p : ℝ × (Fin n → ℝ) ↦ ∏ i, gaussianPDF p.1 s (p.2 i) := by fun_prop
  have hpi (θ : ℝ) : (Measure.pi fun _ ↦ gaussianReal θ s) =
      volume.withDensity fun x : Fin n → ℝ ↦ ∏ i, gaussianPDF θ s (x i) := by
    rw [Probability.pi_gaussianReal_eq_withDensity_prod_gaussianPDF fun _ ↦ hs, volume_pi]
  have hpiB (θ : ℝ) : (Measure.pi fun _ ↦ gaussianReal θ s) B =
      ∫⁻ x in B, ∏ i, gaussianPDF θ s (x i) := by
    rw [hpi, withDensity_apply _ hB]
  have hpiη (θ : ℝ) : ∫⁻ x in B, η x ∂(Measure.pi fun _ ↦ gaussianReal θ s) =
      ∫⁻ x in B, (∏ i, gaussianPDF θ s (x i)) * η x := by
    rw [hpi, setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) hηm hB]
    simp only [Pi.mul_apply]
  rw [gaussianReal_of_var_ne_zero _ hv, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_gaussianPDF m v) (.of_forall fun _ ↦ gaussianPDF_lt_top),
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ (measurable_gaussianPDF m v) _ hA
      (.of_forall fun _ ↦ gaussianPDF_lt_top)]
  simp only [Pi.mul_apply, hpiη, hpiB]
  -- Both sides are the integral of `prior · likelihood` over `A × B`, by Tonelli's theorem and
  -- Bayes' formula at each observation.
  calc ∫⁻ θ, gaussianPDF m v θ * ∫⁻ x in B, (∏ i, gaussianPDF θ s (x i)) * η x
      = ∫⁻ θ, ∫⁻ x in B, gaussianPDF m v θ * (∏ i, gaussianPDF θ s (x i)) * η x :=
        lintegral_congr fun θ ↦ by
          simp_rw [mul_assoc]
          exact (lintegral_const_mul' _ _ gaussianPDF_ne_top).symm
    _ = ∫⁻ x in B, ∫⁻ θ, gaussianPDF m v θ * (∏ i, gaussianPDF θ s (x i)) * η x :=
        lintegral_lintegral_swap
          ((((measurable_gaussianPDF m v).comp measurable_fst).mul hL).mul
            (hηm.comp measurable_snd)).aemeasurable
    _ = ∫⁻ x in B, ∫⁻ θ in A, gaussianPDF m v θ * ∏ i, gaussianPDF θ s (x i) :=
        lintegral_congr fun x ↦ by
          rw [lintegral_mul_const' _ _ (measure_ne_top _ _),
            lintegral_mul_gaussianReal_apply m hv hs x hA]
    _ = ∫⁻ θ in A, ∫⁻ x in B, gaussianPDF m v θ * ∏ i, gaussianPDF θ s (x i) :=
        (lintegral_lintegral_swap
          (((measurable_gaussianPDF m v).comp measurable_fst).mul hL).aemeasurable).symm
    _ = ∫⁻ θ in A, gaussianPDF m v θ * ∫⁻ x in B, ∏ i, gaussianPDF θ s (x i) :=
        lintegral_congr fun θ ↦ lintegral_const_mul' _ _ gaussianPDF_ne_top

/-- **The normal–normal conjugate update.** Under the prior `N(m, v)` for a location `θ`, after `n`
independent observations of law `N(θ, s)` with known variance `s ≠ 0`, the posterior law of `θ`
is `N(m + v / (n v + s) · ∑ i, (x i - m), v s / (n v + s))` for almost every observation `x` under
the marginal law. The prior variance may be `0`, in which case prior and posterior are the point
mass at `m`. -/
theorem posterior_gaussianReal_gaussianReal {m : ℝ} {v s : ℝ≥0} (hs : s ≠ 0)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {κ : Kernel ℝ (Fin n → ℝ)} [IsMarkovKernel κ]
    (hμ : μ = gaussianReal m v) (hκ : ∀ θ, κ θ = Measure.pi fun _ ↦ gaussianReal θ s) :
    ∀ᵐ x ∂(κ ∘ₘ μ), (κ†μ) x =
      gaussianReal (m + v / (n * v + s) * ∑ i, (x i - m)) (v * s / (n * v + s)) := by
  let η : Kernel (Fin n → ℝ) ℝ :=
    { toFun := fun x ↦ gaussianReal (m + v / (n * v + s) * ∑ i, (x i - m)) (v * s / (n * v + s))
      measurable' := measurable_gaussianReal.comp
        ((by fun_prop : Measurable fun x : Fin n → ℝ ↦ m + v / (n * v + s) * ∑ i, (x i - m)).prodMk
          measurable_const) }
  have hη (x : Fin n → ℝ) :
      η x = gaussianReal (m + v / (n * v + s) * ∑ i, (x i - m)) (v * s / (n * v + s)) := rfl
  have : IsMarkovKernel η := ⟨fun x ↦ by rw [hη]; infer_instance⟩
  suffices h : (κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap by
    filter_upwards [ae_eq_posterior_of_compProd_eq h] with x hx
    rw [← hx, hη]
  -- The two joint laws agree on rectangles.
  refine Measure.ext_prod fun {B A} hB hA ↦ ?_
  rw [Measure.compProd_apply_prod hB hA, Measure.map_apply measurable_swap (hB.prod hA),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hA hB, ← lintegral_indicator hB,
    Measure.lintegral_bind κ.measurable.aemeasurable
      ((η.measurable_coe hA).indicator hB).aemeasurable]
  simp_rw [lintegral_indicator hB]
  rcases eq_or_ne v 0 with rfl | hv
  · -- A degenerate prior is the point mass at `m`, and so is the claimed posterior.
    classical
    simp only [hμ, hη, NNReal.coe_zero, zero_div, zero_mul, add_zero, gaussianReal_zero_var,
      lintegral_dirac, setLIntegral_dirac, setLIntegral_const]
    by_cases hm : m ∈ A <;> simp [hm]
  simpa only [hμ, hκ, hη] using lintegral_setLIntegral_gaussianReal_eq m hv hs hA hB

end TauCeti
