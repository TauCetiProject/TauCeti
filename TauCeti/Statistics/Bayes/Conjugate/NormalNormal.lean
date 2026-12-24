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
import TauCeti.Probability.Kernel.Posterior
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
Bayes' formula from densities, `ProbabilityTheory.ae_eq_posterior_of_mul_eq_mul`, concludes. For
`v = 0` the same formula applies with densities taken with respect to the point mass at `m`.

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

/-- The claimed posterior kernel: at the observation `x`, the Gaussian law of mean
`m + v / (n v + s) · ∑ i, (x i - m)` and variance `v s / (n v + s)`. -/
private def normalNormalKernel (m : ℝ) (v s : ℝ≥0) : Kernel (Fin n → ℝ) ℝ where
  toFun x := gaussianReal (m + v / (n * v + s) * ∑ i, (x i - m)) (v * s / (n * v + s))
  measurable' := measurable_gaussianReal.comp
    ((by fun_prop : Measurable fun x : Fin n → ℝ ↦ m + v / (n * v + s) * ∑ i, (x i - m)).prodMk
      measurable_const)

@[simp]
private theorem normalNormalKernel_apply (m : ℝ) (v s : ℝ≥0) (x : Fin n → ℝ) :
    normalNormalKernel m v s x =
      gaussianReal (m + v / (n * v + s) * ∑ i, (x i - m)) (v * s / (n * v + s)) :=
  rfl

private instance (m : ℝ) (v s : ℝ≥0) : IsMarkovKernel (normalNormalKernel (n := n) m v s) :=
  ⟨fun x ↦ by rw [normalNormalKernel_apply]; infer_instance⟩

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
  suffices h : normalNormalKernel m v s =ᵐ[κ ∘ₘ μ] κ†μ by
    filter_upwards [h] with x hx
    rw [← hx, normalNormalKernel_apply]
  have hL : Measurable (Function.uncurry fun θ (x : Fin n → ℝ) ↦ ∏ i, gaussianPDF θ s (x i)) := by
    fun_prop
  have hκ' (θ : ℝ) : κ θ = volume.withDensity fun x : Fin n → ℝ ↦ ∏ i, gaussianPDF θ s (x i) := by
    rw [hκ, Probability.pi_gaussianReal_eq_withDensity_prod_gaussianPDF fun _ ↦ hs, volume_pi]
  rcases eq_or_ne v 0 with rfl | hv
  · -- A degenerate prior is the point mass at `m`, and so is the claimed posterior.
    refine ae_eq_posterior_of_mul_eq_mul (ν := Measure.dirac m) (p := 1) (f := 1)
      (q := fun x ↦ ∏ i, gaussianPDF m s (x i)) aemeasurable_const hL.aemeasurable
        (.of_forall fun _ ↦ aemeasurable_const) ?_ (.of_forall hκ') (.of_forall fun x ↦ ?_)
        (.of_forall fun x ↦ ?_)
    · rw [hμ, gaussianReal_zero_var, withDensity_one]
    · simp
    · simp [ae_dirac_eq]
  -- Otherwise prior times likelihood is a multiple of the claimed posterior density.
  choose q hq using exists_gaussianPDF_mul_prod_gaussianPDF_eq m hv hs
  have hw : v * s / (n * v + s) ≠ 0 := div_ne_zero (mul_ne_zero hv hs) (by positivity)
  exact ae_eq_posterior_of_mul_eq_mul (measurable_gaussianPDF m v).aemeasurable hL.aemeasurable
    (.of_forall fun _ ↦ (measurable_gaussianPDF _ _).aemeasurable)
    (by rw [hμ, gaussianReal_of_var_ne_zero _ hv])
    (.of_forall hκ') (.of_forall fun x ↦ by rw [normalNormalKernel_apply,
      gaussianReal_of_var_ne_zero _ hw]) (.of_forall fun x ↦ .of_forall (hq x))

end TauCeti
