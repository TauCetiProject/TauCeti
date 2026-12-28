/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.Distributions.NormalGamma
import TauCeti.Algebra.BigOperators.Finset.SquaredDeviation
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Kernel.Posterior

/-!
# The normal–gamma conjugate update

Let a precision `τ` and a mean `μ` have the normal–gamma prior with parameters `m`, `κ₀ > 0`,
`α > 0`, `β > 0`, and given `(τ, μ)` let the finitely many observations `x i`, `i ∈ ι`, be
independent Gaussian variables of mean `μ` and variance `τ⁻¹`. With `n` the number of observations,
the posterior law of `(τ, μ)` is, for almost every `x` under the marginal law of the observations,
normal–gamma with parameters `(κ₀ m + ∑ xᵢ) / (κ₀ + n)`, `κ₀ + n`, `α + n / 2` and
`βₙ = β + (∑ xᵢ² + κ₀ m² - (κ₀ m + ∑ xᵢ)² / (κ₀ + n)) / 2`.

For `τ > 0`, completing the square in `μ` shows that the prior density times the likelihood is a
constant times the updated density. For `τ ≤ 0`, where the likelihood is a product of point masses
and has no density, the prior has no mass.

## Main results

* `TauCeti.posterior_normalGammaMeasure`: the posterior of the Gaussian likelihood with unknown
  mean and precision under a normal–gamma prior is normal–gamma, for `0 < κ₀`, `0 < α`, `0 < β`.

## References

* K. P. Murphy, *Conjugate Bayesian analysis of the Gaussian distribution*, note, 2007, §3.3,
  equations (85)–(89). There the updated rate is written
  `β + ∑ (xᵢ - a)² / 2 + κ₀ n (a - m)² / (2 (κ₀ + n))` with `a` the sample mean, which equals `βₙ`
  by `Finset.sum_sq_add_mul_sq_sub_div`. The form above needs no sample mean and so includes
  `n = 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

open Probability

variable {ι : Type*} [Fintype ι] {m κ₀ α β : ℝ}

/-- If `m'` and `0 ≤ d` complete the square in the exponents, the normal–gamma density times the
likelihood of the observations `x` is, at positive precisions, a nonnegative multiple of the
normal–gamma density with mean `m'` and rate `β + d / 2`, for `0 < κ₀`, `0 < α` and `0 < β`. -/
private theorem exists_gammaPDFReal_mul_prod_eq (hκ₀ : 0 < κ₀) (hα : 0 < α) (hβ : 0 < β)
    {m' d : ℝ} (hd : 0 ≤ d) (x : ι → ℝ)
    (hsq : ∀ μ, κ₀ * (μ - m) ^ 2 + ∑ i, (x i - μ) ^ 2 =
      (κ₀ + Fintype.card ι) * (μ - m') ^ 2 + d) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ τ, 0 < τ → ∀ μ,
      gammaPDFReal α β τ * gaussianPDFReal m ((κ₀ * τ)⁻¹).toNNReal μ *
          ∏ i, gaussianPDFReal μ (τ⁻¹).toNNReal (x i) =
        c * (gammaPDFReal (α + Fintype.card ι / 2) (β + d / 2) τ *
          gaussianPDFReal m' (((κ₀ + Fintype.card ι) * τ)⁻¹).toNNReal μ) := by
  set n : ℕ := Fintype.card ι with hn
  have hκ : 0 < κ₀ + n := by positivity
  have hG : 0 < Real.Gamma (α + n / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hb : 0 < (β + d / 2) ^ (α + n / 2) := by positivity
  refine ⟨β ^ α / Real.Gamma α * √κ₀ * (√(2 * Real.pi))⁻¹ ^ n /
    ((β + d / 2) ^ (α + n / 2) / Real.Gamma (α + n / 2) * √(κ₀ + n)), by positivity,
    fun τ hτ μ ↦ ?_⟩
  have hpow : τ ^ (α + n / 2 - 1) = τ ^ (α - 1) * √τ ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hτ.le, ← Real.rpow_add hτ]
    ring_nf
  have hexp : Real.exp (-(β * τ)) * Real.exp (-(κ₀ * τ * (μ - m) ^ 2) / 2) *
        ∏ i, Real.exp (-(τ * (x i - μ) ^ 2) / 2) =
      Real.exp (-((β + d / 2) * τ)) * Real.exp (-((κ₀ + n) * τ * (μ - m') ^ 2) / 2) := by
    rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Finset.sum_div,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 1
    linear_combination (-τ / 2) * hsq μ
  rw [gammaPDFReal_of_nonneg hτ.le, gammaPDFReal_of_nonneg hτ.le,
    gaussianPDFReal_toNNReal_inv, gaussianPDFReal_toNNReal_inv, Real.sqrt_mul hκ₀.le,
    Real.sqrt_mul hκ.le, hpow]
  simp only [gaussianPDFReal_toNNReal_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← hn]
  -- The normalizing constants of the updated law are positive numbers like any others.
  generalize (β + d / 2) ^ (α + n / 2) = b at hb ⊢
  generalize Real.Gamma (α + n / 2) = G at hG ⊢
  calc _ = β ^ α / Real.Gamma α * √κ₀ * (√(2 * Real.pi))⁻¹ ^ n *
        (τ ^ (α - 1) * (√(2 * Real.pi))⁻¹ * √τ * √τ ^ n) *
        (Real.exp (-(β * τ)) * Real.exp (-(κ₀ * τ * (μ - m) ^ 2) / 2) *
          ∏ i, Real.exp (-(τ * (x i - μ) ^ 2) / 2)) := by ring
    _ = _ := by
      rw [hexp]
      field_simp

/-- The `ℝ≥0∞`-valued form of `exists_gammaPDFReal_mul_prod_eq`. -/
private theorem exists_gammaPDF_mul_prod_eq (hκ₀ : 0 < κ₀) (hα : 0 < α) (hβ : 0 < β)
    {m' d : ℝ} (hd : 0 ≤ d) (x : ι → ℝ)
    (hsq : ∀ μ, κ₀ * (μ - m) ^ 2 + ∑ i, (x i - μ) ^ 2 =
      (κ₀ + Fintype.card ι) * (μ - m') ^ 2 + d) :
    ∃ c : ℝ≥0∞, ∀ τ, 0 < τ → ∀ μ,
      gammaPDF α β τ * gaussianPDF m ((κ₀ * τ)⁻¹).toNNReal μ *
          ∏ i, gaussianPDF μ (τ⁻¹).toNNReal (x i) =
        c * (gammaPDF (α + Fintype.card ι / 2) (β + d / 2) τ *
          gaussianPDF m' (((κ₀ + Fintype.card ι) * τ)⁻¹).toNNReal μ) := by
  obtain ⟨c, hc, h⟩ := exists_gammaPDFReal_mul_prod_eq hκ₀ hα hβ hd x hsq
  refine ⟨ENNReal.ofReal c, fun τ hτ μ ↦ ?_⟩
  simp only [gammaPDF, gaussianPDF_def]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _,
    ← ENNReal.ofReal_mul' (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul' (Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _),
    h τ hτ, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul' (gaussianPDFReal_nonneg _ _ _)]

/-- The claimed posterior kernel: at the observations `x`, the normal–gamma law with the updated
parameters. -/
private def normalGammaKernel (m κ₀ α β : ℝ) : Kernel (ι → ℝ) (ℝ × ℝ) where
  toFun x := normalGammaMeasure ((κ₀ * m + ∑ i, x i) / (κ₀ + Fintype.card ι))
    (κ₀ + Fintype.card ι) (α + Fintype.card ι / 2) (β + ((∑ i, x i ^ 2) + κ₀ * m ^ 2 -
      (κ₀ * m + ∑ i, x i) ^ 2 / (κ₀ + Fintype.card ι)) / 2)
  measurable' := by fun_prop

private theorem normalGammaKernel_apply (m κ₀ α β : ℝ) (x : ι → ℝ) :
    normalGammaKernel m κ₀ α β x =
      normalGammaMeasure ((κ₀ * m + ∑ i, x i) / (κ₀ + Fintype.card ι)) (κ₀ + Fintype.card ι)
        (α + Fintype.card ι / 2) (β + ((∑ i, x i ^ 2) + κ₀ * m ^ 2 -
          (κ₀ * m + ∑ i, x i) ^ 2 / (κ₀ + Fintype.card ι)) / 2) :=
  rfl

private theorem isMarkovKernel_normalGammaKernel (hκ₀ : 0 ≤ κ₀) (hα : 0 < α) (hβ : 0 < β) :
    IsMarkovKernel (normalGammaKernel (ι := ι) m κ₀ α β) := by
  refine ⟨fun x ↦ ?_⟩
  have hd := Finset.sum_sq_add_mul_sq_sub_div_nonneg Finset.univ x hκ₀ m
  rw [Finset.card_univ] at hd
  rw [normalGammaKernel_apply]
  exact isProbabilityMeasure_normalGammaMeasure _ _ (by positivity) (by linarith)

/-- **The normal–gamma conjugate update.** Let `0 < κ₀`, `0 < α` and `0 < β`, let the prior on pairs
`(τ, μ)` be the normal–gamma law with parameters `m`, `κ₀`, `α`, `β`, and let the likelihood at
almost every `(τ, μ)` be the law of `n = Fintype.card ι` independent Gaussian observations of mean
`μ` and variance `τ⁻¹`. The prior gives no mass to `τ ≤ 0`, so the likelihood is arbitrary there.
Then for almost every `x` under the marginal law of the observations, the posterior
is the normal–gamma law with mean parameter `(κ₀ m + ∑ xᵢ) / (κ₀ + n)`, precision factor `κ₀ + n`,
shape `α + n / 2` and rate `β + (∑ xᵢ² + κ₀ m² - (κ₀ m + ∑ xᵢ)² / (κ₀ + n)) / 2`. -/
theorem posterior_normalGammaMeasure (hκ₀ : 0 < κ₀) (hα : 0 < α) (hβ : 0 < β)
    {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π] {L : Kernel (ℝ × ℝ) (ι → ℝ)} [IsFiniteKernel L]
    (hπ : π = normalGammaMeasure m κ₀ α β)
    (hL : ∀ᵐ p ∂π, L p = Measure.pi fun _ ↦ gaussianReal p.2 (p.1⁻¹).toNNReal) :
    ∀ᵐ x ∂(L ∘ₘ π), (L†π) x =
      normalGammaMeasure ((κ₀ * m + ∑ i, x i) / (κ₀ + Fintype.card ι)) (κ₀ + Fintype.card ι)
        (α + Fintype.card ι / 2)
        (β + ((∑ i, x i ^ 2) + κ₀ * m ^ 2 -
          (κ₀ * m + ∑ i, x i) ^ 2 / (κ₀ + Fintype.card ι)) / 2) := by
  have hκ : 0 < κ₀ + Fintype.card ι := by positivity
  choose c hc using fun x : ι → ℝ ↦ exists_gammaPDF_mul_prod_eq hκ₀ hα hβ
    (by simpa only [Finset.card_univ] using
      Finset.sum_sq_add_mul_sq_sub_div_nonneg Finset.univ x hκ₀.le m) x fun μ ↦ by
    simpa only [Finset.card_univ] using
      Finset.mul_sub_sq_add_sum_sub_sq Finset.univ x (w := κ₀) (by positivity) m μ
  have := isMarkovKernel_normalGammaKernel (ι := ι) (m := m) hκ₀.le hα hβ
  suffices h : normalGammaKernel m κ₀ α β =ᵐ[L ∘ₘ π] L†π by
    filter_upwards [h] with x hx
    rw [← hx, normalGammaKernel_apply]
  have hpdf (m κ₀ α β : ℝ) : Measurable fun p : ℝ × ℝ ↦
      gammaPDF α β p.1 * gaussianPDF m ((κ₀ * p.1)⁻¹).toNNReal p.2 :=
    ((measurable_gammaPDF α β).comp measurable_fst).mul (by fun_prop)
  have hlik : Measurable (Function.uncurry fun (p : ℝ × ℝ) (x : ι → ℝ) ↦
      ∏ i, gaussianPDF p.2 (p.1⁻¹).toNNReal (x i)) := by fun_prop
  refine ae_eq_posterior_of_mul_eq_mul (ρ := volume) (q := c) (hpdf m κ₀ α β).aemeasurable
    hlik.aemeasurable (hπ.trans (normalGammaMeasure_eq_withDensity m hκ₀ α β)) ?_
    (.of_forall fun x ↦ (normalGammaKernel_apply m κ₀ α β x).trans
      (normalGammaMeasure_eq_withDensity _ hκ _ _)) (.of_forall fun x ↦ ?_)
  · -- The likelihood has a density at the positive precisions, that is, at almost every parameter.
    have hpos : ∀ᵐ p ∂π, 0 < p.1 := hπ ▸ ae_pos_fst_normalGammaMeasure m κ₀ α β
    filter_upwards [hL, hpos] with p hLp hp
    rw [hLp, pi_gaussianReal_eq_withDensity_prod_gaussianPDF
      fun _ ↦ (Real.toNNReal_pos.2 (inv_pos.2 hp)).ne', volume_pi]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((volume : Measure ℝ).ae_ne 0)] with p hp
    rcases hp.lt_or_gt with hp | hp
    · simp [gammaPDF_of_neg hp]
    · exact hc x _ hp _

/-- Without observations the posterior is the prior. -/
example [IsEmpty ι] (hκ₀ : 0 < κ₀) (hα : 0 < α) (hβ : 0 < β)
    {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π] {L : Kernel (ℝ × ℝ) (ι → ℝ)} [IsFiniteKernel L]
    (hπ : π = normalGammaMeasure m κ₀ α β)
    (hL : ∀ p, L p = Measure.pi fun _ ↦ gaussianReal p.2 (p.1⁻¹).toNNReal) :
    ∀ᵐ x ∂(L ∘ₘ π), (L†π) x = π := by
  have hsq : κ₀ * m ^ 2 - (κ₀ * m) ^ 2 / κ₀ = 0 := by field_simp; ring
  filter_upwards [posterior_normalGammaMeasure hκ₀ hα hβ hπ (.of_forall hL)] with x hx
  simpa [hπ, hsq, hκ₀.ne'] using hx

/-- One observation `x` under the prior with parameters `0, 1, 1, 1` gives the posterior with
parameters `x / 2, 2, 3 / 2, 1 + x ^ 2 / 4`. -/
example {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π] {L : Kernel (ℝ × ℝ) (Fin 1 → ℝ)}
    [IsFiniteKernel L] (hπ : π = normalGammaMeasure 0 1 1 1)
    (hL : ∀ p, L p = Measure.pi fun _ ↦ gaussianReal p.2 (p.1⁻¹).toNNReal) :
    ∀ᵐ x ∂(L ∘ₘ π), (L†π) x = normalGammaMeasure (x 0 / 2) 2 (3 / 2) (1 + x 0 ^ 2 / 4) := by
  filter_upwards [posterior_normalGammaMeasure one_pos one_pos one_pos hπ (.of_forall hL)] with x hx
  rw [hx]
  congr 1 <;> simp <;> ring

end TauCeti
