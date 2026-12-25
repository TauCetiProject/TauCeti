/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Statistics.Completeness.Basic
public import TauCeti.Statistics.ExponentialFamily.MaximumLikelihood
public import TauCeti.Statistics.Sufficiency.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Convex.FiniteMean
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Support
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Statistics.ExponentialFamily.Completeness
import TauCeti.Statistics.ExponentialFamily.Sufficiency

/-!
# The Gaussian natural exponential families

This file develops both the one-parameter Gaussian location family (known variance) and the
two-parameter Gaussian location–scale family (unknown mean and variance) as natural exponential
families.

For known variance `v > 0`, the real Gaussian law `gaussianReal m v` with identity statistic is a
minimal regular natural exponential family with natural parameter space `univ`, log partition
function `η ↦ m * η + v * η ^ 2 / 2`, mean map `η ↦ m + v * η`, and unique maximum likelihood
natural parameter `(t - m) / v` for every observation `t : ℝ`.

For unknown mean and variance, an independent sample `x : ι → ℝ` of size `n = Fintype.card ι`
with base Lebesgue measure and canonical statistic `(T(x), S(x)) = (∑ i, x i, ∑ i, x i ^ 2)`
(packaged in `WithLp 2 (ℝ × ℝ)`) forms a regular natural exponential family. For `Nonempty ι`,
it is minimal with open natural parameter space `{p | (WithLp.ofLp p).2 < 0}` and log partition
function `p ↦ n * (log (π / -η₂) / 2 - η₁ ^ 2 / (4 * η₂))`. At natural parameter `p = (η₁, η₂)`
with `η₂ < 0`, the tilted law is the product of `N(-η₁ / (2 * η₂), -(2 * η₂)⁻¹)`, and conversely
the parameter `(m / v, -(2 * v)⁻¹)` realizes `N(m, v)^ι` for any `v > 0`. An observation
`q = (t, s)` admits a maximum likelihood natural parameter if and only if `t ^ 2 < n * s` (which
is the interior of the convex hull of the support of the pushed-forward Lebesgue measure), and the
maximizer is then unique. Moreover, the canonical statistic `(∑ i, x i, ∑ i, x i ^ 2)` is
sufficient for every family of i.i.d. Gaussian laws (including zero variance) and complete for
the two-parameter Gaussian family.

## Main results

* `TauCeti.isMinimalExponentialFamily_gaussianReal_iff`,
  `TauCeti.naturalParameterSpace_gaussianReal`, `TauCeti.logPartition_gaussianReal`,
  `TauCeti.exponentialFamilyMeasure_gaussianReal`,
  `TauCeti.isMaxOn_logLikelihood_gaussianReal_iff`: the known-variance Gaussian family.
* `TauCeti.naturalParameterSpace_volume_sq`, `TauCeti.logPartition_volume_sq`,
  `TauCeti.exponentialFamilyMeasure_volume_sq`,
  `TauCeti.exponentialFamilyMeasure_volume_sq_gaussianParam`,
  `TauCeti.isMinimalExponentialFamily_volume_sq`: single-observation two-parameter Gaussian
  family with statistic `x ↦ WithLp.toLp 2 (x, x ^ 2)`.
* `TauCeti.isMinimalExponentialFamily_volume_sum_sq_iff`,
  `TauCeti.naturalParameterSpace_volume_sum_sq`,
  `TauCeti.isOpen_naturalParameterSpace_volume_sum_sq`,
  `TauCeti.logPartition_volume_sum_sq`, `TauCeti.exponentialFamilyMeasure_volume_sum_sq`,
  `TauCeti.exponentialFamilyMeasure_volume_sum_sq_gaussianParam`: finite-sample two-parameter
  Gaussian family with statistic `(∑ i, x i, ∑ i, x i ^ 2)`.
* `TauCeti.integral_sum_sq_pi_gaussianReal`: mean of the canonical statistic under `N(m, v)^ι`.
* `TauCeti.isMaxOn_logLikelihood_volume_sum_sq_iff`,
  `TauCeti.interior_convexHull_support_map_volume_sum_sq`,
  `TauCeti.interior_convexHull_support_map_volume_sq`: exact maximum likelihood characterization
  and the interior of the convex hull of the support.
* `TauCeti.isSufficientStatistic_sum_sq_pi_gaussianReal`,
  `TauCeti.isCompleteStatistic_sum_sq_pi_gaussianReal_pos`,
  `TauCeti.isCompleteStatistic_sum_sq_pi_gaussianReal`: sufficiency and completeness of
  `(∑ i, x i, ∑ i, x i ^ 2)`.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9, 1986,
  Chapter 1 and Theorem 5.5.
* M. J. Schervish, *Theory of Statistics*, Springer, 1995, §2.2 and §2.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

open Probability

/-! ### One-parameter Gaussian natural exponential family (known variance) -/

section KnownVariance

variable {m η t : ℝ} {v : ℝ≥0}

/-- The one-parameter real Gaussian family with known variance `v` is minimal if and only if
`0 < v`. -/
@[simp]
theorem isMinimalExponentialFamily_gaussianReal_iff (m : ℝ) (v : ℝ≥0) :
    IsMinimalExponentialFamily (gaussianReal m v) id ↔ 0 < v := by
  rw [isMinimalExponentialFamily_iff]
  constructor
  · intro h
    by_contra! hv
    have hv0 : v = 0 := nonpos_iff_eq_zero.mp hv
    exact h 1 one_ne_zero m (by simp [hv0, gaussianReal_zero_var])
  · intro hv u hu c hc
    have heq : EqOn (fun x : ℝ ↦ ⟪u, id x⟫) (fun _ ↦ c) (gaussianReal m v).support :=
      Measure.eqOn_support_of_ae_eq (by fun_prop) continuous_const hc
    rw [support_gaussianReal, ite_eq_right hv.ne'] at heq
    have h0 := heq (mem_univ (0 : ℝ))
    have h1 := heq (mem_univ (1 : ℝ))
    simp only [id_eq, Real.inner_apply, mul_zero, mul_one] at h0 h1
    exact hu (h1.trans h0.symm)

/-- Every real natural parameter is admissible for a real Gaussian reference law, so the
known-variance Gaussian family is regular. -/
@[simp]
theorem naturalParameterSpace_gaussianReal (m : ℝ) (v : ℝ≥0) :
    naturalParameterSpace (gaussianReal m v) id = univ :=
  (naturalParameterSpace_eq_integrableExpSet _).trans integrableExpSet_id_gaussianReal

/-- The log partition function of `gaussianReal m v` is `η ↦ m * η + v * η ^ 2 / 2`. -/
@[simp]
theorem logPartition_gaussianReal (m : ℝ) (v : ℝ≥0) :
    logPartition (gaussianReal m v) id = fun η ↦ m * η + v * η ^ 2 / 2 := by
  funext η
  rw [logPartition_eq_cgf]
  exact cgf_gaussianReal (HasLaw.id (μ := gaussianReal m v)) η

/-- Tilting `gaussianReal m v` by `η` shifts its mean by `v * η`. -/
@[simp]
theorem exponentialFamilyMeasure_gaussianReal (m : ℝ) (v : ℝ≥0) (η : ℝ) :
    exponentialFamilyMeasure (gaussianReal m v) id η = gaussianReal (m + v * η) v := by
  simp [exponentialFamilyMeasure_def, mul_comm _ η, gaussianReal_tilted_mul]

/-- For positive known variance `v`, every observation `t` has a unique maximum likelihood
natural parameter `(t - m) / v`. -/
theorem isMaxOn_logLikelihood_gaussianReal_iff (hv : 0 < v) :
    IsMaxOn (fun ζ ↦ ζ * t - logPartition (gaussianReal m v) id ζ) univ η ↔ η = (t - m) / v := by
  have he := isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq
    (ν := gaussianReal m v) (T := id) (η := η) (t := t) (by simp)
  simp only [naturalParameterSpace_gaussianReal, id_eq, mul_comm t, RCLike.inner_apply,
    conj_trivial, exponentialFamilyMeasure_gaussianReal, integral_id_gaussianReal] at he
  rw [he]
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv.ne'
  constructor
  · rintro rfl
    field_simp
    ring
  · rintro rfl
    field_simp
    ring

end KnownVariance

/-! ### Single-observation two-parameter Gaussian natural exponential family -/

section SingleObservation

/-- The natural parameter space of a single real observation with Lebesgue base measure and
canonical statistic `(x, x²)` is the open lower half-plane `{p | p.2 < 0}`. -/
@[simp]
theorem naturalParameterSpace_volume_sq :
    naturalParameterSpace (volume : Measure ℝ) (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) =
      {p | (WithLp.ofLp p).2 < 0} := by
  ext p
  set η₁ := (WithLp.ofLp p).1
  set η₂ := (WithLp.ofLp p).2
  have hinner (x : ℝ) : ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫ = η₁ * x + η₂ * x ^ 2 := by
    simp [WithLp.prod_inner_apply, η₁, η₂, mul_comm]
  simp only [mem_naturalParameterSpace, hinner, mem_ofPred_eq]
  constructor
  · intro hint
    by_contra! hη₂
    -- On `Ioi 0` (when `0 ≤ η₁`) or `Iio 0` (when `η₁ < 0`), the exponent is nonnegative,
    -- so `exp (η₁ * x + η₂ * x ^ 2) ≥ 1` on a set of infinite Lebesgue measure.
    have hinf (s : Set ℝ) (hsm : MeasurableSet s) (hs : volume s = ∞)
        (hnn : ∀ x ∈ s, 0 ≤ η₁ * x + η₂ * x ^ 2) : False := by
      have hle : ∫⁻ _ in s, (1 : ℝ≥0∞) ∂volume ≤
          ∫⁻ x in s, ‖exp (η₁ * x + η₂ * x ^ 2)‖ₑ ∂volume := by
        refine setLIntegral_mono' hsm fun x hx ↦ ?_
        rw [Real.eNorm_eq_ofReal (exp_pos _).le, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_exp (hnn x hx))
      rw [setLIntegral_one, hs] at hle
      exact (lt_top_iff_ne_top.mp hint.integrableOn.2) (top_unique hle)
    rcases le_or_gt 0 η₁ with hη₁ | hη₁
    · exact hinf (Ioi 0) measurableSet_Ioi Real.volume_Ioi fun x hx ↦
        add_nonneg (mul_nonneg hη₁ (mem_Ioi.mp hx).le) (mul_nonneg hη₂ (sq_nonneg x))
    · exact hinf (Iio 0) measurableSet_Iio Real.volume_Iio fun x hx ↦
        add_nonneg (mul_nonneg_of_nonpos_of_nonpos hη₁.le (mem_Iio.mp hx).le)
          (mul_nonneg hη₂ (sq_nonneg x))
  · intro hη₂
    have hne : η₂ ≠ 0 := hη₂.ne
    have hsq (x : ℝ) : exp (η₁ * x + η₂ * x ^ 2) =
        exp (-η₁ ^ 2 / (4 * η₂)) * exp (-(-η₂) * (x + η₁ / (2 * η₂)) ^ 2) := by
      rw [← exp_add]
      congr 1
      field_simp
      ring
    simp_rw [hsq]
    exact ((integrable_exp_neg_mul_sq (neg_pos.mpr hη₂)).comp_add_right
      (η₁ / (2 * η₂))).const_mul _

/-- The log partition function of a single observation with Lebesgue base measure and statistic
`(x, x²)` at a natural parameter `p = (η₁, η₂)` with `η₂ < 0`. -/
theorem logPartition_volume_sq {p : WithLp 2 (ℝ × ℝ)} (hp : (WithLp.ofLp p).2 < 0) :
    logPartition (volume : Measure ℝ) (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) p =
      log (π / -(WithLp.ofLp p).2) / 2 - (WithLp.ofLp p).1 ^ 2 / (4 * (WithLp.ofLp p).2) := by
  have hne : (WithLp.ofLp p).2 ≠ 0 := hp.ne
  have hsq (x : ℝ) : exp ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫ =
      exp (-(WithLp.ofLp p).1 ^ 2 / (4 * (WithLp.ofLp p).2)) *
        exp (-(-(WithLp.ofLp p).2) * (x + (WithLp.ofLp p).1 / (2 * (WithLp.ofLp p).2)) ^ 2) := by
    rw [WithLp.prod_inner_apply, ← exp_add]
    congr 1
    simp only [Real.inner_apply]
    field_simp
    ring
  rw [logPartition_def]
  simp_rw [hsq]
  rw [integral_const_mul, integral_add_right_eq_self (fun x ↦ exp (-(-(WithLp.ofLp p).2) * x ^ 2)),
    integral_gaussian (-(WithLp.ofLp p).2),
    log_mul (exp_pos _).ne' (sqrt_pos.mpr (div_pos pi_pos (neg_pos.mpr hp))).ne',
    log_exp, log_sqrt (div_pos pi_pos (neg_pos.mpr hp)).le]
  ring

/-- At `p = (η₁, η₂)` with `η₂ < 0`, tilting Lebesgue measure by `η₁ x + η₂ x²` produces the
Gaussian law `N(-η₁ / (2 η₂), -(2 η₂)⁻¹)`. -/
theorem exponentialFamilyMeasure_volume_sq {p : WithLp 2 (ℝ × ℝ)} (hp : (WithLp.ofLp p).2 < 0) :
    exponentialFamilyMeasure (volume : Measure ℝ) (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) p =
      gaussianReal (-(WithLp.ofLp p).1 / (2 * (WithLp.ofLp p).2))
        (-(2 * (WithLp.ofLp p).2))⁻¹.toNNReal := by
  set m : ℝ := -(WithLp.ofLp p).1 / (2 * (WithLp.ofLp p).2)
  set v : ℝ≥0 := (-(2 * (WithLp.ofLp p).2))⁻¹.toNNReal
  have hvpos : 0 < -(2 * (WithLp.ofLp p).2) := by linarith
  have hvcoe : (v : ℝ) = (-(2 * (WithLp.ofLp p).2))⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr hvpos.le)
  have hvne : v ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero, hvcoe]
    exact inv_ne_zero hvpos.ne'
  have hpdf (x : ℝ) : gaussianPDF m v x =
      ENNReal.ofReal ((√(2 * π * v))⁻¹ * exp ((WithLp.ofLp p).1 ^ 2 / (4 * (WithLp.ofLp p).2)) *
        exp ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫) := by
    rw [gaussianPDF, gaussianPDFReal]
    congr 1
    rw [mul_assoc _ (exp _) (exp _), ← exp_add]
    congr 2
    rw [WithLp.prod_inner_apply]
    simp only [Real.inner_apply, m, hvcoe]
    have hne : (WithLp.ofLp p).2 ≠ 0 := hp.ne
    field_simp
    ring
  rw [exponentialFamilyMeasure_def, gaussianReal_of_var_ne_zero m hvne]
  have hwd : (volume : Measure ℝ).withDensity (gaussianPDF m v) =
      (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal
        ((√(2 * π * v))⁻¹ * exp ((WithLp.ofLp p).1 ^ 2 / (4 * (WithLp.ofLp p).2)) *
          exp ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫)) := by
    congr 1
    exact funext hpdf
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal
      ((√(2 * π * v))⁻¹ * exp ((WithLp.ofLp p).1 ^ 2 / (4 * (WithLp.ofLp p).2)) *
        exp ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫))) := by
    rw [← hwd, ← gaussianReal_of_var_ne_zero m hvne]
    infer_instance
  rw [hwd]
  exact Measure.tilted_eq_withDensity_of_isProbabilityMeasure (by fun_prop)

/-- For any mean `m` and positive variance `v`, the natural parameter `(m / v, -(2 * v)⁻¹)`
recovers `gaussianReal m v` in the two-parameter Gaussian exponential family. -/
theorem exponentialFamilyMeasure_volume_sq_gaussianParam (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    exponentialFamilyMeasure (volume : Measure ℝ) (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2))
        (WithLp.toLp 2 (m / v, -(2 * (v : ℝ))⁻¹)) =
      gaussianReal m v := by
  have _ : (0 : ℝ) < v := by exact_mod_cast hv
  have hp : (WithLp.ofLp (WithLp.toLp 2 (m / (v : ℝ), -(2 * (v : ℝ))⁻¹))).2 < 0 :=
    neg_lt_zero.mpr (by positivity)
  rw [exponentialFamilyMeasure_volume_sq hp]
  congr 1
  · field_simp
  · apply NNReal.coe_injective
    have hval : (-(2 * -(2 * (v : ℝ))⁻¹))⁻¹ = v := by field_simp
    rw [Real.coe_toNNReal _ (hval.symm ▸ v.coe_nonneg), hval]

/-- The single-observation two-parameter Gaussian family is minimal. -/
theorem isMinimalExponentialFamily_volume_sq :
    IsMinimalExponentialFamily (volume : Measure ℝ) (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) := by
  rw [isMinimalExponentialFamily_iff]
  intro u hu c hc
  have hcont : Continuous fun x : ℝ ↦ ⟪u, WithLp.toLp 2 (x, x ^ 2)⟫ := by
    simp_rw [WithLp.prod_inner_apply, Real.inner_apply]
    fun_prop
  have heq : ∀ x : ℝ, ⟪u, WithLp.toLp 2 (x, x ^ 2)⟫ = c :=
    congrFun ((hcont.ae_eq_iff_eq volume continuous_const).mp hc)
  have h0 := heq 0
  have h1 := heq 1
  have hm1 := heq (-1)
  simp only [WithLp.prod_inner_apply, Real.inner_apply, mul_zero, zero_pow two_ne_zero,
    add_zero, mul_one, one_pow, mul_neg, neg_sq] at h0 h1 hm1
  apply hu
  apply WithLp.ofLp_injective
  ext <;> simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero] <;> linarith

end SingleObservation

/-! ### Finite-sample two-parameter Gaussian natural exponential family -/

section FiniteSample

variable {ι : Type*} [Fintype ι]

private theorem inner_sum_sq_eq_sum (p : WithLp 2 (ℝ × ℝ)) (x : ι → ℝ) :
    ⟪p, WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)⟫ =
      ∑ i, ⟪p, WithLp.toLp 2 (x i, x i ^ 2)⟫ := by
  simp only [WithLp.prod_inner_apply, Real.inner_apply, Finset.mul_sum, Finset.sum_add_distrib]

private theorem measurable_toLp_sum_sq :
    Measurable fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2) :=
  ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
    ((continuous_finsetSum _ fun i _ ↦ continuous_apply i).prodMk
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2))).measurable

/-- The two-parameter Gaussian exponential family on `ι → ℝ` with canonical statistic
`(∑ i, x i, ∑ i, x i ^ 2)` is minimal if and only if `ι` is nonempty. -/
@[simp]
theorem isMinimalExponentialFamily_volume_sum_sq_iff :
    IsMinimalExponentialFamily (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) ↔
      Nonempty ι := by
  rw [isMinimalExponentialFamily_iff]
  constructor
  · intro h
    by_contra! hempty
    have hne : WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) ≠ 0 := fun h0 ↦ by
      have := congrArg (fun z ↦ (WithLp.ofLp z).1) h0
      simp at this
    exact h _ hne 0 (ae_of_all _ fun x ↦ by simp)
  · rintro ⟨i₀⟩ u hu c hc
    have hcont : Continuous fun x : ι → ℝ ↦ ⟪u, WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)⟫ := by
      simp_rw [inner_sum_sq_eq_sum, WithLp.prod_inner_apply, Real.inner_apply]
      fun_prop
    have heq : ∀ x : ι → ℝ, ⟪u, WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)⟫ = c :=
      congrFun ((hcont.ae_eq_iff_eq volume continuous_const).mp hc)
    classical
    have h0 := heq 0
    have h1 := heq (Pi.single (M := fun _ : ι ↦ ℝ) i₀ 1)
    have hm1 := heq (Pi.single (M := fun _ : ι ↦ ℝ) i₀ (-1))
    have hsq1 : ∑ i : ι, (Pi.single (M := fun _ : ι ↦ ℝ) i₀ 1 i) ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp
    have hsqm1 : ∑ i : ι, (Pi.single (M := fun _ : ι ↦ ℝ) i₀ (-1) i) ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp
    simp only [WithLp.prod_inner_apply, Real.inner_apply, Pi.zero_apply, zero_pow two_ne_zero,
      Finset.sum_const_zero, mul_zero, add_zero, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte, hsq1, hsqm1, mul_one, mul_neg] at h0 h1 hm1
    apply hu
    apply WithLp.ofLp_injective
    ext <;> simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero] <;> linarith

/-- Tilting Lebesgue measure on `ι → ℝ` by `η₁ ∑ xᵢ + η₂ ∑ xᵢ²` with `η₂ < 0` produces the i.i.d.
Gaussian product law `N(-η₁ / (2 η₂), -(2 η₂)⁻¹)^ι`. -/
theorem exponentialFamilyMeasure_volume_sum_sq {p : WithLp 2 (ℝ × ℝ)}
    (hp : (WithLp.ofLp p).2 < 0) :
    exponentialFamilyMeasure (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) p =
      Measure.pi fun _ : ι ↦
        gaussianReal (-(WithLp.ofLp p).1 / (2 * (WithLp.ofLp p).2))
          (-(2 * (WithLp.ofLp p).2))⁻¹.toNNReal := by
  rw [exponentialFamilyMeasure_def, volume_pi]
  simp_rw [inner_sum_sq_eq_sum]
  rw [← Measure.pi_tilted (fun _ : ι ↦ (volume : Measure ℝ))
    (fun _ x ↦ ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫)]
  congr 1
  funext _
  rw [← exponentialFamilyMeasure_def]
  exact exponentialFamilyMeasure_volume_sq hp

/-- For any mean `m` and positive variance `v`, the natural parameter `(m / v, -(2 * v)⁻¹)`
recovers the i.i.d. Gaussian sample law `N(m, v)^ι`. -/
theorem exponentialFamilyMeasure_volume_sum_sq_gaussianParam (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    exponentialFamilyMeasure (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))
        (WithLp.toLp 2 (m / v, -(2 * (v : ℝ))⁻¹)) =
      Measure.pi fun _ : ι ↦ gaussianReal m v := by
  rw [exponentialFamilyMeasure_def, volume_pi]
  simp_rw [inner_sum_sq_eq_sum]
  rw [← Measure.pi_tilted (fun _ : ι ↦ (volume : Measure ℝ))
    (fun _ x ↦ ⟪WithLp.toLp 2 (m / (v : ℝ), -(2 * (v : ℝ))⁻¹), WithLp.toLp 2 (x, x ^ 2)⟫)]
  congr 1
  funext _
  rw [← exponentialFamilyMeasure_def]
  exact exponentialFamilyMeasure_volume_sq_gaussianParam m hv

/-- For a nonempty sample index `ι`, the natural parameter space of the two-parameter Gaussian
family is the open lower half-plane `{p | p.2 < 0}`. -/
@[simp]
theorem naturalParameterSpace_volume_sum_sq [Nonempty ι] :
    naturalParameterSpace (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) =
      {p | (WithLp.ofLp p).2 < 0} := by
  ext p
  constructor
  · intro hp
    by_contra hnot
    have hnot' : p ∉ naturalParameterSpace (volume : Measure ℝ)
        (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) := by
      rwa [naturalParameterSpace_volume_sq]
    have h0 : (volume : Measure ℝ).tilted (fun x ↦ ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫) = 0 := by
      rw [← exponentialFamilyMeasure_def]
      exact exponentialFamilyMeasure_of_notMem hnot'
    have hpi : exponentialFamilyMeasure (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) p = 0 := by
      rw [exponentialFamilyMeasure_def, volume_pi]
      simp_rw [inner_sum_sq_eq_sum]
      rw [← Measure.pi_tilted (fun _ : ι ↦ (volume : Measure ℝ))
        (fun _ x ↦ ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫), ← Measure.measure_univ_eq_zero, Measure.pi_univ]
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [h0]; simp)
    have := isProbabilityMeasure_exponentialFamilyMeasure hp
    exact NeZero.ne _ hpi
  · intro hp
    rw [mem_naturalParameterSpace, volume_pi]
    simp_rw [inner_sum_sq_eq_sum, exp_sum]
    have h1 : Integrable (fun x : ℝ ↦ exp ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫) volume :=
      mem_naturalParameterSpace.mp (by simpa only [naturalParameterSpace_volume_sq] using hp)
    exact Integrable.fintype_prod fun _ ↦ h1

/-- For an empty sample index, every parameter lies in the natural parameter space. -/
theorem naturalParameterSpace_volume_sum_sq_of_isEmpty [IsEmpty ι] :
    naturalParameterSpace (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) = univ := by
  ext p
  simp [mem_naturalParameterSpace]

/-- The two-parameter Gaussian exponential family is regular: its natural parameter space is
open for every finite sample index `ι`. -/
theorem isOpen_naturalParameterSpace_volume_sum_sq :
    IsOpen (naturalParameterSpace (volume : Measure (ι → ℝ))
      (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [naturalParameterSpace_volume_sum_sq_of_isEmpty]
    exact isOpen_univ
  · rw [naturalParameterSpace_volume_sum_sq]
    exact isOpen_lt (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)) continuous_const

/-- The log partition function of the two-parameter Gaussian family for a sample of size
`n = Fintype.card ι` at `p = (η₁, η₂)` with `η₂ < 0`. -/
theorem logPartition_volume_sum_sq {p : WithLp 2 (ℝ × ℝ)} (hp : (WithLp.ofLp p).2 < 0) :
    logPartition (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) p =
      Fintype.card ι * (log (π / -(WithLp.ofLp p).2) / 2 -
        (WithLp.ofLp p).1 ^ 2 / (4 * (WithLp.ofLp p).2)) := by
  rw [logPartition_def, volume_pi]
  simp_rw [inner_sum_sq_eq_sum, exp_sum]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ ↦ exp ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫),
    log_pow, ← logPartition_def, logPartition_volume_sq hp]

/-- The mean of the canonical statistic `(∑ i, x i, ∑ i, x i ^ 2)` under an i.i.d. `N(m, v)`
sample of size `n = Fintype.card ι` is `(n * m, n * (v + m ^ 2))`. -/
theorem integral_sum_sq_pi_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x : ι → ℝ, WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal m v) =
      WithLp.toLp 2 (Fintype.card ι * m, Fintype.card ι * (v + m ^ 2)) := by
  have h1 (i : ι) : Integrable (fun x : ι → ℝ ↦ x i) (Measure.pi fun _ : ι ↦ gaussianReal m v) :=
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal m v) i).integrable_comp_of_integrable
      IsGaussian.integrable_id
  have h2 (i : ι) :
      Integrable (fun x : ι → ℝ ↦ x i ^ 2) (Measure.pi fun _ : ι ↦ gaussianReal m v) :=
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal m v) i).integrable_comp_of_integrable
      (memLp_id_gaussianReal 2).integrable_sq
  have hint1 : Integrable (fun x : ι → ℝ ↦ ∑ i, x i) (Measure.pi fun _ : ι ↦ gaussianReal m v) :=
    integrable_finsetSum _ fun i _ ↦ h1 i
  have hint2 :
      Integrable (fun x : ι → ℝ ↦ ∑ i, x i ^ 2) (Measure.pi fun _ : ι ↦ gaussianReal m v) :=
    integrable_finsetSum _ fun i _ ↦ h2 i
  have hcomm :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.integral_comp_comm
      (hint1.prodMk hint2)
  rw [ContinuousLinearEquiv.coe_coe] at hcomm
  simp only [WithLp.prodContinuousLinearEquiv_symm_apply] at hcomm
  rw [hcomm]
  congr 1
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (hint1.prodMk hint2)
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (hint1.prodMk hint2)
  have heval1 (i : ι) : ∫ x : ι → ℝ, x i ∂(Measure.pi fun _ : ι ↦ gaussianReal m v) = m := by
    simpa only [integral_id_gaussianReal] using
      integral_eval (μ := fun _ : ι ↦ gaussianReal m v) (i := i)
  have heval2 (i : ι) :
      ∫ x : ι → ℝ, x i ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal m v) = v + m ^ 2 :=
    (integral_comp_eval (μ := fun _ : ι ↦ gaussianReal m v) (i := i)
      (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)).trans (integral_sq_gaussianReal m v)
  refine Prod.ext ?_ ?_
  · rw [← ContinuousLinearMap.coe_fst' (R := ℝ) (M₁ := ℝ) (M₂ := ℝ), ← hfst]
    simp [integral_finsetSum _ fun i _ ↦ h1 i, heval1]
  · rw [← ContinuousLinearMap.coe_snd' (R := ℝ) (M₁ := ℝ) (M₂ := ℝ), ← hsnd]
    simp [integral_finsetSum _ fun i _ ↦ h2 i, heval2]
    ring

/-! ### Maximum likelihood and the support convex hull -/

/-- **Maximum likelihood in the two-parameter Gaussian family.** For a nonempty sample of size
`n = Fintype.card ι`, a natural parameter `p = (η₁, η₂)` with `η₂ < 0` maximizes the log
likelihood of `q = (t, s)` on the natural parameter space if and only if `t ^ 2 < n * s` and
`p = (n * t / (n * s - t ^ 2), -n ^ 2 / (2 * (n * s - t ^ 2)))`, corresponding to mean `t / n`
and variance `s / n - (t / n) ^ 2`. -/
theorem isMaxOn_logLikelihood_volume_sum_sq_iff [Nonempty ι] {p q : WithLp 2 (ℝ × ℝ)}
    (hp : (WithLp.ofLp p).2 < 0) :
    IsMaxOn (fun ζ ↦ ⟪ζ, q⟫ - logPartition (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) ζ)
        {ζ | (WithLp.ofLp ζ).2 < 0} p ↔
      (WithLp.ofLp q).1 ^ 2 < (Fintype.card ι : ℝ) * (WithLp.ofLp q).2 ∧
        p = WithLp.toLp 2
          ((Fintype.card ι : ℝ) * (WithLp.ofLp q).1 /
            ((Fintype.card ι : ℝ) * (WithLp.ofLp q).2 - (WithLp.ofLp q).1 ^ 2),
          -((Fintype.card ι : ℝ) ^ 2) /
            (2 * ((Fintype.card ι : ℝ) * (WithLp.ofLp q).2 - (WithLp.ofLp q).1 ^ 2))) := by
  have hint : p ∈ interior (naturalParameterSpace (volume : Measure (ι → ℝ))
      (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))) := by
    rw [isOpen_naturalParameterSpace_volume_sum_sq.interior_eq,
      naturalParameterSpace_volume_sum_sq]
    exact hp
  have he := isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq (t := q) hint
  rw [naturalParameterSpace_volume_sum_sq, exponentialFamilyMeasure_volume_sum_sq hp,
    integral_sum_sq_pi_gaussianReal] at he
  rw [he]
  set n : ℝ := (Fintype.card ι : ℝ)
  set η₁ := (WithLp.ofLp p).1
  set η₂ := (WithLp.ofLp p).2
  have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  have hvpos : 0 < -(2 * η₂) := by linarith
  have hvcoe : ((-(2 * η₂))⁻¹.toNNReal : ℝ) = (-(2 * η₂))⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr hvpos.le)
  have hne : η₂ ≠ 0 := hp.ne
  rw [hvcoe, ← (WithLp.ofLp_injective (p := 2) (V := ℝ × ℝ)).eq_iff, WithLp.ofLp_toLp,
    Prod.ext_iff]
  constructor
  · rintro ⟨ht, hs⟩
    have hD : n * (WithLp.ofLp q).2 - (WithLp.ofLp q).1 ^ 2 = n ^ 2 / -(2 * η₂) := by
      rw [← ht, ← hs]; field_simp; ring
    refine ⟨sub_pos.mp (by rw [hD]; positivity), ?_⟩
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_toLp, Prod.ext_iff]
    exact ⟨by rw [hD, ← ht]; field_simp; ring, by rw [hD]; field_simp; ring⟩
  · rintro ⟨hD, hp_eq⟩
    have _ : 0 < n * (WithLp.ofLp q).2 - (WithLp.ofLp q).1 ^ 2 := sub_pos.mpr hD
    have hη₁ : η₁ = n * (WithLp.ofLp q).1 / (n * (WithLp.ofLp q).2 - (WithLp.ofLp q).1 ^ 2) := by
      simpa only [η₁] using congrArg (fun z ↦ (WithLp.ofLp z).1) hp_eq
    have hη₂ : η₂ = -n ^ 2 / (2 * (n * (WithLp.ofLp q).2 - (WithLp.ofLp q).1 ^ 2)) := by
      simpa only [η₂] using congrArg (fun z ↦ (WithLp.ofLp z).2) hp_eq
    exact ⟨by rw [hη₁, hη₂]; field_simp, by rw [hη₁, hη₂]; field_simp; ring⟩

/-- The interior of the convex hull of the support of the pushed-forward Lebesgue measure under
`(∑ i, x i, ∑ i, x i ^ 2)` is the open epigraph `{(t, s) | t ^ 2 < n * s}` (strictly positive
sample variance; empty when `ι` is empty). -/
theorem interior_convexHull_support_map_volume_sum_sq :
    interior (convexHull ℝ ((volume : Measure (ι → ℝ)).map
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))).support) =
      {q | (WithLp.ofLp q).1 ^ 2 < (Fintype.card ι : ℝ) * (WithLp.ofLp q).2} := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have hmap : ((volume : Measure (ι → ℝ)).map
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))) = Measure.dirac 0 := by
      rw [volume_pi, Measure.pi_of_empty _ (0 : ι → ℝ), Measure.map_dirac' measurable_toLp_sum_sq]
      simp [← WithLp.toLp_zero, ← Prod.mk_zero_zero]
    rw [hmap, Measure.support_dirac, closure_singleton, convexHull_singleton, interior_singleton]
    ext q
    simp [sq_nonneg]
  set T : (ι → ℝ) → WithLp 2 (ℝ × ℝ) := fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)
  have hT : Measurable T := measurable_toLp_sum_sq
  have hne : (volume : Measure (ι → ℝ)).map T ≠ 0 :=
    (Measure.map_ne_zero_iff hT.aemeasurable).2 (NeZero.ne _)
  have hmin : IsMinimalExponentialFamily ((volume : Measure (ι → ℝ)).map T) id := by
    rw [isMinimalExponentialFamily_iff]
    intro u hu c hc
    rw [ae_map_iff hT.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)] at hc
    exact isMinimalExponentialFamily_iff.mp
      (isMinimalExponentialFamily_volume_sum_sq_iff.mpr ‹Nonempty ι›) u hu c hc
  have hNne : (naturalParameterSpace ((volume : Measure (ι → ℝ)).map T) id).Nonempty := by
    rw [naturalParameterSpace_map hT.aemeasurable, naturalParameterSpace_volume_sum_sq]
    exact ⟨WithLp.toLp 2 (0, -1), by simp⟩
  ext q
  rw [← exists_isMaxOn_logLikelihood_iff_mem_interior_convexHull_support _ hne hmin hNne,
    naturalParameterSpace_map hT.aemeasurable, logPartition_map hT.aemeasurable,
    naturalParameterSpace_volume_sum_sq]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hmax⟩
    exact ((isMaxOn_logLikelihood_volume_sum_sq_iff hp).mp hmax).1
  · intro hlt
    set n : ℝ := (Fintype.card ι : ℝ)
    have _ : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
    have _ : 0 < n * (WithLp.ofLp q).2 - (WithLp.ofLp q).1 ^ 2 := sub_pos.mpr hlt
    let p := WithLp.toLp 2
      (n * (WithLp.ofLp q).1 / (n * (WithLp.ofLp q).2 - (WithLp.ofLp q).1 ^ 2),
        -n ^ 2 / (2 * (n * (WithLp.ofLp q).2 - (WithLp.ofLp q).1 ^ 2)))
    have hp : (WithLp.ofLp p).2 < 0 := by
      simp only [p, neg_div]
      exact neg_lt_zero.mpr (by positivity)
    exact ⟨p, hp, (isMaxOn_logLikelihood_volume_sum_sq_iff hp).mpr ⟨hlt, rfl⟩⟩

/-- The interior of the convex hull of the support of Lebesgue measure pushed forward onto the
parabola `x ↦ (x, x²)` is the open region `{(t, s) | t ^ 2 < s}` above the parabola. -/
theorem interior_convexHull_support_map_volume_sq :
    interior (convexHull ℝ ((volume : Measure ℝ).map
        (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2))).support) =
      {q | (WithLp.ofLp q).1 ^ 2 < (WithLp.ofLp q).2} := by
  have hmap : ((volume : Measure (Unit → ℝ)).map
      (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))) =
      (volume : Measure ℝ).map (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) := by
    have hmp : (volume : Measure (Unit → ℝ)).map (MeasurableEquiv.funUnique Unit ℝ) = volume :=
      (MeasureTheory.volume_preserving_funUnique Unit ℝ).map_eq
    have hmeas : Measurable fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2) :=
      ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
        (continuous_id.prodMk (continuous_id.pow 2))).measurable
    rw [← hmp, Measure.map_map hmeas (MeasurableEquiv.funUnique Unit ℝ).measurable]
    congr 1
    funext x
    simp
  have h := interior_convexHull_support_map_volume_sum_sq (ι := Unit)
  rw [hmap] at h
  simpa using h

/-! ### Sufficiency and completeness of `(∑ i, x i, ∑ i, x i ^ 2)` -/

/-- For at least two independent Gaussian observations of positive variance, the event where the
sample variance vanishes (`(∑ xᵢ)² = n ∑ xᵢ²`, i.e., all observations coincide) has probability
zero. -/
private theorem measure_pi_gaussianReal_sum_sq_eq_zero (h2 : 1 < Fintype.card ι) (m : ℝ)
    {v : ℝ≥0} (hv : 0 < v) :
    (Measure.pi fun _ : ι ↦ gaussianReal m v)
      {x : ι → ℝ | (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2} = 0 := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card h2
  have hsub : {x : ι → ℝ | (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2} ⊆
      {x : ι → ℝ | x i = x j} := by
    intro x hx
    have hsum0 : ∑ k : ι, (x k - finiteMean ℝ x) ^ 2 = 0 := by
      have _ : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
      rw [sum_sub_finiteMean_sq x 0]
      simp only [sub_zero, finiteMean_eq_inv_smul_sum, smul_eq_mul]
      have hx' : (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2 := hx
      field_simp
      linarith
    have hconst : ∀ k : ι, x k = finiteMean ℝ x := fun k ↦ sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 k (Finset.mem_univ k)
    exact (hconst i).trans (hconst j).symm
  refine measure_mono_null hsub ?_
  have hac : (Measure.pi fun _ : ι ↦ gaussianReal m v) ≪ volume := by
    rw [← exponentialFamilyMeasure_volume_sum_sq_gaussianParam m hv, exponentialFamilyMeasure_def]
    exact tilted_absolutelyContinuous _ _
  refine hac ?_
  let S : Submodule ℝ (ι → ℝ) :=
    LinearMap.ker ((LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) -
      LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)
  have hS : S ≠ ⊤ := by
    intro htop
    classical
    have hmem : Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ) ∈ S := htop.symm ▸ Submodule.mem_top
    simp [S, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at hmem
  have hSet : {x : ι → ℝ | x i = x j} = (S : Set (ι → ℝ)) := by
    ext x
    simp [S, sub_eq_zero]
  rw [hSet]
  exact Measure.addHaar_submodule volume S hS

/-- Sufficiency of `(∑ i, x i, ∑ i, x i ^ 2)` for i.i.d. Gaussian laws when `ι` has at least two
elements, obtained by overriding the positive-variance exponential-family disintegration kernel on
the boundary `{t ^ 2 = n * s}` with the point mass at the constant sample. -/
private theorem isSufficientStatistic_sum_sq_pi_gaussianReal_nontrivial [Nontrivial ι]
    {Θ : Type*} (m : Θ → ℝ) (v : Θ → ℝ≥0) :
    IsSufficientStatistic (fun θ ↦ Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ))
      (fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
  let T : (ι → ℝ) → WithLp 2 (ℝ × ℝ) := fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)
  have hT : Measurable T := measurable_toLp_sum_sq
  have hsuf_pos : IsSufficientStatistic
      (fun θ : ℝ × {w : ℝ≥0 // 0 < w} ↦ Measure.pi fun _ : ι ↦ gaussianReal θ.1 θ.2) T :=
    (volume : Measure (ι → ℝ)).isSufficientStatistic_exponentialFamilyMeasure hT
      (fun θ ↦ WithLp.toLp 2 (θ.1 / θ.2, -(2 * (θ.2 : ℝ))⁻¹))
      fun θ ↦ (exponentialFamilyMeasure_volume_sum_sq_gaussianParam θ.1 θ.2.property).symm
  obtain ⟨_, K₀, hK₀, hdis₀⟩ := isSufficientStatistic_def.mp hsuf_pos
  let B : Set (WithLp 2 (ℝ × ℝ)) :=
    {q | (WithLp.ofLp q).1 ^ 2 = (Fintype.card ι : ℝ) * (WithLp.ofLp q).2}
  have hB : MeasurableSet B :=
    measurableSet_eq_fun
      ((measurable_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).measurable).pow_const 2)
      (measurable_const.mul (measurable_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).measurable))
  let d : WithLp 2 (ℝ × ℝ) → ι → ℝ := fun q _ ↦ (WithLp.ofLp q).1 / Fintype.card ι
  have hd : Measurable d :=
    Measurable.of_eval fun _ ↦
      (measurable_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).measurable).div_const _
  let K : Kernel (WithLp 2 (ℝ × ℝ)) (ι → ℝ) := Kernel.piecewise hB (Kernel.deterministic d hd) K₀
  refine isSufficientStatistic_def.mpr ⟨hT, K, inferInstance, fun θ ↦ ?_⟩
  by_cases hv : v θ = 0
  · have hpi : (Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ)) =
        Measure.dirac (fun _ : ι ↦ m θ) := by
      simp [hv, gaussianReal_zero_var, Measure.pi_dirac]
    rw [hpi, Measure.map_dirac' (hT.prodMk measurable_id'), Measure.map_dirac' hT,
      Measure.dirac_compProd]
    have hmem : T (fun _ : ι ↦ m θ) ∈ B := by simp [B, T, mul_pow]; ring
    have hd_eq : d (T (fun _ : ι ↦ m θ)) = fun _ ↦ m θ := by
      ext _
      simp [d, T, mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).mpr Fintype.card_ne_zero)]
    rw [Kernel.piecewise_apply, ite_eq_left hmem, Kernel.deterministic_apply, hd_eq,
      Measure.map_dirac' (measurable_const.prodMk measurable_id')]
  · have hvpos : 0 < v θ := pos_iff_ne_zero.mpr hv
    have hnull : ((Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ)).map T) B = 0 := by
      rw [Measure.map_apply hT hB]
      exact measure_pi_gaussianReal_sum_sq_eq_zero Fintype.one_lt_card (m θ) hvpos
    have hae : K =ᵐ[(Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ)).map T] K₀ := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with q hq
      rw [Kernel.piecewise_apply, ite_eq_right hq]
    rw [Measure.compProd_congr hae]
    exact hdis₀ (m θ, ⟨v θ, hvpos⟩)

/-- The canonical statistic `(∑ i, x i, ∑ i, x i ^ 2)` is sufficient for every family of i.i.d.
Gaussian laws on `ι → ℝ`, including laws of variance zero. -/
theorem isSufficientStatistic_sum_sq_pi_gaussianReal {Θ : Type*} (m : Θ → ℝ) (v : Θ → ℝ≥0) :
    IsSufficientStatistic (fun θ ↦ Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ))
      (fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
  rcases subsingleton_or_nontrivial ι with _ | _
  · refine (isSufficientStatistic_id _).comp_of_ae_leftInverse measurable_toLp_sum_sq
      (d := fun q _ ↦ (WithLp.ofLp q).1) (Measurable.of_eval fun _ ↦
        measurable_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).measurable)
      fun _ ↦ ae_of_all _ fun x ↦ by
        ext i
        simp only [Function.comp_apply, WithLp.ofLp_toLp]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ absurd (Subsingleton.elim j i) hj)
          (fun h ↦ absurd (Finset.mem_univ i) h)]
  · exact isSufficientStatistic_sum_sq_pi_gaussianReal_nontrivial m v

/-- The canonical statistic `(∑ i, x i, ∑ i, x i ^ 2)` is complete for the two-parameter
Gaussian sample family with positive variance. -/
theorem isCompleteStatistic_sum_sq_pi_gaussianReal_pos :
    IsCompleteStatistic
      (fun θ : ℝ × {v : ℝ≥0 // 0 < v} ↦ Measure.pi fun _ : ι ↦ gaussianReal θ.1 θ.2)
      (fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
  rw [isCompleteStatistic_iff]
  intro g hg hzero θ
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa only [Measure.pi_of_empty _ (0 : ι → ℝ), integral_dirac, ae_dirac_eq,
      Filter.eventually_pure] using (hzero θ).2
  have hU : {p : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp p).2 < 0} ⊆
      naturalParameterSpace (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
    rw [naturalParameterSpace_volume_sum_sq]
  have hUopen : IsOpen {p : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp p).2 < 0} :=
    isOpen_lt (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)) continuous_const
  have hc := isCompleteStatistic_exponentialFamilyMeasure
    (ν := (volume : Measure (ι → ℝ)))
    (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))
    {p | (WithLp.ofLp p).2 < 0} (fun hne ↦ by rwa [hUopen.interior_eq]) hU
  have hparam : (WithLp.ofLp (WithLp.toLp 2 (θ.1 / (θ.2 : ℝ), -(2 * (θ.2 : ℝ))⁻¹))).2 < 0 := by
    have hv : (0 : ℝ) < θ.2 := by exact_mod_cast θ.2.property
    exact neg_lt_zero.mpr (by positivity)
  rw [← exponentialFamilyMeasure_volume_sum_sq_gaussianParam θ.1 θ.2.property]
  refine (isCompleteStatistic_iff.mp hc) g hg ?_ ⟨_, hparam⟩
  intro p
  have hp : (WithLp.ofLp p.val).2 < 0 := p.property
  rw [exponentialFamilyMeasure_volume_sum_sq hp]
  have hv : 0 < (-(2 * (WithLp.ofLp p.val).2))⁻¹.toNNReal := by
    rw [Real.toNNReal_pos]
    exact inv_pos.mpr (by linarith)
  exact hzero (-(WithLp.ofLp p.val).1 / (2 * (WithLp.ofLp p.val).2), ⟨_, hv⟩)

/-- The canonical statistic `(∑ i, x i, ∑ i, x i ^ 2)` is complete for the full two-parameter
Gaussian sample family `ℝ × ℝ≥0` (including zero variance). -/
theorem isCompleteStatistic_sum_sq_pi_gaussianReal :
    IsCompleteStatistic
      (fun θ : ℝ × ℝ≥0 ↦ Measure.pi fun _ : ι ↦ gaussianReal θ.1 θ.2)
      (fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
  rw [isCompleteStatistic_iff]
  intro g hg hzero ⟨m, v⟩
  by_cases hv : v = 0
  · subst hv
    simpa only [gaussianReal_zero_var, Measure.pi_dirac, integral_dirac, ae_dirac_eq,
      Filter.eventually_pure] using (hzero (m, 0)).2
  · exact (isCompleteStatistic_iff.mp isCompleteStatistic_sum_sq_pi_gaussianReal_pos) g hg
      (fun p ↦ hzero (p.1, p.2.val)) (m, ⟨v, pos_iff_ne_zero.mpr hv⟩)

end FiniteSample

end TauCeti
