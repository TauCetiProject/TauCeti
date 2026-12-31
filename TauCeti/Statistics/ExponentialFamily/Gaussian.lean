/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Statistics.ExponentialFamily.MaximumLikelihood

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Statistics.ExponentialFamily.Pi

/-!
# The Gaussian natural exponential families

This file develops both the one-parameter Gaussian location family (known variance) and the
two-parameter Gaussian location–scale family (unknown mean and variance) as natural exponential
families.

For known variance `v > 0`, the real Gaussian law `gaussianReal m v` with identity statistic is a
minimal regular natural exponential family with natural parameter space `univ`, log partition
function `η ↦ m * η + v * η ^ 2 / 2`, mean map `η ↦ m + v * η`, and unique maximum likelihood
natural parameter `(t - m) / v` for every observation `t : ℝ`. Every observation is interior to the
convex hull of the support (`TauCeti.Probability.interior_convexHull_support_gaussianReal`).

For unknown mean and variance, an independent sample `x : ι → ℝ` of size `n = Fintype.card ι`
with base Lebesgue measure and canonical statistic `(T(x), S(x)) = (∑ i, x i, ∑ i, x i ^ 2)`
(packaged in `WithLp 2 (ℝ × ℝ)`) forms a regular natural exponential family. For `Nonempty ι`,
it is minimal with open natural parameter space `{p | p.snd < 0}` and log partition
function `p ↦ n * (log (π / -η₂) / 2 - η₁ ^ 2 / (4 * η₂))`. At natural parameter `p = (η₁, η₂)`
with `η₂ < 0`, the tilted law is the product of `N(-η₁ / (2 * η₂), -(2 * η₂)⁻¹)`, and conversely
the parameter `(m / v, -(2 * v)⁻¹)` realizes `N(m, v)^ι` for any `v > 0`. An observation
`q = (t, s)` admits a maximum likelihood natural parameter if and only if `t ^ 2 < n * s` (which
is the interior of the convex hull of the support of the pushed-forward Lebesgue measure), and the
maximizer is then unique.

## Main results

* `TauCeti.isMinimalExponentialFamily_gaussianReal_iff`,
  `TauCeti.naturalParameterSpace_gaussianReal`, `TauCeti.logPartition_gaussianReal`,
  `TauCeti.exponentialFamilyMeasure_gaussianReal`,
  `TauCeti.integral_exponentialFamilyMeasure_gaussianReal`,
  `TauCeti.isMaxOn_logLikelihood_gaussianReal_iff`: the known-variance Gaussian family.
* `TauCeti.naturalParameterSpace_volume_prodMk_sq`, `TauCeti.logPartition_volume_prodMk_sq`,
  `TauCeti.exponentialFamilyMeasure_volume_prodMk_sq`,
  `TauCeti.gaussianReal_eq_exponentialFamilyMeasure_volume_prodMk_sq`,
  `TauCeti.integral_exponentialFamilyMeasure_volume_prodMk_sq`,
  `MeasureTheory.Measure.isMinimalExponentialFamily_prodMk_sq`: single-observation two-parameter
  Gaussian family with statistic `x ↦ WithLp.toLp 2 (x, x ^ 2)`.
* `TauCeti.nonempty_interior_range_toLp_div_neg_inv`: a family of means and variances with nonempty
  interior has natural parameters `(m / v, -(2 * v)⁻¹)` with nonempty interior.
* `MeasureTheory.Measure.isMinimalExponentialFamily_sum_prodMk_sum_sq_iff`,
  `TauCeti.naturalParameterSpace_volume_sum_prodMk_sum_sq`,
  `TauCeti.naturalParameterSpace_volume_sum_prodMk_sum_sq_of_isEmpty`,
  `TauCeti.isOpen_naturalParameterSpace_volume_sum_prodMk_sum_sq`,
  `TauCeti.logPartition_volume_sum_prodMk_sum_sq`,
  `TauCeti.exponentialFamilyMeasure_volume_sum_prodMk_sum_sq`,
  `TauCeti.pi_gaussianReal_eq_exponentialFamilyMeasure_volume_sum_prodMk_sum_sq`,
  `TauCeti.integral_exponentialFamilyMeasure_volume_sum_prodMk_sum_sq`: finite-sample
  two-parameter Gaussian family with statistic `(∑ i, x i, ∑ i, x i ^ 2)`.
* `TauCeti.isMaxOn_logLikelihood_volume_sum_prodMk_sum_sq_iff`,
  `MeasureTheory.Measure.interior_convexHull_support_map_sum_prodMk_sum_sq`,
  `MeasureTheory.Measure.interior_convexHull_support_map_prodMk_sq`: exact maximum likelihood
  characterization and the interior of the convex hull of the pushed-forward support for any
  open-positive measure.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9, 1986,
  Chapter 1 and Theorem 5.5.
* M. J. Schervish, *Theory of Statistics*, Springer, 1995, Theorem 2.64.

The known-variance development and its likelihood characterization follow the structure of
`TauCeti.Statistics.ExponentialFamily.Poisson`.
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
  constructor
  · intro h
    by_contra! hv
    have hv0 : v = 0 := nonpos_iff_eq_zero.mp hv
    exact isMinimalExponentialFamily_iff.mp h 1 one_ne_zero m
      (by simp [hv0, gaussianReal_zero_var])
  · intro hv
    have _ : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv.ne'
    exact (gaussianReal m v).isMinimalExponentialFamily_id_of_nullSingletonClass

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

/-- The mean map of the known-variance real Gaussian exponential family is `η ↦ m + v * η`. -/
theorem integral_exponentialFamilyMeasure_gaussianReal (m : ℝ) (v : ℝ≥0) (η : ℝ) :
    ∫ x, x ∂exponentialFamilyMeasure (gaussianReal m v) id η = m + v * η := by
  rw [exponentialFamilyMeasure_gaussianReal, integral_id_gaussianReal]

/-- For positive known variance `v`, every observation `t` has a unique maximum likelihood
natural parameter `(t - m) / v`. -/
theorem isMaxOn_logLikelihood_gaussianReal_iff (hv : 0 < v) :
    IsMaxOn (fun ζ ↦ ζ * t - logPartition (gaussianReal m v) id ζ) univ η ↔ η = (t - m) / v := by
  have he := isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq
    (ν := gaussianReal m v) (T := id) (η := η) (t := t) (by simp)
  simp only [naturalParameterSpace_gaussianReal, id_eq, mul_comm t, RCLike.inner_apply,
    conj_trivial, integral_exponentialFamilyMeasure_gaussianReal] at he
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

/-- Completing the square for the Gaussian exponential weight `exp (η₁ x + η₂ x²)` when
`η₂ ≠ 0`. -/
private theorem exp_inner_toLp_prodMk_sq {p : WithLp 2 (ℝ × ℝ)}
    (h : p.snd ≠ 0) (x : ℝ) :
    exp ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫ =
      exp (-p.fst ^ 2 / (4 * p.snd)) *
        exp (-(-p.snd) * (x + p.fst / (2 * p.snd)) ^ 2) := by
  rw [WithLp.prod_inner_apply, ← exp_add]
  congr 1
  simp only [Real.inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]
  field_simp
  ring

/-- The natural parameter space of a single real observation with Lebesgue base measure and
canonical statistic `(x, x²)` is the open lower half-plane `{p | p.snd < 0}`. -/
@[simp]
theorem naturalParameterSpace_volume_prodMk_sq :
    naturalParameterSpace (volume : Measure ℝ) (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) =
      {p | p.snd < 0} := by
  ext p
  set η₁ := p.fst
  set η₂ := p.snd
  simp only [mem_naturalParameterSpace, mem_ofPred_eq]
  constructor
  · intro hint
    have hinner (x : ℝ) : ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫ = η₁ * x + η₂ * x ^ 2 := by
      simp [WithLp.prod_inner_apply, η₁, η₂, mul_comm]
    simp_rw [hinner] at hint
    by_contra! hη₂
    -- On `Ioi 0` (when `0 ≤ η₁`) or `Iio 0` (when `η₁ < 0`), the exponent is nonnegative,
    -- so `exp (η₁ * x + η₂ * x ^ 2) ≥ 1` on a set of infinite Lebesgue measure.
    have hinf (s : Set ℝ) (hs : volume s = ∞) (hnn : ∀ x ∈ s, 0 ≤ η₁ * x + η₂ * x ^ 2) : False :=
      ((measure_mono fun x hx ↦ one_le_exp (hnn x hx)).trans_lt
        (hint.measure_ge_lt_top one_pos)).ne hs
    rcases le_or_gt 0 η₁ with hη₁ | hη₁
    · exact hinf (Ioi 0) Real.volume_Ioi fun x hx ↦
        add_nonneg (mul_nonneg hη₁ (mem_Ioi.mp hx).le) (mul_nonneg hη₂ (sq_nonneg x))
    · exact hinf (Iio 0) Real.volume_Iio fun x hx ↦
        add_nonneg (mul_nonneg_of_nonpos_of_nonpos hη₁.le (mem_Iio.mp hx).le)
          (mul_nonneg hη₂ (sq_nonneg x))
  · intro hη₂
    simp_rw [exp_inner_toLp_prodMk_sq hη₂.ne]
    exact ((integrable_exp_neg_mul_sq (neg_pos.mpr hη₂)).comp_add_right
      (η₁ / (2 * η₂))).const_mul _

/-- The log partition function of a single observation with Lebesgue base measure and statistic
`(x, x²)` at a natural parameter `p = (η₁, η₂)` with `η₂ < 0`. -/
@[simp]
theorem logPartition_volume_prodMk_sq {p : WithLp 2 (ℝ × ℝ)} (hp : p.snd < 0) :
    logPartition (volume : Measure ℝ) (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) p =
      log (π / -p.snd) / 2 - p.fst ^ 2 / (4 * p.snd) := by
  rw [logPartition_def]
  simp_rw [exp_inner_toLp_prodMk_sq hp.ne]
  rw [integral_const_mul, integral_add_right_eq_self (fun x ↦ exp (-(-p.snd) * x ^ 2)),
    integral_gaussian (-p.snd),
    log_mul (exp_pos _).ne' (sqrt_pos.mpr (div_pos pi_pos (neg_pos.mpr hp))).ne',
    log_exp, log_sqrt (div_pos pi_pos (neg_pos.mpr hp)).le]
  ring

/-- At `p = (η₁, η₂)` with `η₂ < 0`, tilting Lebesgue measure by `η₁ x + η₂ x²` produces the
Gaussian law `N(-η₁ / (2 η₂), -(2 η₂)⁻¹)`. -/
@[simp]
theorem exponentialFamilyMeasure_volume_prodMk_sq {p : WithLp 2 (ℝ × ℝ)}
    (hp : p.snd < 0) :
    exponentialFamilyMeasure (volume : Measure ℝ) (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) p =
      gaussianReal (-p.fst / (2 * p.snd)) (-(2 * p.snd))⁻¹.toNNReal := by
  set η₁ := p.fst
  set η₂ := p.snd
  have hint : Integrable (fun x : ℝ ↦ exp (η₂ * x ^ 2)) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (neg_pos.mpr hp)
  have hinner : (fun x : ℝ ↦ ⟪p, WithLp.toLp 2 (x, x ^ 2)⟫) =
      (fun x ↦ η₂ * x ^ 2) + (η₁ * ·) := by
    funext x
    simp [WithLp.prod_inner_apply, η₁, η₂, mul_comm, add_comm]
  rw [exponentialFamilyMeasure_def, hinner, ← tilted_tilted hint,
    volume_tilted_mul_sq hp, gaussianReal_tilted_mul]
  congr 1
  rw [zero_add, Real.coe_toNNReal _ (inv_nonneg.mpr (by linarith))]
  have _ : η₂ ≠ 0 := hp.ne
  field_simp

/-- For any mean `m` and positive variance `v`, `gaussianReal m v` is realized in the
two-parameter Gaussian exponential family at the natural parameter `(m / v, -(2 * v)⁻¹)`. -/
theorem gaussianReal_eq_exponentialFamilyMeasure_volume_prodMk_sq (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    gaussianReal m v =
      exponentialFamilyMeasure (volume : Measure ℝ) (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2))
        (WithLp.toLp 2 (m / v, -(2 * (v : ℝ))⁻¹)) := by
  have _ : (0 : ℝ) < v := by exact_mod_cast hv
  have hp : (WithLp.toLp 2 (m / (v : ℝ), -(2 * (v : ℝ))⁻¹)).snd < 0 := by
    simp only [WithLp.toLp_snd]
    exact neg_lt_zero.mpr (by positivity)
  rw [exponentialFamilyMeasure_volume_prodMk_sq hp]
  congr 1
  · simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    field_simp
  · apply NNReal.coe_injective
    simp only [WithLp.toLp_snd]
    have hval : (-(2 * -(2 * (v : ℝ))⁻¹))⁻¹ = v := by field_simp
    rw [Real.coe_toNNReal _ (hval.symm ▸ v.coe_nonneg), hval]

/-- The passage from mean and variance to the natural parameters of
`gaussianReal_eq_exponentialFamilyMeasure_volume_prodMk_sq` preserves nonempty interior: if the
pairs `(m θ, v θ)` fill a set with nonempty interior in `ℝ × ℝ≥0`, then so do the natural
parameters `(m θ / v θ, -(2 * v θ)⁻¹)` of the indices `θ` with `0 < v θ`. -/
theorem nonempty_interior_range_toLp_div_neg_inv {Θ : Type*} {m : Θ → ℝ} {v : Θ → ℝ≥0}
    (h : (interior (range fun θ ↦ (m θ, v θ))).Nonempty) :
    (interior (range fun θ : {θ // 0 < v θ} ↦
      WithLp.toLp 2 (m θ / (v θ : ℝ), -(2 * (v θ : ℝ))⁻¹))).Nonempty := by
  -- The inverse reparametrization, from natural parameters to mean and variance.
  let ψ : WithLp 2 (ℝ × ℝ) → ℝ × ℝ≥0 :=
    fun p ↦ (-p.fst / (2 * p.snd), (-(2 * p.snd))⁻¹.toNNReal)
  have hψ : ContinuousOn ψ {p | p.snd < 0} := by
    have hne (p : WithLp 2 (ℝ × ℝ)) (hp : p ∈ {p : WithLp 2 (ℝ × ℝ) | p.snd < 0}) :
        2 * p.snd ≠ 0 := mul_ne_zero two_ne_zero (ne_of_lt hp)
    exact ((by fun_prop : Continuous fun p : WithLp 2 (ℝ × ℝ) ↦ -p.fst).continuousOn.div
      (by fun_prop) hne).prodMk (continuous_real_toNNReal.comp_continuousOn
        (ContinuousOn.inv₀ (by fun_prop) fun p hp ↦ neg_ne_zero.mpr (hne p hp)))
  obtain ⟨⟨a, w⟩, haw, hw⟩ : (interior (range fun θ ↦ (m θ, v θ)) ∩ {q | 0 < q.2}).Nonempty := by
    have hd : Dense {q : ℝ × ℝ≥0 | 0 < q.2} := by
      have h0 : {q : ℝ × ℝ≥0 | 0 < q.2} = univ ×ˢ Ioi 0 := by ext; simp
      rw [h0]
      exact dense_univ.prod (dense_iff_closure_eq.mpr (by simp))
    exact hd.inter_open_nonempty _ isOpen_interior h
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  refine ⟨WithLp.toLp 2 (a / (w : ℝ), -(2 * (w : ℝ))⁻¹), mem_interior.mpr ⟨_, ?_,
    hψ.isOpen_inter_preimage (t := interior (range fun θ ↦ (m θ, v θ)))
      (isOpen_lt (by fun_prop) continuous_const) isOpen_interior, ?_, ?_⟩⟩
  · rintro p ⟨hp, hpR⟩
    obtain ⟨θ, hθ⟩ := interior_subset hpR
    have hp' : p.snd < 0 := hp
    have hpos : 0 < (-(2 * p.snd))⁻¹ := inv_pos.mpr (by linarith)
    have hm : m θ = -p.fst / (2 * p.snd) := congrArg Prod.fst hθ
    have hv : v θ = (-(2 * p.snd))⁻¹.toNNReal := congrArg Prod.snd hθ
    have hv' : (v θ : ℝ) = (-(2 * p.snd))⁻¹ := by rw [hv, Real.coe_toNNReal _ hpos.le]
    have _ : p.snd ≠ 0 := hp'.ne
    refine ⟨⟨θ, hv ▸ Real.toNNReal_pos.mpr hpos⟩, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · simp only [hm, hv', WithLp.ofLp_fst]
      field_simp
    · simp only [hv', WithLp.ofLp_snd]
      field_simp
  · simp only [mem_ofPred_eq, WithLp.toLp_snd]
    exact neg_lt_zero.mpr (by positivity)
  · have hψa : ψ (WithLp.toLp 2 (a / (w : ℝ), -(2 * (w : ℝ))⁻¹)) = (a, w) := by
      refine Prod.ext ?_ (NNReal.coe_injective ?_)
      · simp only [ψ, WithLp.toLp_fst, WithLp.toLp_snd]
        field_simp
      · have hval : (-(2 * -(2 * (w : ℝ))⁻¹))⁻¹ = w := by field_simp
        simp only [ψ, WithLp.toLp_snd, hval, Real.toNNReal_coe]
    rwa [mem_preimage, hψa]

/-- The mean map of the single-observation two-parameter Gaussian exponential family at
`p = (η₁, η₂)` with `η₂ < 0`. -/
theorem integral_exponentialFamilyMeasure_volume_prodMk_sq {p : WithLp 2 (ℝ × ℝ)}
    (hp : p.snd < 0) :
    ∫ x : ℝ, WithLp.toLp 2 (x, x ^ 2)
        ∂exponentialFamilyMeasure (volume : Measure ℝ)
          (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) p =
      WithLp.toLp 2
        (-p.fst / (2 * p.snd),
          (-(2 * p.snd))⁻¹ + (p.fst / (2 * p.snd)) ^ 2) := by
  rw [exponentialFamilyMeasure_volume_prodMk_sq hp]
  set m := -p.fst / (2 * p.snd)
  set v := (-(2 * p.snd))⁻¹.toNNReal
  have hT : Integrable (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) (gaussianReal m v) :=
    integrable_toLp_prodMk_sq_gaussianReal m v
  apply WithLp.ofLp_injective
  ext
  · rw [WithLp.ofLp_fst, fst_integral_withLp hT, WithLp.ofLp_toLp]
    simp_rw [WithLp.toLp_fst]
    exact integral_id_gaussianReal
  · rw [WithLp.ofLp_snd, snd_integral_withLp hT, WithLp.ofLp_toLp]
    simp_rw [WithLp.toLp_snd]
    rw [Probability.integral_sq_gaussianReal,
      Real.coe_toNNReal _ (inv_nonneg.mpr (by linarith))]
    simp only [m, neg_div, neg_sq]

/-- Any measure on `ℝ` positive on nonempty open sets generates a minimal two-parameter
exponential family for the quadratic statistic `x ↦ WithLp.toLp 2 (x, x ^ 2)`. -/
@[simp]
theorem _root_.MeasureTheory.Measure.isMinimalExponentialFamily_prodMk_sq
    (ν : Measure ℝ) [ν.IsOpenPosMeasure] :
    IsMinimalExponentialFamily ν (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) := by
  rw [isMinimalExponentialFamily_iff]
  intro u hu c hc
  have hcont : Continuous fun x : ℝ ↦ ⟪u, WithLp.toLp 2 (x, x ^ 2)⟫ := by
    simp_rw [WithLp.prod_inner_apply, Real.inner_apply]
    fun_prop
  have heq : ∀ x : ℝ, ⟪u, WithLp.toLp 2 (x, x ^ 2)⟫ = c :=
    congrFun ((hcont.ae_eq_iff_eq ν continuous_const).mp hc)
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

/-- Any measure on `ι → ℝ` positive on nonempty open sets generates a minimal two-parameter
exponential family for `(∑ i, x i, ∑ i, x i ^ 2)` if and only if `ι` is nonempty. In particular,
this applies to `volume` and to finite products of σ-finite full-support measures on `ℝ`. -/
@[simp]
theorem _root_.MeasureTheory.Measure.isMinimalExponentialFamily_sum_prodMk_sum_sq_iff
    (μ : Measure (ι → ℝ)) [μ.IsOpenPosMeasure] :
    IsMinimalExponentialFamily μ
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) ↔
      Nonempty ι := by
  classical
  constructor
  · intro h
    by_contra! hempty
    have hne : WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) ≠ 0 := fun h0 ↦ by
      have := congrArg WithLp.fst h0
      simp at this
    exact isMinimalExponentialFamily_iff.mp h _ hne 0 (ae_of_all _ fun x ↦ by simp)
  · rintro ⟨i₀⟩
    rw [isMinimalExponentialFamily_iff]
    intro u hu c hc
    have hcont : Continuous fun x : ι → ℝ ↦
        ⟪u, WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)⟫ := by
      simp_rw [WithLp.prod_inner_apply, Real.inner_apply]
      fun_prop
    have heq : ∀ x : ι → ℝ, ⟪u, WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)⟫ = c :=
      congrFun ((hcont.ae_eq_iff_eq μ continuous_const).mp hc)
    refine isMinimalExponentialFamily_iff.mp
      (volume : Measure ℝ).isMinimalExponentialFamily_prodMk_sq u hu c (ae_of_all _ fun y ↦ ?_)
    simpa [apply_ite (· ^ 2), Pi.single_apply] using heq (Pi.single i₀ y)

/-- Tilting Lebesgue measure on `ι → ℝ` by `η₁ ∑ xᵢ + η₂ ∑ xᵢ²` with `η₂ < 0` produces the i.i.d.
Gaussian product law `N(-η₁ / (2 η₂), -(2 η₂)⁻¹)^ι`. -/
@[simp]
theorem exponentialFamilyMeasure_volume_sum_prodMk_sum_sq {p : WithLp 2 (ℝ × ℝ)}
    (hp : p.snd < 0) :
    exponentialFamilyMeasure (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) p =
      Measure.pi fun _ : ι ↦
        gaussianReal (-p.fst / (2 * p.snd)) (-(2 * p.snd))⁻¹.toNNReal := by
  simp_rw [volume_pi, prod_mk_sum, WithLp.toLp_sum]
  rw [exponentialFamilyMeasure_pi_sum (fun _ : ι ↦ (volume : Measure ℝ))
    (fun _ x ↦ WithLp.toLp 2 (x, x ^ 2))]
  simp only [exponentialFamilyMeasure_volume_prodMk_sq hp]

/-- For any mean `m` and positive variance `v`, the i.i.d. Gaussian sample law `N(m, v)^ι` is
realized in the two-parameter Gaussian exponential family at `(m / v, -(2 * v)⁻¹)`. -/
theorem pi_gaussianReal_eq_exponentialFamilyMeasure_volume_sum_prodMk_sum_sq (m : ℝ) {v : ℝ≥0}
    (hv : 0 < v) :
    (Measure.pi fun _ : ι ↦ gaussianReal m v) =
      exponentialFamilyMeasure (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))
        (WithLp.toLp 2 (m / v, -(2 * (v : ℝ))⁻¹)) := by
  simp_rw [volume_pi, prod_mk_sum, WithLp.toLp_sum]
  rw [exponentialFamilyMeasure_pi_sum (fun _ : ι ↦ (volume : Measure ℝ))
    (fun _ x ↦ WithLp.toLp 2 (x, x ^ 2))]
  simp only [gaussianReal_eq_exponentialFamilyMeasure_volume_prodMk_sq m hv]

/-- For a nonempty sample index `ι`, the natural parameter space of the two-parameter Gaussian
family is the open lower half-plane `{p | p.snd < 0}`. -/
@[simp]
theorem naturalParameterSpace_volume_sum_prodMk_sum_sq [Nonempty ι] :
    naturalParameterSpace (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) =
      {p | p.snd < 0} := by
  simp_rw [volume_pi, prod_mk_sum, WithLp.toLp_sum]
  rw [naturalParameterSpace_pi_sum (volume : Measure ℝ) (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)),
    naturalParameterSpace_volume_prodMk_sq]

/-- For an empty sample index, every parameter lies in the natural parameter space. -/
theorem naturalParameterSpace_volume_sum_prodMk_sum_sq_of_isEmpty [IsEmpty ι] :
    naturalParameterSpace (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) = univ := by
  simp_rw [volume_pi, prod_mk_sum, WithLp.toLp_sum]
  rw [naturalParameterSpace_pi_sum_of_neZero (fun _ : ι ↦ (volume : Measure ℝ))
    (fun _ x ↦ WithLp.toLp 2 (x, x ^ 2))]
  simp

/-- The two-parameter Gaussian exponential family is regular: its natural parameter space is
open for every finite sample index `ι`. -/
theorem isOpen_naturalParameterSpace_volume_sum_prodMk_sum_sq :
    IsOpen (naturalParameterSpace (volume : Measure (ι → ℝ))
      (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [naturalParameterSpace_volume_sum_prodMk_sum_sq_of_isEmpty]
    exact isOpen_univ
  · rw [naturalParameterSpace_volume_sum_prodMk_sum_sq]
    exact isOpen_lt (WithLp.continuous_snd 2 ℝ ℝ) continuous_const

/-- The log partition function of the two-parameter Gaussian family for a sample of size
`n = Fintype.card ι` at `p = (η₁, η₂)` with `η₂ < 0`. -/
@[simp]
theorem logPartition_volume_sum_prodMk_sum_sq {p : WithLp 2 (ℝ × ℝ)}
    (hp : p.snd < 0) :
    logPartition (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) p =
      Fintype.card ι * (log (π / -p.snd) / 2 - p.fst ^ 2 / (4 * p.snd)) := by
  simp_rw [volume_pi, prod_mk_sum, WithLp.toLp_sum]
  rw [logPartition_pi_sum (volume : Measure ℝ) (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)),
    logPartition_volume_prodMk_sq hp]

/-- The mean map of the two-parameter Gaussian exponential family for a sample of size
`n = Fintype.card ι` at `p = (η₁, η₂)` with `η₂ < 0`. -/
theorem integral_exponentialFamilyMeasure_volume_sum_prodMk_sum_sq {p : WithLp 2 (ℝ × ℝ)}
    (hp : p.snd < 0) :
    ∫ x : ι → ℝ, WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)
        ∂exponentialFamilyMeasure (volume : Measure (ι → ℝ))
          (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) p =
      WithLp.toLp 2
        (Fintype.card ι * (-p.fst / (2 * p.snd)),
          Fintype.card ι * ((-(2 * p.snd))⁻¹ + (p.fst / (2 * p.snd)) ^ 2)) := by
  have hT : Integrable (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2))
      (exponentialFamilyMeasure (volume : Measure ℝ)
        (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) p) := by
    rw [exponentialFamilyMeasure_volume_prodMk_sq hp]
    exact integrable_toLp_prodMk_sq_gaussianReal _ _
  simp_rw [volume_pi, prod_mk_sum, WithLp.toLp_sum]
  rw [integral_sum_exponentialFamilyMeasure_pi hT,
    integral_exponentialFamilyMeasure_volume_prodMk_sq hp]
  apply WithLp.ofLp_injective
  ext <;> simp [mul_add]

/-! ### Maximum likelihood and the support convex hull -/

/-- **Maximum likelihood in the two-parameter Gaussian family.** For a nonempty sample of size
`n = Fintype.card ι`, a natural parameter `p = (η₁, η₂)` with `η₂ < 0` maximizes the log
likelihood of `q = (t, s)` on the natural parameter space if and only if `t ^ 2 < n * s` and
`p = (n * t / (n * s - t ^ 2), -n ^ 2 / (2 * (n * s - t ^ 2)))`, corresponding to mean `t / n`
and variance `s / n - (t / n) ^ 2`. -/
theorem isMaxOn_logLikelihood_volume_sum_prodMk_sum_sq_iff [Nonempty ι] {p q : WithLp 2 (ℝ × ℝ)}
    (hp : p.snd < 0) :
    IsMaxOn (fun ζ ↦ ⟪ζ, q⟫ - logPartition (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) ζ)
        {ζ | ζ.snd < 0} p ↔
      q.fst ^ 2 < (Fintype.card ι : ℝ) * q.snd ∧
        p = WithLp.toLp 2
          ((Fintype.card ι : ℝ) * q.fst / ((Fintype.card ι : ℝ) * q.snd - q.fst ^ 2),
          -((Fintype.card ι : ℝ) ^ 2) /
            (2 * ((Fintype.card ι : ℝ) * q.snd - q.fst ^ 2))) := by
  have hint : p ∈ interior (naturalParameterSpace (volume : Measure (ι → ℝ))
      (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))) := by
    rw [isOpen_naturalParameterSpace_volume_sum_prodMk_sum_sq.interior_eq,
      naturalParameterSpace_volume_sum_prodMk_sum_sq]
    exact hp
  have he := isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq (t := q) hint
  rw [naturalParameterSpace_volume_sum_prodMk_sum_sq,
    integral_exponentialFamilyMeasure_volume_sum_prodMk_sum_sq hp] at he
  rw [he]
  set n : ℝ := (Fintype.card ι : ℝ)
  set η₁ := p.fst
  set η₂ := p.snd
  have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  have _ : 0 < -(2 * η₂) := by linarith
  have hne : η₂ ≠ 0 := hp.ne
  rw [← (WithLp.ofLp_injective (p := 2) (V := ℝ × ℝ)).eq_iff, WithLp.ofLp_toLp, Prod.ext_iff]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
  constructor
  · rintro ⟨ht, hs⟩
    have hD : n * q.snd - q.fst ^ 2 = n ^ 2 / -(2 * η₂) := by
      rw [← ht, ← hs]; field_simp; ring
    refine ⟨sub_pos.mp (by rw [hD]; positivity), ?_⟩
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_toLp, Prod.ext_iff]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
    exact ⟨by rw [hD, ← ht]; field_simp; ring, by rw [hD]; field_simp; ring⟩
  · rintro ⟨hD, hp_eq⟩
    have _ : 0 < n * q.snd - q.fst ^ 2 := sub_pos.mpr hD
    have hη₁ : η₁ = n * q.fst / (n * q.snd - q.fst ^ 2) := by
      simpa only [η₁, WithLp.toLp_fst] using congrArg WithLp.fst hp_eq
    have hη₂ : η₂ = -n ^ 2 / (2 * (n * q.snd - q.fst ^ 2)) := by
      simpa only [η₂, WithLp.toLp_snd] using congrArg WithLp.snd hp_eq
    exact ⟨by rw [hη₁, hη₂]; field_simp, by rw [hη₁, hη₂]; field_simp; ring⟩

/-- The interior of the convex hull of the support of the pushed-forward Lebesgue measure under
`(∑ i, x i, ∑ i, x i ^ 2)` is the open epigraph `{(t, s) | t ^ 2 < n * s}` (strictly positive
sample variance; empty when `ι` is empty). -/
private theorem interior_convexHull_support_map_volume_sum_prodMk_sum_sq :
    interior (convexHull ℝ ((volume : Measure (ι → ℝ)).map
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))).support) =
      {q | q.fst ^ 2 < (Fintype.card ι : ℝ) * q.snd} := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have hmap : ((volume : Measure (ι → ℝ)).map
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))) = Measure.dirac 0 := by
      rw [volume_pi, Measure.pi_of_empty _ (0 : ι → ℝ),
        Measure.map_dirac' (by fun_prop)]
      simp [← WithLp.toLp_zero, ← Prod.mk_zero_zero]
    rw [hmap, Measure.support_dirac, closure_singleton, convexHull_singleton, interior_singleton]
    ext q
    simp [sq_nonneg]
  set T : (ι → ℝ) → WithLp 2 (ℝ × ℝ) := fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)
  have hT : Measurable T := by fun_prop
  have hne : (volume : Measure (ι → ℝ)).map T ≠ 0 :=
    (Measure.map_ne_zero_iff hT.aemeasurable).2 (NeZero.ne _)
  have hmin : IsMinimalExponentialFamily ((volume : Measure (ι → ℝ)).map T) id :=
    (isMinimalExponentialFamily_map_iff hT.aemeasurable).mpr
      ((volume : Measure (ι → ℝ)).isMinimalExponentialFamily_sum_prodMk_sum_sq_iff.mpr ‹_›)
  have hNne : (naturalParameterSpace ((volume : Measure (ι → ℝ)).map T) id).Nonempty := by
    rw [naturalParameterSpace_map hT.aemeasurable, naturalParameterSpace_volume_sum_prodMk_sum_sq]
    exact ⟨WithLp.toLp 2 (0, -1), by simp⟩
  ext q
  rw [← exists_isMaxOn_logLikelihood_iff_mem_interior_convexHull_support _ hne hmin hNne,
    naturalParameterSpace_map hT.aemeasurable, logPartition_map hT.aemeasurable,
    naturalParameterSpace_volume_sum_prodMk_sum_sq]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hmax⟩
    exact ((isMaxOn_logLikelihood_volume_sum_prodMk_sum_sq_iff hp).mp hmax).1
  · intro hlt
    set n : ℝ := (Fintype.card ι : ℝ)
    have _ : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
    have _ : 0 < n * q.snd - q.fst ^ 2 := sub_pos.mpr hlt
    let p := WithLp.toLp 2
      (n * q.fst / (n * q.snd - q.fst ^ 2),
        -n ^ 2 / (2 * (n * q.snd - q.fst ^ 2)))
    have hp : p.snd < 0 := by
      simp only [p, WithLp.toLp_snd, neg_div]
      exact neg_lt_zero.mpr (by positivity)
    exact ⟨p, hp, (isMaxOn_logLikelihood_volume_sum_prodMk_sum_sq_iff hp).mpr ⟨hlt, rfl⟩⟩

/-- For any measure on `ι → ℝ` positive on nonempty open sets, the interior of the convex hull of
the support of its pushforward under `(∑ i, x i, ∑ i, x i ^ 2)` is the open epigraph
`{(t, s) | t ^ 2 < n * s}`, where `n = Fintype.card ι` (empty when `ι` is empty). -/
theorem _root_.MeasureTheory.Measure.interior_convexHull_support_map_sum_prodMk_sum_sq
    (μ : Measure (ι → ℝ)) [μ.IsOpenPosMeasure] :
    interior (convexHull ℝ (μ.map
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))).support) =
      {q | q.fst ^ 2 < (Fintype.card ι : ℝ) * q.snd} := by
  have hT : Continuous fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2) := by fun_prop
  rw [Measure.support_map_eq_closure_range μ Measure.support_eq_univ hT,
    ← Measure.support_map_eq_closure_range volume Measure.support_eq_univ hT]
  exact interior_convexHull_support_map_volume_sum_prodMk_sum_sq

/-- For any measure on `ℝ` positive on nonempty open sets, the interior of the convex hull of the
support of its pushforward onto the parabola `x ↦ (x, x²)` is the open region
`{(t, s) | t ^ 2 < s}` above the parabola. -/
theorem _root_.MeasureTheory.Measure.interior_convexHull_support_map_prodMk_sq
    (ν : Measure ℝ) [ν.IsOpenPosMeasure] :
    interior (convexHull ℝ (ν.map (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2))).support) =
      {q | q.fst ^ 2 < q.snd} := by
  have hrange : range (fun x : Unit → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) =
      range (fun x : ℝ ↦ WithLp.toLp 2 (x, x ^ 2)) := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x (), by simp⟩
    · rintro ⟨x, rfl⟩
      exact ⟨fun _ ↦ x, by simp⟩
  have h := (volume : Measure (Unit → ℝ)).interior_convexHull_support_map_sum_prodMk_sum_sq
  rw [Measure.support_map_eq_closure_range _ Measure.support_eq_univ (by fun_prop), hrange] at h
  rw [Measure.support_map_eq_closure_range ν Measure.support_eq_univ (by fun_prop)]
  simpa using h

end FiniteSample

end TauCeti
