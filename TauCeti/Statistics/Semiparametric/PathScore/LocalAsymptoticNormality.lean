/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Statistics.Semiparametric.PathScore.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.InformationTheory.Hellinger.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.Probability.ProductMeasure.SumLogExpansion

/-!
# Local asymptotic normality along a differentiable path

Let `t ↦ Q t` be a path of probability measures that is differentiable in quadratic mean from the
right at `0`, with score `g` (`MeasureTheory.Measure.HasPathScore`). For a sample `x` of size `n`
from `P = Q 0`, the log likelihood ratio of `Q (1 / √n)` against `P` is

`∑ i, log (dQ_{1/√n}/dP (x i)) = n^{-1/2} ∑ i, g (x i) - ‖g‖² / 2 + o(1)`

in probability under `P`. By the central limit theorem the right-hand side is asymptotically
normal with mean `-‖g‖² / 2` and variance `‖g‖²`, which is the reason for the name.

The proof applies the expansion `TauCeti.tendstoInProbability_sum_two_mul_log_one_add_sub` to
`W n = 2 (√(dQ_t/dP) - 1)`, `t = 1 / √n`. Differentiability in quadratic mean gives `√n W n → g` in
`L²(P)`. The means are `∫ W n dP = -‖√q_t - √q_0‖²` in `L²` of the reference measure, the squared
Hellinger distance of `Q t` and `P`, which is `‖g‖² / (4 n)` to first order.

For the Gaussian shift `Q t = N(t, 1)`, with score `g x = x`, the expansion holds without remainder:
the log likelihood ratio of a sample is `n^{-1/2} ∑ i, x i - 1 / 2`.

## Main results

* `MeasureTheory.Measure.HasPathScore.tendstoInProbability_sum_log_rnDeriv_sub`: the expansion for
  a score given as a function.
* `MeasureTheory.Measure.tendstoInProbabilityZero_logLikelihoodRatio_path`: the expansion for a
  score in `L²(P)`, in terms of its norm.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 7.2,
  pp. 94–95, and Lemma 25.14, p. 363.
* B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
  `CKSD/Asymptotics/LAN/LeCam.lean`, a formalization for models with positive
  densities.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {Q : ℝ → Measure X} {g : X → ℝ}

/-- The normalized increments `2 √n (√(dQ_t/dQ_0) - 1)`, `t = 1 / √n`, converge to the score in
`L²(Q 0)`. -/
private theorem HasPathScore.tendsto_eLpNorm_sqrt_rnDeriv [SigmaFinite ν]
    [∀ t, IsProbabilityMeasure (Q t)] (h : HasPathScore ν Q g) :
    Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n *
      (2 * (√((Q (√n)⁻¹).rnDeriv (Q 0) x).toReal - 1))) - g) 2 (Q 0)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hb := ENNReal.Tendsto.const_mul (a := 2) (h.tendsto.comp ht) (.inr ENNReal.ofNat_ne_top)
  rw [mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n h0
  have hconst : 2 * (ENNReal.ofReal ((√(n : ℝ))⁻¹)⁻¹ * eLpNorm (pathRemainder ν Q g (√n)⁻¹) 2 ν) =
      eLpNorm ((2 * √(n : ℝ)) • pathRemainder ν Q g (√n)⁻¹) 2 ν := by
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity), inv_inv,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
  rw [Function.comp_apply, hconst, ← eLpNorm_sqrt_toReal_rnDeriv_smul (h.absolutelyContinuous 0)]
  refine eLpNorm_mono_ae ?_ ?_
  · refine (aestronglyMeasurable_sqrt_toReal_rnDeriv_smul_iff (h.absolutelyContinuous 0)).2 ?_
    exact (((measurable_sqrt_toReal_rnDeriv _ _).sub_const 1).const_mul 2 |>.const_mul
      _).aestronglyMeasurable.sub h.memLp.aestronglyMeasurable
  filter_upwards [ae_sqrt_toReal_rnDeriv_mul_sqrt_toReal_rnDeriv
    (Q (√n)⁻¹) (Q 0) ν] with x hx
  by_cases hx0 : (Q 0).rnDeriv ν x = 0
  · simp only [hx0, ENNReal.toReal_zero, Real.sqrt_zero, zero_smul, norm_zero, norm_nonneg]
  refine le_of_eq (congrArg _ ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pathRemainder_apply, ← hx hx0]
  field_simp

/-- The integral `∫ √(dQ_t/dQ_0) dQ_0` is the Hellinger affinity of `Q t` and `Q 0`, since `ν`
dominates both. -/
private theorem HasPathScore.integral_sqrt_rnDeriv [SigmaFinite ν] [∀ t, IsProbabilityMeasure (Q t)]
    (h : HasPathScore ν Q g) (t : ℝ) :
    ∫ x, √((Q t).rnDeriv (Q 0) x).toReal ∂Q 0 = TauCeti.hellingerAffinity (Q t) (Q 0) := by
  rw [TauCeti.hellingerAffinity_eq_integral (h.absolutelyContinuous t) (h.absolutelyContinuous 0),
    ← integral_toReal_rnDeriv_mul (h.absolutelyContinuous 0)]
  refine integral_congr_ae ?_
  filter_upwards [ae_sqrt_toReal_rnDeriv_mul_sqrt_toReal_rnDeriv (Q t) (Q 0) ν] with x hx
  rw [Real.sqrt_mul ENNReal.toReal_nonneg]
  by_cases h0 : (Q 0).rnDeriv ν x = 0
  · simp [h0]
  · rw [← hx h0, mul_right_comm, Real.mul_self_sqrt ENNReal.toReal_nonneg]

/-- The means of the increments `2 (√(dQ_t/dQ_0) - 1)`, `t = 1 / √n`, are `-‖g‖² / (4 n)` to first
order. Mean zero of the score would only give `o(1 / √n)`. -/
private theorem HasPathScore.tendsto_mul_integral_sqrt_rnDeriv [SigmaFinite ν]
    [∀ t, IsProbabilityMeasure (Q t)] (h : HasPathScore ν Q g) :
    Tendsto (fun n : ℕ ↦ n * ∫ x, 2 * (√((Q (√n)⁻¹).rnDeriv (Q 0) x).toReal - 1) ∂Q 0) atTop
      (𝓝 (-(∫ x, g x ^ 2 ∂Q 0) / 4)) := by
  set S := fun t ↦ (memLp_two_sqrt_toReal_rnDeriv (Q t) ν).toLp
  set G := h.memLp_mul_sqrt.toLp
  have ht : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  -- `‖(S t - S 0) / t‖² → ‖G / 2‖² = ‖g‖² / 4` as `t ↓ 0`
  have hd := h.hasDerivWithinAt_toLp_sqrt
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)] at hd
  have hlim := ((hd.comp ht).norm.pow 2).neg
  have hG : ‖G‖ ^ 2 = ∫ x, g x ^ 2 ∂Q 0 := by
    rw [← integral_toReal_rnDeriv_mul (h.absolutelyContinuous 0), ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp h.memLp_mul_sqrt] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm]
  have hlimit : -‖(2 : ℝ)⁻¹ • G‖ ^ 2 = -(∫ x, g x ^ 2 ∂Q 0) / 4 := by
    rw [norm_smul, mul_pow, hG, Real.norm_of_nonneg (by positivity)]
    ring
  rw [hlimit] at hlim
  refine hlim.congr fun n ↦ ?_
  -- `∫ 2 (√(dQ_t/dQ_0) - 1) dQ_0 = 2 (∫ √(q_t q_0) dν - 1) = -‖S t - S 0‖²`
  have hint (t : ℝ) : ∫ x, 2 * (√((Q t).rnDeriv (Q 0) x).toReal - 1) ∂Q 0 =
      -‖S t - S 0‖ ^ 2 := by
    have hnorm : ‖S t - S 0‖ ^ 2 = TauCeti.sqHellinger (Q t) (Q 0) := by
      rw [TauCeti.sqHellinger_eq_integral (h.absolutelyContinuous t) (h.absolutelyContinuous 0),
        ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (S t) (S 0),
        MemLp.coeFn_toLp (memLp_two_sqrt_toReal_rnDeriv (Q t) ν),
        MemLp.coeFn_toLp (memLp_two_sqrt_toReal_rnDeriv (Q 0) ν)] with x h₁ h₂ h₃
      rw [h₁, Pi.sub_apply, h₂, h₃, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hi : Integrable (fun x ↦ √((Q t).rnDeriv (Q 0) x).toReal) (Q 0) :=
      (memLp_two_sqrt_toReal_rnDeriv (Q t) (Q 0)).integrable one_le_two
    rw [integral_const_mul, integral_sub hi (integrable_const 1), hnorm,
      TauCeti.sqHellinger_def, ← h.integral_sqrt_rnDeriv t]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [hint, Function.comp_apply, slope_def_module, sub_zero, inv_inv, norm_smul, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt n.cast_nonneg, mul_neg]

/-- **Local asymptotic normality along a differentiable path** (van der Vaart, Theorem 7.2 and
Lemma 25.14). Let `t ↦ Q t` be a path of probability measures with score `g`, and let `x` be a
sample of size `n` from `Q 0`. Then the log likelihood ratio at `t = 1 / √n` satisfies
`∑ i, log (dQ_{1/√n}/dQ_0 (x i)) = n^{-1/2} ∑ i, g (x i) - (∫ g² dQ_0) / 2 + o(1)` in probability
under `Q 0`.

The density `dQ_t/dQ_0` is the Radon–Nikodym derivative of the absolutely continuous part, so
neither `Q t ≪ Q 0` nor a common support is assumed. Where it vanishes, `Real.log 0 = 0` replaces
the value `-∞`; the probability of a sample containing such a point tends to `0`. -/
theorem HasPathScore.tendstoInProbability_sum_log_rnDeriv_sub [SigmaFinite ν]
    [∀ t, IsProbabilityMeasure (Q t)] (h : HasPathScore ν Q g) :
    TauCeti.TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ Q 0) (fun (n : ℕ) x ↦
      ∑ i, Real.log ((Q (√n)⁻¹).rnDeriv (Q 0) (x i)).toReal
        - ((√n)⁻¹ * ∑ i, g (x i) - (∫ x, g x ^ 2 ∂Q 0) / 2)) atTop (0 : ℝ) := by
  have hmain := TauCeti.tendstoInProbability_sum_two_mul_log_one_add_sub h.memLp
    h.tendsto_eLpNorm_sqrt_rnDeriv h.tendsto_mul_integral_sqrt_rnDeriv
  refine hmain.of_dist_le (.of_forall fun n ↦ .of_forall fun x ↦ le_of_eq ?_)
  have hlog (r : ℝ≥0∞) : 2 * Real.log (1 + 2 * (√r.toReal - 1) / 2) = Real.log r.toReal := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, add_sub_cancel, Real.log_sqrt ENNReal.toReal_nonneg,
      mul_div_cancel₀ _ two_ne_zero]
  simp only [hlog, Real.dist_eq]
  congr 1
  ring

/-- **Local asymptotic normality along a differentiable path**, for a path through `P` whose score
is given as an element `g` of `L²(P)`: the log likelihood ratio at `1 / √n` is
`n^{-1/2} ∑ i, g (x i) - ‖g‖² / 2 + o(1)` in probability under `P`. See
`MeasureTheory.Measure.HasPathScore.tendstoInProbability_sum_log_rnDeriv_sub` for a score given as
a function. -/
theorem tendstoInProbabilityZero_logLikelihoodRatio_path (P : Measure X) [IsProbabilityMeasure P]
    [∀ t, IsProbabilityMeasure (Q t)] (hQ0 : Q 0 = P) (ν : Measure X) [SigmaFinite ν]
    (g : Lp ℝ 2 P) (hg : HasPathScore ν Q g) :
    TauCeti.TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P) (fun (n : ℕ) x ↦
      ∑ i, Real.log ((Q (√n)⁻¹).rnDeriv P (x i)).toReal
        - ((√n)⁻¹ * ∑ i, g (x i) - ‖g‖ ^ 2 / 2)) atTop (0 : ℝ) := by
  subst hQ0
  have hnorm : ‖g‖ ^ 2 = ∫ x, g x ^ 2 ∂Q 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, sq]
  simpa only [hnorm] using hg.tendstoInProbability_sum_log_rnDeriv_sub

end MeasureTheory.Measure
