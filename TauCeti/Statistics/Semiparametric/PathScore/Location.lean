/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.PathScore.Basic
public import TauCeti.Statistics.Experiments.Location
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Convolution.Interval
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Quadratic mean differentiability of location families from the right

A translate of a density `η` has location score `-η' / η` in the centred coordinate.
Absolute continuity of `η` and finite Fisher information suffice, so the result applies
to the Laplace density and also allows densities with zeros. The path score needs no
normalization. Both `Filter.EventuallyLE.isProbabilityMeasure_locationLaw` and the
squared Hellinger bound assume that `η` has integral one.

* `TauCeti.hasPathScore_location` identifies the score. The backward difference quotient of
  the square root is a moving average of its derivative, which converges in `L²` by
  `MeasureTheory.MemLp.tendsto_eLpNorm_inv_smul_intervalIntegral_sub`.
* `TauCeti.sqHellinger_locationLaw_le` in `TauCeti.InformationTheory.Hellinger.Location`
  bounds the squared Hellinger distance between translates of a probability density.

## References

* P. J. Bickel, C. A. J. Klaassen, Y. Ritov and J. A. Wellner, *Efficient and Adaptive
  Estimation for Semiparametric Models*, §2.1, Example 2 (p. 15) and Appendix A.5,
  Corollary 1 (p. 460).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal

namespace TauCeti

variable {η η' : ℝ → ℝ}

/-- **Location score.** Translating a nonnegative absolutely continuous function of finite
Fisher integral gives a path that is differentiable in quadratic mean from the right
as `t ↓ 0`, with score `-η' / η` in the centred coordinate. At zeros the quotient is zero.
No continuity of the derivative or normalization of the density is needed. -/
theorem hasPathScore_location (hη : ∀ x, 0 ≤ η x)
    (hη' : ∀ a b, IntervalIntegrable η' volume a b)
    (hac : ∀ x, η x = η 0 + ∫ y in (0 : ℝ)..x, η' y)
    (hfisher : Integrable fun x ↦ η' x ^ 2 / η x) (θ : ℝ) :
    HasPathScore volume (fun t ↦ locationLaw η (θ + t))
      (fun x ↦ -(η' (x - θ) / η (x - θ))) := by
  have hc : Continuous η :=
    (continuous_const.add (intervalIntegral.continuous_primitive hη' 0)).congr
      (fun x ↦ (hac x).symm)
  have hr := hc.aemeasurable.toReal_rnDeriv_locationLaw (ae_of_all _ hη)
  obtain ⟨hL, hprim⟩ := memLp_div_two_mul_sqrt_and_integral_eq_sub hη hη' hac hfisher
  refine ⟨fun t ↦ locationLaw_absolutelyContinuous η (θ + t), ?_⟩
  refine (hL.tendsto_eLpNorm_inv_smul_intervalIntegral_sub ENNReal.ofNat_ne_top).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [← eLpNorm_comp_sub_right _ θ, ← eLpNorm_neg, ← Real.eNorm_of_nonneg (inv_pos.mpr ht).le,
    ← eLpNorm_const_smul]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hr (θ + t), hr θ] with x ht' h₀
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, pathRemainder_apply, ht', h₀,
    add_zero, hprim, sub_sub x θ]
  -- This identity also holds on the zero set, where both quotients vanish.
  rw [mul_assoc (t / 2), neg_mul, div_mul_eq_mul_div (η' _), mul_div_assoc, Real.sqrt_div_self]
  field_simp
  ring

end TauCeti
