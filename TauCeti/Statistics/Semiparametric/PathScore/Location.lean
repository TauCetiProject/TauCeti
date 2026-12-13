/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.PathScore.Basic
public import TauCeti.InformationTheory.Hellinger.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Convolution.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LpNorm
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Quadratic mean differentiability of location families

A translate of a density `η` has location score `-η' / η` in the centred coordinate.
Absolute continuity of `η` and finite Fisher information suffice, so the result applies
to the Laplace density and also allows densities with zeros. Normalization is only needed
to interpret the translates as probability measures.

* `TauCeti.hasPathScore_location` identifies the score. The backward difference quotient of
  the square root is a moving average of its derivative, which converges in `L²` by
  `MeasureTheory.MemLp.tendsto_eLpNorm_inv_smul_intervalIntegral_sub`.
* `TauCeti.sqHellinger_locationLaw_le` controls the distance between any two translates
  by the same Fisher integral. This bound allows nearby local alternatives to be compared
  even when the shift varies with the sample size.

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

/-- The location law with density `η (x - θ)` with respect to Lebesgue measure.
Negative values of the supplied function are clipped to zero. -/
def locationLaw (η : ℝ → ℝ) (θ : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (η (x - θ))

/-- The location law as a measure weighted by the translated density. -/
theorem locationLaw_def (η : ℝ → ℝ) (θ : ℝ) :
    locationLaw η θ = volume.withDensity fun x ↦ ENNReal.ofReal (η (x - θ)) := (rfl)

/-- At location zero the law has the original density. -/
@[simp]
theorem locationLaw_zero (η : ℝ → ℝ) :
    locationLaw η 0 = volume.withDensity fun x ↦ ENNReal.ofReal (η x) := by
  simp [locationLaw_def]

/-- Translating the observations adds the shift to the location parameter. -/
@[simp]
theorem map_add_right_locationLaw (η : ℝ → ℝ) (θ t : ℝ) :
    (locationLaw η θ).map (· + t) = locationLaw η (θ + t) := by
  simp only [locationLaw_def, map_add_right_withDensity, sub_sub, add_comm t θ]

/-- Every translate of a probability density gives a probability measure. -/
theorem isProbabilityMeasure_locationLaw (hη : 0 ≤ᵐ[volume] η) (h₁ : ∫ x, η x = 1) (θ : ℝ) :
    IsProbabilityMeasure (locationLaw η θ) := by
  have : IsProbabilityMeasure (locationLaw η 0) := by
    rw [locationLaw_zero]
    exact MeasureTheory.isProbabilityMeasure_withDensity_ofReal hη h₁
  rw [← zero_add θ, ← map_add_right_locationLaw]
  infer_instance

/-- Lebesgue measure dominates every location in the family. -/
theorem locationLaw_absolutelyContinuous (η : ℝ → ℝ) (θ : ℝ) : locationLaw η θ ≪ volume := by
  rw [locationLaw_def]
  exact withDensity_absolutelyContinuous _ _

/-- The real Radon–Nikodym derivative of the location law recovers the translated density. -/
theorem toReal_rnDeriv_locationLaw (hm : AEMeasurable η volume) (hη : 0 ≤ᵐ[volume] η) (θ : ℝ) :
    (fun x ↦ ((locationLaw η θ).rnDeriv volume x).toReal) =ᵐ[volume] fun x ↦ η (x - θ) := by
  have hθ := (measurePreserving_sub_right volume θ).quasiMeasurePreserving
  rw [locationLaw_def]
  filter_upwards [rnDeriv_withDensity₀ volume (hm.comp_quasiMeasurePreserving hθ).ennreal_ofReal,
    hθ.ae hη] with x hx hx₀
  simp only [Function.comp_apply] at hx
  rw [hx, ENNReal.toReal_ofReal hx₀]

/-- **Location score.** Translating a nonnegative absolutely continuous function of finite
Fisher integral gives a path with score `-η' / η` in the centred coordinate. At zeros the
quotient is zero. No continuity of the derivative or normalization of the density is needed. -/
theorem hasPathScore_location (hη : ∀ x, 0 ≤ η x)
    (hη' : ∀ a b, IntervalIntegrable η' volume a b)
    (hac : ∀ x, η x = η 0 + ∫ y in (0 : ℝ)..x, η' y)
    (hfisher : Integrable fun x ↦ η' x ^ 2 / η x) (θ : ℝ) :
    HasPathScore volume (fun t ↦ locationLaw η (θ + t))
      (fun x ↦ -(η' (x - θ) / η (x - θ))) := by
  have hc : Continuous η :=
    (continuous_const.add (intervalIntegral.continuous_primitive hη' 0)).congr
      (fun x ↦ (hac x).symm)
  have hr := toReal_rnDeriv_locationLaw hc.aemeasurable (ae_of_all _ hη)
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

/-- The second moment of the location score equals the Fisher integral, independently
of the location. Both sides use the Bochner integral convention for nonintegrable functions. -/
theorem integral_sq_locationScore (hm : AEMeasurable η volume) (hη : 0 ≤ᵐ[volume] η)
    (η' : ℝ → ℝ) (θ : ℝ) :
    ∫ x, (-(η' (x - θ) / η (x - θ))) ^ 2 ∂locationLaw η θ = ∫ x, η' x ^ 2 / η x := by
  have hθ := (measurePreserving_sub_right volume θ).quasiMeasurePreserving
  have hm' : AEMeasurable (fun x ↦ η (x - θ)) volume := hm.comp_quasiMeasurePreserving hθ
  rw [locationLaw_def, MeasureTheory.integral_withDensity_ofReal hm' (hθ.ae hη),
    ← integral_sub_right_eq_self (fun x ↦ η' x ^ 2 / η x) θ]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, neg_sq, div_pow]
  by_cases hx : η (x - θ) = 0
  · simp [hx]
  field_simp

/-- **Hellinger bound for translates.** The squared Hellinger distance of two locations
is bounded by one quarter of the Fisher integral times the squared shift. -/
theorem sqHellinger_locationLaw_le (hη : ∀ x, 0 ≤ η x) (h₁ : ∫ x, η x = 1)
    (hη' : ∀ a b, IntervalIntegrable η' volume a b)
    (hac : ∀ x, η x = η 0 + ∫ y in (0 : ℝ)..x, η' y)
    (hfisher : Integrable fun x ↦ η' x ^ 2 / η x) (θ t : ℝ) :
    sqHellinger (locationLaw η θ) (locationLaw η (θ + t)) ≤
      t ^ 2 * (∫ x, η' x ^ 2 / η x) / 4 := by
  have hp := isProbabilityMeasure_locationLaw (ae_of_all _ hη) h₁
  have : IsProbabilityMeasure (locationLaw η θ) := hp θ
  have : IsProbabilityMeasure (locationLaw η (θ + t)) := hp (θ + t)
  have hdom := locationLaw_absolutelyContinuous η
  have hr := toReal_rnDeriv_locationLaw (integrable_of_integral_eq_one h₁).aemeasurable
    (ae_of_all _ hη)
  obtain ⟨hL, hprim⟩ := memLp_div_two_mul_sqrt_and_integral_eq_sub hη hη' hac hfisher
  -- Centre a window of signed half-width t / 2 between the two arguments of the density.
  have hwin := eLpNorm_intervalIntegral_sub_add_le hL.aestronglyMeasurable one_le_two (t / 2)
  rw [← eLpNorm_comp_sub_right _ (θ + t / 2)] at hwin
  have hi : 0 ≤ ∫ x, η' x ^ 2 / η x :=
    integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hη x)
  rw [mul_div_assoc, ← Real.sqrt_le_sqrt_iff (by positivity),
    ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_sqrt_sqHellinger_eq_eLpNorm (hdom θ) (hdom (θ + t))]
  refine le_trans (le_of_eq ?_) hwin |>.trans ?_
  · refine eLpNorm_congr_ae ?_
    filter_upwards [hr θ, hr (θ + t)] with x hx hx'
    rw [hx, hx', hprim]
    ring_nf
  · rw [hL.eLpNorm_two_eq_ofReal_sqrt_integral]
    simp_rw [Real.norm_eq_abs, sq_abs, div_mul_eq_div_div_swap, div_pow _ (2 : ℝ),
      Real.div_sqrt_sq (hη _)]
    rw [integral_div, abs_div, abs_two, mul_div_cancel₀ _ two_ne_zero,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, ENNReal.ofReal_mul (abs_nonneg t)]
    norm_num

end TauCeti
