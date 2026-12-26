/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Robba.Amice.Basic

/-!
# Inverting a small constant in integral Laurent series

Inverting any nonzero constant of norm less than one gives the bounded Robba ring
from the integral Robba ring and the Amice ring from its integral subring.
The same power clears the denominators of all coefficients. No discreteness of
the value group is required.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview*, Int. J. Number
  Theory 1 (2005), Definition 3.5.1.
* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004), §2.3.
-/

public section

namespace TauCeti

open IsConvolutionRing

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

namespace RobbaRing

variable [CompleteSpace K]

/-- Inverting a nonzero constant of norm below one in the integral Robba ring
gives exactly the bounded Robba ring. -/
theorem isLocalizationAway_bounded {π : K} (hπ : π ≠ 0) (hlt : ‖π‖ < 1) :
    IsLocalization.Away (⟨monomial 0 π, monomial_mem_integral 0 hlt.le⟩ :
      integral (robbaCoeff K)) (bounded K) := by
  refine IsLocalization.Away.mk _ (isUnit_monomial_bounded 0 (isUnit_iff_ne_zero.mpr hπ))
    (fun f ↦ ?_) (fun a b hab ↦ ?_)
  · obtain ⟨m, hm⟩ := (bddAbove_iff_exists_mul_pow_mem_integral hπ hlt f.val).mp
      (mem_bounded.mp f.property)
    exact ⟨m, ⟨_, hm⟩, Subtype.ext (by simp only [MulMemClass.coe_mul,
      SubmonoidClass.coe_pow, coe_algebraMap_integral])⟩
  · exact ⟨0, by rw [Subring.inclusion_injective integral_le_bounded hab]⟩

end RobbaRing

/-- Inverting a nonzero constant of norm below one in the integral Amice ring
gives the full Amice ring. -/
theorem AmiceRing.isLocalizationAway [CompleteSpace K] {π : K} (hπ : π ≠ 0) (hlt : ‖π‖ < 1) :
    IsLocalization.Away (⟨monomial 0 π, monomial_mem_integral 0 hlt.le⟩ :
      integral (amiceCoeff K)) (AmiceRing K) := by
  refine IsLocalization.Away.mk _ ?_ (fun f ↦ ?_) (fun a b hab ↦ ?_)
  · simp only [Algebra.algebraMap_ofSubsemiring_apply, monomial_zero_left]
    exact (isUnit_iff_ne_zero.mpr hπ).map (algebraMap K (AmiceRing K))
  · obtain ⟨m, hm⟩ := (bddAbove_iff_exists_mul_pow_mem_integral hπ hlt f).mp
      (mem_amiceCoeff.mp f.property).1
    exact ⟨m, ⟨_, hm⟩, by simp only [Algebra.algebraMap_ofSubsemiring_apply]⟩
  · exact ⟨0, by rw [Subtype.ext hab]⟩

end TauCeti
