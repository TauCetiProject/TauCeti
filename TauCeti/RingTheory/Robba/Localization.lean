/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Robba.Amice.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Inverting a small constant in integral Laurent series

Inverting any nonzero constant of norm less than one gives the bounded Robba ring
from the integral Robba ring and the Amice ring from its integral subring.
The same power clears the denominators of all coefficients. No discreteness of
the value group is required.
-/

public section

namespace TauCeti

open IsConvolutionRing Filter Topology

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- A Laurent family has bounded coefficients exactly when one power of a fixed
nonzero small scalar brings all its coefficients into the closed unit ball. -/
theorem IsConvolutionRing.bddAbove_iff_exists_mul_pow_mem_integral
    {S : Submodule K (ℤ → K)} [IsConvolutionRing S] {π : K} (hπ : π ≠ 0)
    (hlt : ‖π‖ < 1) (f : S) :
    BddAbove (Set.range fun n ↦ ‖(f : ℤ → K) n‖) ↔ ∃ m : ℕ, f * monomial 0 π ^ m ∈ integral S := by
  simp only [monomial_zero_left, ← map_pow, mul_comm f, ← Algebra.smul_def]
  simp only [mem_integral, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  constructor
  · rintro ⟨C, hC⟩
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg π) hlt).mul_const C
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds (by simp : 0 * C < 1))).exists
    exact ⟨m, fun n ↦ (mul_le_mul_of_nonneg_left (hC (Set.mem_range_self n))
      (by positivity)).trans hm.le⟩
  · rintro ⟨m, hm⟩
    refine ⟨1 / ‖π‖ ^ m, Set.forall_mem_range.mpr fun n ↦ ?_⟩
    rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr hπ) m), mul_comm]
    exact hm n

namespace RobbaRing

section Inclusion

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R]

/-- The integral Robba ring acts on the bounded Robba ring by the natural inclusion. -/
noncomputable instance : Algebra (integral (robbaCoeff R)) (bounded R) :=
  (Subring.inclusion integral_le_bounded).toAlgebra

/-- The inclusion into the bounded ring preserves the underlying Robba series. -/
@[simp]
theorem coe_algebraMap_integral (x : integral (robbaCoeff R)) :
    (algebraMap (integral (robbaCoeff R)) (bounded R) x : RobbaRing R) = x.val :=
  (rfl)

end Inclusion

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
