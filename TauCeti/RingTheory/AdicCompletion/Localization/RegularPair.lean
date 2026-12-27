/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Regular.Pair

/-!
# Separation after inverting the second member of a regular pair

For a weakly regular pair `[t, p]`, every power of `(t)` contracts from `R[1/p]`.
Thus `t`-adic separation survives inversion of `p` even when `R` is non-Noetherian.
This is useful for passing from integral series expansions to rational period rings.
-/

public section

open Ideal

namespace RingTheory.Sequence.IsWeaklyRegular

variable {R : Type*} [CommRing R] {t p : R} (S : Type*) [CommRing S] [Algebra R S]
  [IsLocalization.Away p S]

/-- Divisibility by powers of `t` descends from `R[1/p]` for a weakly regular pair `[t,p]`. -/
theorem algebraMap_pow_dvd_algebraMap_iff (h : IsWeaklyRegular R [t, p]) {n : ℕ} {x : R} :
    algebraMap R S t ^ n ∣ algebraMap R S x ↔ t ^ n ∣ x := by
  rw [← map_pow, IsLocalization.Away.algebraMap_dvd_algebraMap_iff p]
  simp only [← mem_span_singleton, ← span_singleton_pow]
  exact ⟨fun ⟨k, hk⟩ ↦ h.mem_span_singleton_pow_of_pow_mul_mem k n hk,
    fun hx ↦ ⟨0, by simpa using hx⟩⟩

/-- For a weakly regular pair `[t,p]`, inverting `p` preserves `t`-adic separation. -/
theorem isHausdorff_localizationAway [IsHausdorff (span {t}) R] (h : IsWeaklyRegular R [t, p]) :
    IsHausdorff (span {algebraMap R S t}) S := by
  refine IsHausdorff.span_singleton_iff_forall_pow_dvd.mpr fun y hy ↦ ?_
  obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj p y
  have hx0 : x = 0 := IsHausdorff.eq_zero_of_forall_pow_dvd t fun n ↦
    (h.algebraMap_pow_dvd_algebraMap_iff S).mp (hx ▸ (hy n).mul_right _)
  rw [hx0, map_zero] at hx
  exact (IsLocalization.Away.algebraMap_pow_isUnit p k).mul_left_eq_zero.mp hx

end RingTheory.Sequence.IsWeaklyRegular
