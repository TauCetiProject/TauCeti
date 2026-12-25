/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Ideals of Hahn series extended from the coefficients

Let `I` be an ideal of a ring `R` and `I.map C` its extension to the Hahn series `R⟦Γ⟧` along the
constant series. The coefficients of a series in `I.map C` lie in `I`, so `R⟦Γ⟧` is separated for
`I.map C` if `R` is commutative and separated for `I`. For a principal ideal of a commutative ring
the condition on the coefficients is also sufficient: `C r` divides a series exactly when `r`
divides each coefficient.

## Main results

* `HahnSeries.C_dvd_iff_dvd_coeff`: divisibility by a constant series is divisibility of the
  coefficients.
* `HahnSeries.coeff_mem_of_mem_map_C`: the coefficients of a series in `I.map C` lie in `I`.
* `HahnSeries.isHausdorff_map_C`: Hahn series over an `I`-adically separated ring are separated for
  `I.map C`.
-/

public section

namespace HahnSeries

variable {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

/-- A constant series `C r` divides a Hahn series exactly when `r` divides each coefficient. -/
theorem C_dvd_iff_dvd_coeff [Semiring R] (r : R) (x : HahnSeries Γ R) :
    C r ∣ x ↔ ∀ g, r ∣ x.coeff g := by
  classical
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨y, rfl⟩ g
    exact ⟨y.coeff g, by rw [C_mul_eq_smul, coeff_smul, smul_eq_mul]⟩
  · choose y hy using h
    -- The quotients are chosen to vanish outside the support of `x`.
    refine ⟨⟨fun g ↦ if x.coeff g = 0 then 0 else y g, x.isPWO_support.mono fun g hg ↦ ?_⟩, ?_⟩
    · exact fun h ↦ hg (by simp [h])
    · ext g
      rw [C_mul_eq_smul, coeff_smul, smul_eq_mul]
      by_cases h : x.coeff g = 0 <;> simp [h, ← hy]

/-- The coefficients of a Hahn series in the extension of an ideal `I` of `R` lie in `I`. -/
theorem coeff_mem_of_mem_map_C [Semiring R] {I : Ideal R} {x : HahnSeries Γ R}
    (hx : x ∈ I.map (C : R →+* HahnSeries Γ R)) (g : Γ) : x.coeff g ∈ I := by
  classical
  induction hx using Submodule.span_induction generalizing g with
  | mem _ h =>
    obtain ⟨r, hr, rfl⟩ := h
    rw [C_apply, coeff_single]
    split_ifs
    exacts [hr, I.zero_mem]
  | zero => exact I.zero_mem
  | add _ _ _ _ hx hy => exact I.add_mem (hx g) (hy g)
  | smul y x _ hx =>
    rw [smul_eq_mul, coeff_mul]
    exact I.sum_mem fun ij _ ↦ I.mul_mem_left _ (hx ij.2)

/-- If `R` is separated for an ideal `I`, then the Hahn series over `R` are separated for the
extension of `I`. -/
instance isHausdorff_map_C [CommRing R] {I : Ideal R} [IsHausdorff I R] :
    IsHausdorff (I.map (C : R →+* HahnSeries Γ R)) (HahnSeries Γ R) := by
  refine ⟨fun x hx ↦ HahnSeries.ext <| funext fun g ↦ IsHausdorff.haus ‹_› _ fun n ↦ ?_⟩
  have h := hx n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at h ⊢
  rw [← Ideal.map_pow] at h
  exact coeff_mem_of_mem_map_C h g

end HahnSeries
