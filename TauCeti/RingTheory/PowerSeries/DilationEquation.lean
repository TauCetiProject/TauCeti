/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Integrality from a dilation equation

For `π` in the maximal ideal, `π ^ k • F - F(πX) = π ^ k • G` determines the
coefficients of `F` above degree `k` by division by units congruent to `1` modulo `π`.
This gives an integral lift of `F` when `G` is integral and the low coefficients vanish.
-/

public section

namespace PowerSeries

/-- Suppose the integral right-hand series `G` vanishes through degree `k`, and the degree `k`
coefficient of a solution `F` of `π ^ k • F - F(πX) = π ^ k • G` vanishes. Then `F` is the
image of an integral series congruent to `G` modulo `π`. Below degree `k` the equation forces
vanishing; above it the coefficient multiplier is `1 - π ^ (n - k)`. -/
theorem exists_map_eq_and_C_dvd_sub_of_smul_sub_rescale
    {R K : Type*} [CommRing R] [IsLocalRing R] [CommRing K] [IsDomain K] [Algebra R K]
    {π : R} (hπ : π ∈ IsLocalRing.maximalIdeal R) (hπ₀ : algebraMap R K π ≠ 0)
    {k : ℕ} {F : K⟦X⟧} {G : R⟦X⟧} (hF : coeff k F = 0)
    (hG : (X : R⟦X⟧) ^ (k + 1) ∣ G)
    (h : algebraMap R K π ^ k • F - rescale (algebraMap R K π) F =
      algebraMap R K π ^ k • map (algebraMap R K) G) :
    ∃ U : R⟦X⟧, map (algebraMap R K) U = F ∧ C π ∣ U - G := by
  have hunit (j : ℕ) (hj : j ≠ 0) : IsUnit (1 - π ^ j) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((IsLocalRing.mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ hπ _ (Nat.pos_of_ne_zero hj)))
  have he (n : ℕ) : ∃ u : R, algebraMap R K u = coeff n F ∧ π ∣ u - coeff n G := by
    have hn := congrArg (coeff n) h
    simp only [map_sub, coeff_smul, coeff_rescale, coeff_map, smul_eq_mul] at hn
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · have hGn := X_pow_dvd_iff.mp hG n (by omega)
      have hfactor : (algebraMap R K π ^ n * (1 - algebraMap R K π ^ (k - n))) *
          coeff n F = 0 := by
        rw [hGn, map_zero, mul_zero] at hn
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]
        linear_combination -hn
      have hne : 1 - algebraMap R K π ^ (k - n) ≠ 0 := by
        simpa only [map_sub, map_one, map_pow] using
          ((hunit (k - n) (by omega)).map (algebraMap R K)).ne_zero
      exact ⟨0, (map_zero _).trans ((mul_eq_zero.mp hfactor).resolve_left
        (mul_ne_zero (pow_ne_zero _ hπ₀) hne)).symm, by simp [hGn]⟩
    · exact ⟨0, by simp [hF], by simp [X_pow_dvd_iff.mp hG n n.lt_succ_self]⟩
    · obtain ⟨v, hv⟩ := (hunit (n - k) (by omega)).exists_left_inv
      have hu : (1 - π ^ (n - k)) * (v * coeff n G) = coeff n G := by
        rw [← mul_assoc, mul_comm (1 - π ^ (n - k)) v, hv, one_mul]
      have hf : (1 - algebraMap R K π ^ (n - k)) * coeff n F =
          algebraMap R K (coeff n G) := by
        apply mul_left_cancel₀ (pow_ne_zero k hπ₀)
        rw [← mul_assoc, mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hgt.le, sub_mul]
        exact hn
      have hv' := (hunit (n - k) (by omega)).map (algebraMap R K)
      refine ⟨v * coeff n G, ?_, ?_⟩
      · apply mul_left_cancel₀ (by simpa only [map_sub, map_one, map_pow] using hv'.ne_zero :
          1 - algebraMap R K π ^ (n - k) ≠ 0)
        rw [hf]
        simpa only [map_mul, map_sub, map_one, map_pow] using congrArg (algebraMap R K) hu
      · have : v * coeff n G - coeff n G = π ^ (n - k) * (v * coeff n G) := by
          linear_combination hu
        rw [this]
        exact (dvd_pow_self _ (by omega)).trans (dvd_mul_right _ _)
  choose u hu hdiv using he
  refine ⟨mk u, ?_, (C_dvd_iff_dvd_coeff _ _).mpr ?_⟩
  · ext n
    simpa only [coeff_map, coeff_mk] using hu n
  · intro n
    simpa only [map_sub, coeff_mk] using hdiv n

end PowerSeries
