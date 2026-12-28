/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Dilation equations for formal power series

A dilation equation relates `F(X)` and `F(a X)`.

* `PowerSeries.eq_of_mul_rescale_eq_mul`: the equation `A(X) F(a X) = B(X) F(X)` has at most one
  solution with a given constant coefficient, when no `B(0) - A(0) a ^ n` with `n > 0` is a zero
  divisor.
* `PowerSeries.exists_map_eq_and_C_dvd_sub_of_smul_sub_rescale`: integrality. For `π` in the
  maximal ideal, `π ^ k • F - F(πX) = π ^ k • G` determines the coefficients of `F` above degree
  `k` by division by units congruent to `1` modulo `π`. This gives an integral lift of `F` when `G`
  is integral and the low coefficients vanish.
-/

public section

namespace PowerSeries

/-- **Uniqueness for a homogeneous dilation equation.** Suppose that no `B(0) - A(0) a ^ n` with
`n > 0` is a zero divisor; when `A(0) = B(0) = 1` these are the `1 - a ^ n`. Then two solutions `F`
of `A(X) F(a X) = B(X) F(X)` with the same constant coefficient are equal. -/
theorem eq_of_mul_rescale_eq_mul {R : Type*} [CommRing R] {a : R} {A B F G : R⟦X⟧}
    (ha : ∀ n, IsLeftRegular (constantCoeff B - constantCoeff A * a ^ (n + 1)))
    (hF : A * rescale a F = B * F) (hG : A * rescale a G = B * G)
    (h : constantCoeff F = constantCoeff G) : F = G := by
  rw [← sub_eq_zero]
  have hE : A * rescale a (F - G) = B * (F - G) := by rw [map_sub, mul_sub, hF, hG, mul_sub]
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [h]
    | succ n =>
      -- In degree `n + 1` only the constant coefficients of `A` and `B` meet a nonzero coefficient.
      have hcoeff (D E : R⟦X⟧) (hE : ∀ j < n + 1, coeff j E = 0) :
          coeff (n + 1) (D * E) = constantCoeff D * coeff (n + 1) E := by
        rw [mul_comm D, mul_comm (constantCoeff D), constantCoeff_eq,
          coeff_def (Finsupp.single_eq_same (a := ()) (b := n + 1)),
          MvPowerSeries.coeff_mul_eq_coeff_mul_constantCoeff_of_le_order
            ((nat_le_order E _ hE).trans_eq order_eq_order) D (Finsupp.degree_single () _).le]
      have hn := congrArg (coeff (n + 1)) hE
      rw [hcoeff B _ fun j hj ↦ by rw [ih j hj, map_zero],
        hcoeff A _ fun j hj ↦ by rw [coeff_rescale, ih j hj, map_zero, mul_zero],
        coeff_rescale] at hn
      refine ha n ?_
      rw [map_zero]
      linear_combination -hn

/-- Suppose the integral right-hand series `G` vanishes through degree `k`, and the degree `k`
coefficient of a solution `F` of `π ^ k • F - F(πX) = π ^ k • G` vanishes. Then `F` is the
image of an integral series congruent to `G` modulo `π`. Below degree `k` the equation forces
vanishing; above it the coefficient multiplier is `1 - π ^ (n - k)`. The image of `π`
in `K` must be left-regular. -/
theorem exists_map_eq_and_C_dvd_sub_of_smul_sub_rescale
    {R K : Type*} [CommRing R] [IsLocalRing R] [CommRing K] [Algebra R K]
    {π : R} (hπ : π ∈ IsLocalRing.maximalIdeal R) (hπK : IsLeftRegular (algebraMap R K π))
    {k : ℕ} {F : K⟦X⟧} {G : R⟦X⟧} (hF : coeff k F = 0)
    (hG : (X : R⟦X⟧) ^ (k + 1) ∣ G)
    (h : algebraMap R K π ^ k • F - rescale (algebraMap R K π) F =
      algebraMap R K π ^ k • map (algebraMap R K) G) :
    ∃ U : R⟦X⟧, map (algebraMap R K) U = F ∧ C π ∣ U - G := by
  have hunit (j : ℕ) (hj : j ≠ 0) : IsUnit (1 - π ^ j) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((IsLocalRing.mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ hπ _ (Nat.pos_of_ne_zero hj)))
  have hreg (j : ℕ) (hj : j ≠ 0) : IsLeftRegular (1 - algebraMap R K π ^ j) := by
    simpa only [map_sub, map_one, map_pow] using
      ((hunit j hj).map (algebraMap R K)).isRegular.left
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
      have hz := ((hπK.pow n).mul (hreg (k - n) (by omega))).mul_left_eq_zero_iff.mp hfactor
      exact ⟨0, by simp [hz], by simp [hGn]⟩
    · exact ⟨0, by simp [hF], by simp [X_pow_dvd_iff.mp hG n n.lt_succ_self]⟩
    · obtain ⟨v, hv⟩ := (hunit (n - k) (by omega)).exists_left_inv
      have hu : (1 - π ^ (n - k)) * (v * coeff n G) = coeff n G := by
        rw [← mul_assoc, mul_comm (1 - π ^ (n - k)) v, hv, one_mul]
      have hf : (1 - algebraMap R K π ^ (n - k)) * coeff n F =
          algebraMap R K (coeff n G) := by
        apply (hπK.pow k).eq_iff.mp
        rw [← mul_assoc, mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hgt.le, sub_mul]
        exact hn
      refine ⟨v * coeff n G, ?_, ?_⟩
      · apply (hreg (n - k) (by omega)).eq_iff.mp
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
