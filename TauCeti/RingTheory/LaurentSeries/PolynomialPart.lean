/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.RingTheory.LaurentSeries.CoeffSubfield
import TauCeti.RingTheory.HahnSeries.Multiplication
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Polynomials in a Laurent series with a simple pole

Let `y = X⁻¹ + ⋯` be a Laurent series over `K` with a simple pole of leading coefficient `1`, and
suppose that its coefficients come from a ring `R` with an algebra structure `R → K`. Then the
principal part and constant term of any Laurent series `F` can be matched by a polynomial in `y`,
of degree at most the order of the pole of `F`, and this polynomial has coefficients in `R` as soon
as the principal part and constant term of `F` do
(`TauCeti.LaurentSeries.exists_natDegree_le_and_coeff_aeval_eq`). The series `y` is often given as
`X⁻¹ u` for a power series `u` with constant term `1`; the hypotheses are then conditions on `u`
(`TauCeti.LaurentSeries.exists_natDegree_le_and_coeff_aeval_single_mul_eq`).

This is the algebra behind the statement that a function on a compact Riemann surface of genus `0`
whose only pole is that of a coordinate `y` is a polynomial in `y`: the difference of the function
and the polynomial has no pole and vanishes at a point.
-/

public section

open Polynomial

namespace TauCeti.LaurentSeries

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- **Matching a principal part by a polynomial.** Let `y = X⁻¹ + ⋯` be a Laurent series whose
coefficients lie in the image of `R`, and let `F` be a Laurent series with a pole of order at most
`N` whose coefficients of `X ^ n`, `n ≤ 0`, lie in the image of `R`. Then some polynomial `P` over
`R` of degree at most `N` has the property that `P(y)` and `F` have the same principal part and
constant term. -/
theorem exists_natDegree_le_and_coeff_aeval_eq {y : LaurentSeries K}
    (hy : y ∈ coeffSubring (algebraMap R K).range) (hy₀ : ∀ n < -1, y.coeff n = 0)
    (hy₁ : y.coeff (-1) = 1) {F : LaurentSeries K} {N : ℕ} (hN : ∀ n < -(N : ℤ), F.coeff n = 0)
    (hF : ∀ n ≤ 0, F.coeff n ∈ (algebraMap R K).range) :
    ∃ P : R[X], P.natDegree ≤ N ∧ ∀ n ≤ 0, (aeval y P).coeff n = F.coeff n := by
  induction N generalizing F with
  | zero =>
    obtain ⟨c, hc⟩ := hF 0 le_rfl
    refine ⟨C c, by simp, fun n hn ↦ ?_⟩
    rw [aeval_C, LaurentSeries.algebraMap_eq_C_comp, RingHom.comp_apply, hc]
    rcases hn.lt_or_eq with hn | rfl
    · rw [hN n (by simpa using hn), HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne]
    · simp
  | succ N ih =>
    -- subtract `c y ^ (N + 1)`, where `c` is the coefficient of `X ^ (-N - 1)` in `F`
    obtain ⟨c, hc⟩ := hF (-(N + 1 : ℕ)) (by omega)
    have hsupp : ∀ n ∈ y.support, -1 ≤ n := fun n hn ↦ not_lt.mp fun h ↦ hn (hy₀ n h)
    have hlt : ∀ n < -((N + 1 : ℕ) : ℤ), (y ^ (N + 1)).coeff n = 0 := fun n hn ↦ by
      by_contra h
      exact hn.not_ge (by simpa using HahnSeries.nsmul_le_of_mem_support_pow hsupp (N + 1) n h)
    have heq : (y ^ (N + 1)).coeff (-(N + 1 : ℕ)) = 1 := by
      simpa [hy₁] using HahnSeries.coeff_pow_nsmul_of_forall_le hsupp (N + 1)
    have hcoeff (n : ℤ) : (aeval y (C c * X ^ (N + 1))).coeff n =
        algebraMap R K c * (y ^ (N + 1)).coeff n := by
      rw [map_mul, aeval_C, map_pow, aeval_X, laurentSeries_algebraMap_mul_eq_smul,
        HahnSeries.coeff_smul, Algebra.smul_def]
    obtain ⟨P, hP, hPF⟩ := ih (F := F - aeval y (C c * X ^ (N + 1))) (fun n hn ↦ by
        rw [HahnSeries.coeff_sub, hcoeff]
        rcases lt_or_eq_of_le (show n ≤ -((N + 1 : ℕ) : ℤ) by omega) with hn | rfl
        · rw [hN n hn, hlt n hn, mul_zero, sub_zero]
        · rw [heq, mul_one, hc, sub_self]) fun n hn ↦ by
        rw [HahnSeries.coeff_sub, hcoeff]
        exact sub_mem (hF n hn) (mul_mem ⟨c, rfl⟩ (mem_coeffSubring.mp (pow_mem hy _) n))
    refine ⟨P + C c * X ^ (N + 1), natDegree_add_le_of_degree_le (hP.trans N.le_succ)
      (natDegree_C_mul_X_pow_le c (N + 1)), fun n hn ↦ ?_⟩
    rw [map_add, HahnSeries.coeff_add, hPF n hn, HahnSeries.coeff_sub, sub_add_cancel]

/-- **Matching a principal part by a polynomial in `X⁻¹ u`.** This is
`TauCeti.LaurentSeries.exists_natDegree_le_and_coeff_aeval_eq` for `y = X⁻¹ u`, where `u` is a power
series with constant term `1` and coefficients in the image of `R`. -/
theorem exists_natDegree_le_and_coeff_aeval_single_mul_eq {u : PowerSeries K}
    (hu : ∀ n, u.coeff n ∈ (algebraMap R K).range) (hu₁ : u.constantCoeff = 1)
    {F : LaurentSeries K} {N : ℕ} (hN : ∀ n < -(N : ℤ), F.coeff n = 0)
    (hF : ∀ n ≤ 0, F.coeff n ∈ (algebraMap R K).range) :
    ∃ P : R[X], P.natDegree ≤ N ∧
      ∀ n ≤ 0, (aeval (HahnSeries.single (-1) 1 * (u : LaurentSeries K)) P).coeff n =
        F.coeff n := by
  have hcoeff (n : ℤ) : (HahnSeries.single (-1) 1 * (u : LaurentSeries K)).coeff n =
      (u : LaurentSeries K).coeff (n + 1) := by
    rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  exact exists_natDegree_le_and_coeff_aeval_eq
    (mul_mem (single_mem_coeffSubring.mpr (one_mem _)) (coe_mem_coeffSubring.mpr hu))
    (fun n hn ↦ by rw [hcoeff, PowerSeries.coeff_coe, ite_eq_left (by omega)])
    (by simp [hcoeff, PowerSeries.coeff_coe, hu₁]) hN hF

end TauCeti.LaurentSeries
