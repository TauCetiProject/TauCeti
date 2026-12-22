/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.RingTheory.LaurentSeries.CoeffSubfield
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Polynomials in a Laurent series with a simple pole

Let `y = X⁻¹ + ⋯` be a Laurent series over `K` with a simple pole of leading coefficient `1`, and
suppose that its coefficients come from a ring `R` with an algebra structure `R → K`. Then the
principal part and constant term of any Laurent series `F` can be matched by a polynomial in `y`,
of degree at most the order of the pole of `F`, and this polynomial has coefficients in `R` as soon
as the principal part and constant term of `F` do
(`TauCeti.LaurentSeries.exists_natDegree_le_and_coeff_aeval_eq`).

This is the algebra behind the statement that a function on a compact Riemann surface of genus `0`
whose only pole is that of a coordinate `y` is a polynomial in `y`: the difference of the function
and the polynomial has no pole and vanishes at a point.
-/

public section

open Polynomial

namespace TauCeti.LaurentSeries

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- If `y = X⁻¹ + ⋯`, then `y ^ N = X⁻ᴺ + ⋯`: the coefficients of `y ^ N` below `X⁻ᴺ` vanish and
that of `X⁻ᴺ` is `1`. -/
private theorem coeff_pow_of_simple_pole {y : LaurentSeries K} (hy₀ : ∀ n < -1, y.coeff n = 0)
    (hy₁ : y.coeff (-1) = 1) (N : ℕ) :
    (∀ n < -(N : ℤ), (y ^ N).coeff n = 0) ∧ (y ^ N).coeff (-N) = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : PowerSeries K, y = HahnSeries.single (-1) 1 * (u : LaurentSeries K) := by
    refine ⟨.mk fun n ↦ y.coeff (n - 1), ?_⟩
    ext n
    rw [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, one_mul]
    split_ifs with hn
    · exact hy₀ n (by omega)
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega
  have hu₀ : PowerSeries.constantCoeff u = 1 := by
    simpa [hu, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe] using hy₁
  have hpow (n : ℤ) : (y ^ N).coeff n =
      if n + N < 0 then 0 else (u ^ N).coeff (n + N).natAbs := by
    simp [hu, mul_pow, HahnSeries.single_pow, HahnSeries.coeff_single_mul, ← map_pow,
      PowerSeries.coeff_coe, sub_eq_add_neg]
  refine ⟨fun n hn ↦ by simp [hpow, show n + N < 0 by omega], ?_⟩
  simp [hpow, hu₀]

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
    obtain ⟨hlt, heq⟩ := coeff_pow_of_simple_pole hy₀ hy₁ (N + 1)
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

end TauCeti.LaurentSeries
