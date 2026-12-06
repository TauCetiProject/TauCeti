/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.LocalRing.Multinomial

/-!
# Integral transpose pairings for linear substitution

The monomial basis of a fixed degree has a diagonal pairing for which linear substitution
and substitution by the transpose are adjoint. Over a local domain of characteristic zero,
clearing the multinomial denominators with one power of the residue prime gives integral
weights, together with complementary weights whose pointwise products are that power.

The normalization follows `New.Average.exists_isAdjointWeight` in
`grh/src/New/UpperBound/ElementaryDivisors/InvariantAverage.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

open Finset

namespace Matrix

open MvPolynomial

/-- The coefficient form of transpose adjointness for the jet pairing. This also applies to
rectangular substitution matrices, without invertibility or characteristic assumptions. -/
theorem prod_factorial_mul_coeff_aeval_toMvPolynomial {σ τ R : Type*} [CommRing R]
    [Fintype σ] [Fintype τ] (A : Matrix σ τ R) (a : τ →₀ ℕ) (b : σ →₀ ℕ) :
    (∏ i, ((a i).factorial : R)) * (aeval (R := R) A.toMvPolynomial (monomial b 1)).coeff a =
      (∏ j, ((b j).factorial : R)) *
        (aeval (R := R) A.transpose.toMvPolynomial (monomial a 1)).coeff b := by
  classical
  rw [← Finsupp.prod_of_support_subset a (subset_univ _) (fun _ n ↦ (n.factorial : R))
      (by simp),
    ← Finsupp.prod_of_support_subset b (subset_univ _) (fun _ n ↦ (n.factorial : R))
      (by simp)]
  have h := jetPairing_subst_toMvPolynomial (monomial a 1) A
    (monomial b (1 : R) : MvPowerSeries σ R)
  rw [MvPowerSeries.subst_coe_eq_coe_aeval, jetPairing_monomial, one_mul,
    MvPolynomial.coeff_coe, jetPairing_eq_sum] at h
  refine h.trans ?_
  rw [Finset.sum_eq_single b]
  · simp [mul_comm]
  · intro d _ hdb
    simp [MvPowerSeries.coeff_monomial_ne hdb]
  · intro hb
    rw [notMem_support_iff.mp hb, zero_mul, zero_mul]

end Matrix

namespace MvPolynomial

/-- A uniform power of `p` clears all multinomial denominators of degree at most `p ^ f`.
There are diagonal weights, taken to be zero in larger degrees, that make substitution by a
matrix adjoint to substitution by its transpose. -/
theorem exists_multinomial_adjoint_weights {σ R : Type*} [Fintype σ] [CommRing R] [IsLocalRing R]
    [IsDomain R] [CharZero R] {p : ℕ} (hp : p.Prime) (hpR : ¬ IsUnit (p : R)) (f : ℕ) :
    ∃ w : (σ →₀ ℕ) → R,
      (∀ a : σ →₀ ℕ, if a.degree ≤ p ^ f then (Nat.multinomial univ a : R) * w a =
        (p : R) ^ (Fintype.card σ * f) else w a = 0) ∧
      ∀ (A : Matrix σ σ R) (a b : σ →₀ ℕ),
        w a * (aeval (R := R) A.toMvPolynomial (monomial b 1)).coeff a =
          w b * (aeval (R := R) A.transpose.toMvPolynomial (monomial a 1)).coeff b := by
  classical
  have hw (a : σ →₀ ℕ) : ∃ w : R, if a.degree ≤ p ^ f then
      (Nat.multinomial univ a : R) * w = (p : R) ^ (Fintype.card σ * f) else w = 0 := by
    split_ifs with ha
    · rw [Finsupp.degree_eq_sum] at ha
      have hlog := (Nat.log_mono_right ha).trans_eq (Nat.log_pow hp.one_lt f)
      exact hp.exists_multinomial_mul_eq_prime_pow hpR univ a (Nat.mul_le_mul (Nat.sub_le _ _) hlog)
    · exact ⟨0, rfl⟩
  choose w hw using hw
  refine ⟨w, hw, fun A a b ↦ ?_⟩
  by_cases hab : a.degree = b.degree
  · by_cases ha : a.degree ≤ p ^ f
    · have hscale (d : σ →₀ ℕ) (hd : d.degree ≤ p ^ f) :
          (d.degree.factorial : R) * w d =
            (p : R) ^ (Fintype.card σ * f) * ∏ i, ((d i).factorial : R) := by
        have hfac := congrArg (Nat.cast (R := R)) (Nat.multinomial_spec univ d)
        push_cast at hfac
        have hweight : (Nat.multinomial univ d : R) * w d = (p : R) ^ (Fintype.card σ * f) := by
          simpa only [ite_eq_left hd] using hw d
        rw [Finsupp.degree_eq_sum, ← hfac, mul_assoc, hweight, mul_comm]
      have hn : (a.degree.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      apply mul_left_cancel₀ hn
      rw [← mul_assoc, hscale a ha, mul_assoc, A.prod_factorial_mul_coeff_aeval_toMvPolynomial,
        ← mul_assoc, ← hscale b (hab ▸ ha), ← hab, mul_assoc]
    · have hwa := ite_eq_right ha ▸ hw a
      have hwb := ite_eq_right (hab ▸ ha) ▸ hw b
      simp [hwa, hwb]
  · have hmono (M : Matrix σ σ R) (d : σ →₀ ℕ) :
        (aeval (R := R) M.toMvPolynomial (monomial d 1)).IsHomogeneous d.degree := by
      simpa only [one_mul] using
        (isHomogeneous_monomial (1 : R) (rfl : d.degree = d.degree)).aeval _
          M.toMvPolynomial_isHomogeneous
    simp [(hmono A b).coeff_eq_zero hab, (hmono A.transpose a).coeff_eq_zero (Ne.symm hab)]

end MvPolynomial
