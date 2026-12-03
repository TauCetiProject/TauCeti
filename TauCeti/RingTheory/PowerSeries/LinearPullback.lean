/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Mixed derivatives of power series pulled back along linear forms

The coefficient of a linear pullback in multidegree `d` is a multinomial coefficient
times the coefficient of the original series in total degree `d.degree`, with the
appropriate powers of the coefficients of the linear form. After multiplying by the
coordinate factorials, the multinomial factor becomes the total-degree factorial.
For linear forms with unit-norm coefficients this preserves the norm of the derivative.

This is the mixed derivative calculation used in `New.CMLattice.leastValLE_of_unit_coefficients`
in `New/Derivatives/Sharpness/LeastValuation.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open scoped Nat

namespace PowerSeries

variable {σ R : Type*} [Fintype σ]

/-- The coefficient of `f` pulled back along the linear form `∑ aᵢ Xᵢ`. Only the term of `f`
in the total degree of the tested multidegree contributes. -/
theorem coeff_subst_sum_smul_X [CommRing R] (f : R⟦X⟧) (a : σ → R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (f.subst (∑ i, a i • MvPowerSeries.X i)) =
      coeff d.degree f * d.multinomial * d.prod (fun i k ↦ a i ^ k) := by
  classical
  let L : MvPolynomial σ R := ∑ i, a i • MvPolynomial.X i
  have hL : (L : MvPowerSeries σ R) = ∑ i, a i • MvPowerSeries.X i := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    simp [L, Algebra.smul_def, MvPowerSeries.algebraMap_apply]
  have hpow (k : ℕ) : MvPowerSeries.coeff d ((∑ i, a i • MvPowerSeries.X i) ^ k) =
      if d.degree = k then (d.multinomial : R) * d.prod (fun i m ↦ a i ^ m) else 0 := by
    rw [← hL, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
    exact MvPolynomial.coeff_linearCombination_X_pow_of_fintype a d k
  rw [coeff_subst (.of_constantCoeff_zero (by simp)), finsum_eq_single _ d.degree]
  · simp [hpow, mul_assoc]
  · intro k hk
    simp [hpow, Ne.symm hk]

/-- Multiplying the mixed coefficient by the coordinate factorials replaces the multinomial
coefficient by the total-degree factorial. No factorial needs to be invertible. -/
theorem prod_factorial_mul_coeff_subst_sum_smul_X [CommRing R]
    (f : R⟦X⟧) (a : σ → R) (d : σ →₀ ℕ) :
    (d.prod fun _ k ↦ (k ! : R)) * MvPowerSeries.coeff d (f.subst (∑ i, a i • MvPowerSeries.X i)) =
      ((d.degree ! : R) * coeff d.degree f) * d.prod (fun i k ↦ a i ^ k) := by
  have hfact : (d.prod fun _ k ↦ (k ! : R)) * (d.multinomial : R) = (d.degree ! : R) := by
    simpa only [Finsupp.prod, Finsupp.multinomial_eq, Finsupp.degree_apply, Nat.cast_mul,
      Nat.cast_prod] using congrArg (fun n : ℕ ↦ (n : R)) (Nat.multinomial_spec d.support d)
  rw [coeff_subst_sum_smul_X f a d]
  calc
    _ = ((d.prod fun _ k ↦ (k ! : R)) * d.multinomial) * coeff d.degree f *
        d.prod (fun i k ↦ a i ^ k) := by ac_rfl
    _ = _ := by rw [hfact]

/-- A linear pullback with unit-norm coefficients on the tested support preserves the norm
of the factorial-scaled coefficient. -/
theorem norm_prod_factorial_mul_coeff_subst_sum_smul_X [SeminormedCommRing R] [NormMulClass R]
    (f : R⟦X⟧) (a : σ → R) (d : σ →₀ ℕ) (ha : ∀ i ∈ d.support, ‖a i‖ = 1) :
    ‖(d.prod fun _ k ↦ (k ! : R)) *
        MvPowerSeries.coeff d (f.subst (∑ i, a i • MvPowerSeries.X i))‖ =
      ‖(d.degree ! : R) * coeff d.degree f‖ := by
  rw [prod_factorial_mul_coeff_subst_sum_smul_X]
  by_cases hd : d = 0
  · simp [hd]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
  have : NormOneClass R := ⟨by
    simpa only [mul_one, ha i hi, one_mul] using (norm_mul (a i) (1 : R)).symm⟩
  have hprod : ∏ i ∈ d.support, ‖a i ^ d i‖ = 1 :=
    Finset.prod_eq_one fun i hi ↦ by rw [norm_pow, ha i hi, one_pow]
  rw [norm_mul, Finsupp.prod, norm_prod, hprod, mul_one]

end PowerSeries
