/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Annihilating polynomials of units with integral inverses

If `y` is a unit of a (possibly noncommutative) `K`-algebra `A` whose inverse is integral over the
commutative ring `K`, reversing a monic polynomial annihilating `y⁻¹` produces a polynomial
`p : K[X]` with constant term `p.coeff 0 = 1` and `Polynomial.aeval y p = 0`
(`IsUnit.exists_coeff_zero_eq_one_and_aeval_eq_zero`).

Conversely, if an annihilating polynomial `p` takes a unit value at a scalar `c`, translate
by `c` and multiply by `p(c)⁻¹` to make the constant term one. Reversing this normalized
polynomial gives a monic equation for the inverse of the difference.
This generalizes the polynomial step of `exists_integral_blowup` in
`GromovWitten/Algebra/TameFactorization.lean` (GromovWitten Contributors, Apache 2.0).

## Main results

* `IsUnit.exists_coeff_zero_eq_one_and_aeval_eq_zero`: a unit `y` with `IsIntegral K (↑hy.unit⁻¹)`
  is annihilated by a polynomial `p : K[X]` with `p.coeff 0 = 1`.
* `IsUnit.exists_monic_and_coeff_zero_eq_one_and_aeval_eq_zero`: if `y` is integral as well, then
  `p` can be chosen monic.
* `Polynomial.exists_unit_sub_isIntegral_inv_of_isUnit_eval`: if `p(x) = 0` and `p(c)`
  is a unit in the coefficient ring, then `x - c` is a unit with integral inverse.
* `Units.isIntegral_inv_of_aeval_eq_zero`: a unit annihilated by a polynomial whose constant term is
  a unit has an integral inverse.
* `Units.isIntegral_and_isIntegral_inv_of_pow_apply_eq_smul`: if a monic polynomial whose constant
  term is a unit annihilates an automorphism of a module, then a unit eigenvalue of one of its
  powers and its inverse are integral, if only `0` annihilates the eigenvector.
-/

public section

open Polynomial

/-- If `y` is a unit of an algebra `A` over a commutative ring `K` and its inverse is integral
over `K`, then `y` is annihilated by a polynomial `p : K[X]` with constant term `p.coeff 0 = 1`. -/
theorem IsUnit.exists_coeff_zero_eq_one_and_aeval_eq_zero {K A : Type*} [CommRing K] [Ring A]
    [Algebra K A] {y : A} (hy : IsUnit y) (hy_int : IsIntegral K (↑hy.unit⁻¹ : A)) :
    ∃ p : K[X], p.coeff 0 = 1 ∧ aeval y p = 0 := by
  obtain ⟨r, hr_monic, hr⟩ := hy_int
  refine ⟨r.reverse, ?_, ?_⟩
  · rw [coeff_zero_reverse, hr_monic.leadingCoeff]
  · let : Invertible (↑hy.unit⁻¹ : A) := hy.unit⁻¹.invertible
    have hinv : ⅟(↑hy.unit⁻¹ : A) = y := by simp
    rw [aeval_def, ← hinv, eval₂_reverse_eq_zero_iff']
    exact hr

/-- If `y` is a unit of an algebra `A` over a commutative ring `K` and both `y` and its inverse are
integral over `K`, then `y` is annihilated by a monic polynomial `p : K[X]` with constant term
`p.coeff 0 = 1`. -/
theorem IsUnit.exists_monic_and_coeff_zero_eq_one_and_aeval_eq_zero {K A : Type*} [CommRing K]
    [Ring A] [Algebra K A] {y : A} (hy : IsUnit y) (hy_int : IsIntegral K y)
    (hy_inv_int : IsIntegral K (↑hy.unit⁻¹ : A)) :
    ∃ p : K[X], p.Monic ∧ p.coeff 0 = 1 ∧ aeval y p = 0 := by
  obtain ⟨f, hf, hfy⟩ := hy_int
  obtain ⟨g, hg, hgy⟩ := hy.exists_coeff_zero_eq_one_and_aeval_eq_zero hy_inv_int
  rw [← aeval_def] at hfy
  -- adding `X ^ k * f` for large `k` to `g` keeps the constant term and makes the sum monic
  refine ⟨X ^ (g.natDegree + 1) * f + g, ?_, by simp [mul_coeff_zero, hg], by simp [hfy, hgy]⟩
  nontriviality K
  refine ((monic_X_pow _).mul hf).add_of_left (degree_lt_degree ?_)
  rw [(monic_X_pow _).natDegree_mul hf, natDegree_X_pow]
  lia

/-- If an annihilating polynomial of `x` takes a unit value at `c`, then `x - c` is a unit
with integral inverse. For the slope `x = a / b` and `c = -μ`, this gives the integrality
of `b / (a + μ * b)` in the blow-up step of tame symbol factorization. -/
theorem Polynomial.exists_unit_sub_isIntegral_inv_of_isUnit_eval
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (p : R[X]) {x : A} {c : R}
    (hx : aeval x p = 0) (hc : IsUnit (p.eval c)) :
    ∃ u : Aˣ, (u : A) = x - algebraMap R A c ∧ IsIntegral R (↑u⁻¹ : A) := by
  let q := C (↑hc.unit⁻¹ : R) * taylor c p
  have hq : q.coeff 0 = 1 := by
    unfold q
    rw [coeff_C_mul, taylor_coeff_zero, hc.val_inv_mul]
  have hy : aeval (x - algebraMap R A c) q = 0 := by
    simp [q, taylor_apply, aeval_comp, hx]
  have hu : IsUnit (x - algebraMap R A c) := by
    simpa using isUnit_aeval_of_isCoprime hx (p.isCoprime_X_sub_C_iff_isUnit_eval.mpr hc).symm
  refine ⟨hu.unit, hu.unit_spec, q.reverse, ?_, ?_⟩
  · apply monic_of_natDegree_le_of_coeff_eq_one q.natDegree q.reverse_natDegree_le
    rw [Polynomial.reverse, coeff_reflect_self, hq]
  · let : Invertible (↑hu.unit : A) := hu.unit.invertible
    rw [← invOf_units hu.unit, eval₂_reverse_eq_zero_iff']
    simpa only [aeval_def, hu.unit_spec] using hy

/-- If a polynomial over `R` whose constant term is a unit annihilates a unit of an `R`-algebra,
then the inverse of this unit is integral over `R`. -/
theorem Units.isIntegral_inv_of_aeval_eq_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (u : Aˣ) {p : R[X]} (hu : aeval (u : A) p = 0) (hp : IsUnit (p.coeff 0)) :
    IsIntegral R (↑u⁻¹ : A) := by
  obtain ⟨v, hv, hint⟩ := p.exists_unit_sub_isIntegral_inv_of_isUnit_eval hu (c := 0)
    (by rwa [← coeff_zero_eq_eval_zero])
  rw [map_zero, sub_zero] at hv
  rwa [← Units.ext hv]

/-- **Unit eigenvalues of a power are integral with their inverses.** Let a monic polynomial over
`R` with invertible constant term annihilate the automorphism `u` of a module over an `R`-algebra
`B`, and suppose that `u ^ n` acts on `x` by a unit `y` of `B`. If only `0` in `B` annihilates `x`,
then `y` and its inverse are integral over `R`. -/
theorem Units.isIntegral_and_isIntegral_inv_of_pow_apply_eq_smul {R B M : Type*} [CommRing R]
    [CommRing B] [Algebra R B] [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    {u : (Module.End B M)ˣ} {p : R[X]} (hp : p.Monic) (hp0 : IsUnit (p.coeff 0))
    (hu : aeval (u : Module.End B M) p = 0) {n : ℕ} {y : Bˣ} {x : M}
    (h : ((u : Module.End B M) ^ n) x = (y : B) • x) (hx : Function.Injective fun c : B ↦ c • x) :
    IsIntegral R (y : B) ∧ IsIntegral R (↑y⁻¹ : B) := by
  have hint : IsIntegral R (u : Module.End B M) := ⟨p, hp, by rwa [← aeval_def]⟩
  refine ⟨(hint.pow n).of_apply_eq_smul h hx,
    ((u.isIntegral_inv_of_aeval_eq_zero hu hp0).pow n).of_apply_eq_smul ?_ hx⟩
  have h1 : ((↑u⁻¹ : Module.End B M) ^ n) (((u : Module.End B M) ^ n) x) = x := by
    rw [← mul_apply_eq_comp, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow,
      Units.inv_mul, one_apply_eq_self]
  rw [h, map_smul] at h1
  rw [← Units.smul_def, eq_inv_smul_iff, Units.smul_def, h1]
