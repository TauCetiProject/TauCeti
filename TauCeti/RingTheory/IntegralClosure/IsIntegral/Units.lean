/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import TauCeti.Algebra.Algebra.Sylvester
import TauCeti.Algebra.Polynomial.Reverse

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
* `Polynomial.exists_unit_sub_isIntegral_inv_of_isUnit_eval`: if `p(x) = 0` and `p(c)`
  is a unit in the coefficient ring, then `x - c` is a unit with integral inverse.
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
    have he : IsUnit (aeval (algebraMap R A c) p) := by
      rw [aeval_algebraMap_apply_eq_algebraMap_eval]
      exact hc.map _
    simpa only [neg_sub] using
      (Commute.isUnit_sub_of_aeval_eq_zero (Algebra.commutes c x) hx he).neg
  refine ⟨hu.unit, hu.unit_spec, q.reverse, ?_, ?_⟩
  · apply monic_of_natDegree_le_of_coeff_eq_one q.natDegree q.reverse_natDegree_le
    exact (coeff_reflect_self q q.natDegree).trans hq
  · let : Invertible (↑hu.unit : A) := hu.unit.invertible
    rw [← invOf_units hu.unit, eval₂_reverse_eq_zero_iff']
    simpa only [aeval_def, hu.unit_spec] using hy
