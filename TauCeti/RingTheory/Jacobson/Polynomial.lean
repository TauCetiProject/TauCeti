/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Values of polynomials on the Jacobson radical

A polynomial `P` over a commutative ring satisfies `P(x) ≡ P(0)` modulo `x`. If `x` lies in the
Jacobson radical and the constant term `P(0)` is a unit, then `P(x)` is a unit.

Applying this to the translated linear cofactor `(f /ₘ (X - C a)).comp (X + C a)` at `b - a` shows
that when `b - a` lies in the Jacobson radical and `f'(a)` is a unit, the difference `f(b) - f(a)`
is a unit multiple of `b - a`, and therefore lies in an ideal `K` exactly when `b - a` does.

## Main results

* `Polynomial.isUnit_eval_of_isUnit_coeff_zero_of_mem_jacobson`: a polynomial with unit constant
  term takes unit values on the Jacobson radical.
* `Polynomial.isUnit_aeval_iff_isUnit_coeff_zero_of_mem_jacobson`: evaluation at an element of
  the Jacobson radical detects unit constant coefficients when the scalar map is local.
* `Polynomial.eval_sub_eval_mem_iff_sub_mem`: if `b - a` lies in the Jacobson radical and `f'(a)`
  is a unit, then `f(b) - f(a) ∈ K ↔ b - a ∈ K` for every ideal `K`.
* `Ideal.pow_sub_pow_mem_iff_of_sub_mem_jacobson`: if `x - y` lies in the Jacobson radical
  and `y` is a unit, raising to a unit exponent preserves and reflects congruence of `x` and `y`
  modulo any ideal.
-/

public section

namespace Polynomial

/-- Evaluation at an element of the Jacobson radical is a unit exactly when the polynomial's
constant coefficient is a unit, provided the scalar map reflects units. -/
theorem isUnit_aeval_iff_isUnit_coeff_zero_of_mem_jacobson
    {R S : Type*} [CommRing R] [Ring S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (f : R[X]) {x : S} (hx : x ∈ Ring.jacobson S) :
    IsUnit (aeval x f) ↔ IsUnit (f.coeff 0) := by
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := f)
  have hf : aeval x f = algebraMap R S (f.coeff 0) + x * aeval x q := by
    have h := congrArg (aeval x) hq
    simp only [map_sub, aeval_C, map_mul, aeval_X] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  rw [hf, TauCeti.Ring.isUnit_add_iff_of_mem_jacobson (Ideal.mul_mem_right _ _ hx),
    isUnit_map_iff]

/-- A polynomial whose constant term is a unit takes unit values on the Jacobson radical. -/
theorem isUnit_eval_of_isUnit_coeff_zero_of_mem_jacobson {R : Type*} [CommRing R] {P : R[X]}
    (hP : IsUnit (P.coeff 0)) {x : R} (hx : x ∈ Ring.jacobson R) : IsUnit (P.eval x) := by
  have : IsLocalHom (algebraMap R R) := by
    simpa only [Algebra.algebraMap_self] using isLocalHom_id R
  simpa only [coe_aeval_eq_eval] using
    (isUnit_aeval_iff_isUnit_coeff_zero_of_mem_jacobson P hx).2 hP

/-- If `b - a` lies in the Jacobson radical of `R` and `f'(a)` is a unit, then `f(b) - f(a)` lies
in an ideal `K` exactly when `b - a` does: by monic division,
`f(b) - f(a) = (b - a) * (f /ₘ (X - C a)).eval b`, and the cofactor evaluates to the unit `f'(a)`
at `a`, so its value at `b` is also a unit. -/
theorem eval_sub_eval_mem_iff_sub_mem {R : Type*} [CommRing R] (f : R[X]) {K : Ideal R}
    {a b : R} (hba : b - a ∈ Ring.jacobson R) (hu : IsUnit (f.derivative.eval a)) :
    f.eval b - f.eval a ∈ K ↔ b - a ∈ K := by
  set q := f /ₘ (X - C a)
  have hfac : f.eval b - f.eval a = (b - a) * q.eval b := by
    simpa [q, modByMonic_X_sub_C_eq_C_eval] using
      congrArg (eval b) (X_sub_C_mul_divByMonic_eq_sub_modByMonic f a).symm
  have hq : IsUnit (q.eval b) := by
    have h0 : IsUnit ((q.comp (X + C a)).coeff 0) := by
      simpa [q, coeff_zero_eq_eval_zero, eval_comp] using hu
    simpa [eval_comp] using isUnit_eval_of_isUnit_coeff_zero_of_mem_jacobson h0 hba
  rw [hfac, K.mul_unit_mem_iff_mem hq]

end Polynomial

/-- If `x` agrees with a unit `y` modulo the Jacobson radical, a unit exponent
preserves and reflects their congruence modulo any ideal. -/
theorem Ideal.pow_sub_pow_mem_iff_of_sub_mem_jacobson {R : Type*} [CommRing R] {n : ℕ}
    (J : Ideal R) (hn : IsUnit (n : R))
    {x y : R} (hxy : x - y ∈ Ring.jacobson R) (hy : IsUnit y) :
    x ^ n - y ^ n ∈ J ↔ x - y ∈ J := by
  simpa using (Polynomial.X ^ n).eval_sub_eval_mem_iff_sub_mem (K := J) hxy
    (by simpa [Polynomial.derivative_X_pow] using hn.mul (hy.pow (n - 1)))
