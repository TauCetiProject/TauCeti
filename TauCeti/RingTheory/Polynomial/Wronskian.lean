/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Further properties of the Wronskian of two polynomials

This file adds six facts about Mathlib's Wronskian `W(a, b) = a b' - a' b` of two polynomials:
it commutes with coefficient ring maps, it is unchanged when a constant multiple of `a` is
subtracted from `b`, a root of multiplicity `n` of `b` is a root of multiplicity at least
`n - 1` of `W(a, b)`, its coefficient in degree `deg a + deg b - 1` is
`(deg b - deg a) · leadingCoeff a · leadingCoeff b`, over a domain, away from the roots of
`W(a, b)` every combination of `a` and `b` has at most simple roots, and `W(a, b)` has degree
at most `2 d - 2` when `a` and `b` have degree at most `d`.

The first three are the steps of Thue's argument that transport vanishing of a polynomial pair
at a point to its Wronskian.

## Main results

* `Polynomial.map_wronskian`: `W(a, b)` commutes with coefficient ring maps.
* `Polynomial.wronskian_sub_C_mul_right`: `W(a, b - c a) = W(a, b)` for a constant `c`.
* `Polynomial.pow_sub_one_dvd_wronskian_right`: if `q ^ n ∣ b`, then `q ^ (n - 1) ∣ W(a, b)`.
* `Polynomial.coeff_wronskian_natDegree_add_natDegree_sub_one`: the coefficient of `W(a, b)` in
  degree `deg a + deg b - 1` is `(deg b - deg a) · leadingCoeff a · leadingCoeff b`.
* `Polynomial.rootMultiplicity_smul_add_smul_le_one`: at a point `x` with `W(a, b)(x) ≠ 0`, every
  combination `c • a + d • b` has root multiplicity at most one.
* `Polynomial.natDegree_wronskian_le`: if `deg a ≤ d` and `deg b ≤ d`, then
  `deg W(a, b) ≤ 2 d - 2`.
-/

public section

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The Wronskian commutes with coefficient ring maps. -/
@[simp]
theorem map_wronskian (f : R →+* S) (a b : R[X]) :
    (wronskian a b).map f = wronskian (a.map f) (b.map f) := by
  simp only [wronskian, Polynomial.map_sub, Polynomial.map_mul, derivative_map]

/-- The Wronskian `W(a, b)` does not change when a constant multiple of `a` is subtracted
from `b`. -/
@[simp]
theorem wronskian_sub_C_mul_right (a b : R[X]) (c : R) :
    wronskian a (b - C c * a) = wronskian a b := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
  ring

/-- If `q ^ n` divides `b`, then `q ^ (n - 1)` divides the Wronskian `W(a, b)`. -/
theorem pow_sub_one_dvd_wronskian_right {a b q : R[X]} {n : ℕ} (h : q ^ n ∣ b) :
    q ^ (n - 1) ∣ wronskian a b :=
  dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd h) _)
    (dvd_mul_of_dvd_right ((pow_dvd_pow q (Nat.sub_le n 1)).trans h) _)

/-- The coefficient of the Wronskian `W(a, b) = a b' - a' b` in degree `deg a + deg b - 1` is
`(deg b - deg a) · leadingCoeff a · leadingCoeff b`: in that degree, `a b'` and `a' b` have
coefficients `deg b` and `deg a` times `leadingCoeff a · leadingCoeff b`. For example, if
`deg b = deg a + 1`, then the coefficient of `W(a, b)` in degree `2 deg a` is
`leadingCoeff a · leadingCoeff b`. -/
theorem coeff_wronskian_natDegree_add_natDegree_sub_one (a b : R[X]) :
    (wronskian a b).coeff (a.natDegree + b.natDegree - 1) =
      ((b.natDegree : R) - a.natDegree) * (a.leadingCoeff * b.leadingCoeff) := by
  rw [wronskian, coeff_sub, coeff_mul_derivative_natDegree_add_natDegree_sub_one,
    mul_comm (derivative a), add_comm a.natDegree,
    coeff_mul_derivative_natDegree_add_natDegree_sub_one]
  ring

/-- **Away from the roots of the Wronskian, combinations have simple roots.** Over a domain, at a
point `x` that is not a root of `W(a, b)`, every combination `c • a + d • b` has root multiplicity
at most one at `x`: a double root of a nonzero combination would give
`c W(a, b)(x) = d W(a, b)(x) = 0`. -/
theorem rootMultiplicity_smul_add_smul_le_one [IsDomain R] {a b : R[X]} {x : R}
    (hW : (wronskian a b).eval x ≠ 0) (c d : R) :
    (c • a + d • b).rootMultiplicity x ≤ 1 := by
  rcases eq_or_ne (c • a + d • b) 0 with h0 | hne
  · simp [h0]
  by_contra! h2
  obtain ⟨h₀, h₁⟩ := (one_lt_rootMultiplicity_iff_isRoot hne).1 h2
  simp only [IsRoot, derivative_add, derivative_smul, eval_add, eval_smul, smul_eq_mul] at h₀ h₁
  have hc : c * (wronskian a b).eval x = 0 := by
    rw [wronskian, eval_sub, eval_mul, eval_mul]
    linear_combination (eval x (derivative b)) * h₀ - (eval x b) * h₁
  have hd : d * (wronskian a b).eval x = 0 := by
    rw [wronskian, eval_sub, eval_mul, eval_mul]
    linear_combination (eval x a) * h₁ - (eval x (derivative a)) * h₀
  obtain rfl := (mul_eq_zero.1 hc).resolve_right hW
  obtain rfl := (mul_eq_zero.1 hd).resolve_right hW
  exact hne (by simp)

/-- If `a` and `b` have degree at most `d`, then the Wronskian `W(a, b)` has degree at most
`2 d - 2`, one less than the bound `deg a + deg b - 1` of `Polynomial.natDegree_wronskian_lt_add`
when `deg a = deg b = d`: in degree `2 d - 1` the coefficients of `a b'` and `a' b` cancel. For
example, the derivative `W(Q, P) / Q²` of a rational function `P / Q` of degree `d` has a
numerator of degree at most `2 d - 2`. -/
theorem natDegree_wronskian_le {a b : R[X]} {d : ℕ} (ha : a.natDegree ≤ d)
    (hb : b.natDegree ≤ d) : (wronskian a b).natDegree ≤ 2 * d - 2 := by
  by_cases hw : wronskian a b = 0
  · simp [hw]
  have hlt := natDegree_wronskian_lt_add hw
  by_cases hab : a.natDegree = d ∧ b.natDegree = d
  · -- The coefficient in degree `2 d - 1` vanishes, so the degree is not `2 d - 1`.
    have hc : (wronskian a b).coeff (a.natDegree + b.natDegree - 1) = 0 := by
      rw [coeff_wronskian_natDegree_add_natDegree_sub_one, hab.1, hab.2, sub_self, zero_mul]
    have hne : (wronskian a b).natDegree ≠ a.natDegree + b.natDegree - 1 := fun h ↦
      hw (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, h, hc]))
    omega
  · omega

end Polynomial
