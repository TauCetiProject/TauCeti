/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Primitive
import Mathlib.Algebra.Module.Rat
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Formal differential equations

A first-order differential equation `y' = Φ(y)` for formal power series, with initial value
`y(0) = c`, has exactly one solution over a commutative `ℚ`-algebra as soon as the right-hand side
`Φ` respects congruences modulo powers of `X`: if `y ≡ z` modulo `Xⁿ`, then `Φ(y) ≡ Φ(z)` modulo
`Xⁿ`. Indeed, the equation `(n + 1) [Xⁿ⁺¹] y = [Xⁿ] Φ(y)` then determines the coefficients of `y`
one after the other. Uniqueness only needs division by positive integers to be unique.

This covers the classical equations of formal calculus:

* the linear equation `y' = a y`, whose solutions are `c exp(∫ a)`;
* the equation `y' = F(X, y)` for every two-variable series `F`, with `y(0) = 0`, and its
  autonomous case `y' = g(y)`;
* the equation `y' = F(y)` for a polynomial `F` with power series coefficients, at every initial
  value.

In the second case the initial value has to be `0` for `F(X, y)` to be defined; in the third, `F`
is a polynomial in `y`, so no such condition is needed.

## Main results

* `PowerSeries.eq_of_derivative_eq_of_X_pow_dvd`,
  `PowerSeries.existsUnique_derivative_eq_of_X_pow_dvd`: uniqueness and existence for `y' = Φ(y)`.
* `PowerSeries.derivative_eq_mul_iff`: `y' = a y` and `y(0) = c` if and only if
  `y = c exp(∫ a)`.
* `PowerSeries.existsUnique_derivative_eq_subst`: `y' = F(X, y)` has exactly one solution with
  `y(0) = 0`, for every `F ∈ A⟦x, y⟧`.
* `PowerSeries.existsUnique_derivative_eq_eval`: `y' = F(y)` has exactly one solution with
  `y(0) = c`, for every polynomial `F` with coefficients in `A⟦X⟧` and every `c`.
* `PowerSeries.eq_of_derivative_eq_subst`,
  `PowerSeries.existsUnique_zero_constant_derivative_eq_subst`: the autonomous equation
  `y' = g(y)` with `y(0) = 0`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Example 1.1.11, p. 9: the linear
  equation.
* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, 1.1.5(3), p. 4: a series is
  determined by its derivative and its constant coefficient.
* S. K. Lando, *Lectures on Generating Functions*, AMS, 2003, Theorem 5.10, p. 82: polynomial
  right-hand sides.
* B. Braams, `lean-COMB`, file `COMB/FormalSeries/DifferentialEquation.lean`
  (<https://github.com/bjbraams/lean-COMB>), proves the linear equation and the equation
  `y' = F(X, y)` in other forms.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

section General

/-- **Uniqueness for `y' = Φ(y)`.** Over a ring with unique division by positive integers, let `Φ`
respect congruences modulo powers of `X` between series of constant coefficient `c`. Then two
series of constant coefficient `c` that both solve `y' = Φ(y)` are equal. -/
theorem eq_of_derivative_eq_of_X_pow_dvd [HasUniqueDiv R] {Φ : R⟦X⟧ → R⟦X⟧} {c : R}
    (hΦ : ∀ {y z : R⟦X⟧} {n : ℕ}, constantCoeff y = c → constantCoeff z = c →
      X ^ n ∣ y - z → X ^ n ∣ Φ y - Φ z)
    {y z : R⟦X⟧} (hy : constantCoeff y = c) (hz : constantCoeff z = c)
    (hdy : d⁄dX y = Φ y) (hdz : d⁄dX z = Φ z) : y = z := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp only [coeff_zero_eq_constantCoeff_apply, hy, hz]
    have he : X ^ (n + 1) ∣ y - z := X_pow_dvd_iff.mpr fun k hk ↦ by
      rw [map_sub, ih k hk, sub_self]
    have hd := X_pow_dvd_iff.mp (hΦ hy hz he) n n.lt_succ_self
    rw [map_sub, ← hdy, ← hdz, sub_eq_zero, coeff_derivative, coeff_derivative] at hd
    apply nsmul_right_injective (Nat.succ_ne_zero n)
    simpa only [nsmul_eq_mul, Nat.cast_succ, mul_comm ((n : R) + 1)] using hd

/-- The coefficients of the solution of `y' = Φ(y)` with `y(0) = c`: the coefficient at `n + 1`
is that of the primitive of `Φ` applied to the truncation of the solution through degree `n`. -/
private noncomputable def solutionCoeff [Algebra ℚ R] (Φ : R⟦X⟧ → R⟦X⟧) (c : R) : ℕ → R
  | 0 => c
  | n + 1 => coeff (n + 1) (primitive (Φ
      (∑ i : Fin (n + 1), C (solutionCoeff Φ c i) * X ^ (i : ℕ))))
termination_by n => n

/-- **Existence and uniqueness for `y' = Φ(y)`.** Over a commutative `ℚ`-algebra, let `Φ` respect
congruences modulo powers of `X` between series of constant coefficient `c`. Then exactly one
series `y` has constant coefficient `c` and solves `y' = Φ(y)`. -/
theorem existsUnique_derivative_eq_of_X_pow_dvd [Algebra ℚ R] (Φ : R⟦X⟧ → R⟦X⟧) (c : R)
    (hΦ : ∀ {y z : R⟦X⟧} {n : ℕ}, constantCoeff y = c → constantCoeff z = c →
      X ^ n ∣ y - z → X ^ n ∣ Φ y - Φ z) :
    ∃! y : R⟦X⟧, constantCoeff y = c ∧ d⁄dX y = Φ y := by
  let y : R⟦X⟧ := mk (solutionCoeff Φ c)
  have hy : constantCoeff y = c := by
    simp [y, ← coeff_zero_eq_constantCoeff_apply, solutionCoeff]
  have hfix : y = C c + primitive (Φ y) := by
    ext n
    rcases n with _ | n
    · simp [hy]
    -- The coefficient at `n + 1` only sees the truncation `t` of `y` through degree `n`.
    let t : R⟦X⟧ := ∑ i : Fin (n + 1), C (solutionCoeff Φ c i) * X ^ (i : ℕ)
    have ht : X ^ (n + 1) ∣ y - t := X_pow_dvd_iff.mpr fun k hk ↦ by
      simp only [t, map_sub, coeff_sum_C_mul_X_pow, dite_eq_left hk, y, coeff_mk, sub_self]
    have ht₀ : constantCoeff t = c := by
      have h := X_pow_dvd_iff.mp ht 0 n.succ_pos
      rwa [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hy,
        sub_eq_zero, eq_comm] at h
    have h := X_pow_dvd_iff.mp (hΦ hy ht₀ ht) n n.lt_succ_self
    rw [map_sub, sub_eq_zero] at h
    have he : coeff (n + 1) y = coeff (n + 1) (primitive (Φ t)) := by
      simp only [y, coeff_mk, solutionCoeff, t]
    simpa only [map_add, coeff_C, Nat.add_one_ne_zero, ite_false, zero_add, coeff_succ_primitive,
      h] using he
  have hdy : d⁄dX y = Φ y := (eq_C_add_primitive_iff.mp hfix).1
  have : HasUniqueDiv R := .of_module_rat R
  exact ⟨y, ⟨hy, hdy⟩, fun z hz ↦ eq_of_derivative_eq_of_X_pow_dvd hΦ hz.1 hy hz.2 hdy⟩

end General

section Autonomous

/-- Over an additively torsion-free ring, two zero-constant solutions of `y' = h(y)` agree. -/
theorem eq_of_derivative_eq_subst [HasUniqueDiv R] {f g h : R⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hdf : d⁄dX f = h.subst f) (hdg : d⁄dX g = h.subst g) : f = g :=
  eq_of_derivative_eq_of_X_pow_dvd (fun hy _ hyz ↦ X_pow_dvd_subst_sub_subst hy hyz h) hf hg hdf
    hdg

/-- The autonomous differential equation `y' = g(y)` has a unique formal solution
with `y(0) = 0` over a commutative `ℚ`-algebra. -/
theorem existsUnique_zero_constant_derivative_eq_subst [Algebra ℚ R] (g : R⟦X⟧) :
    ∃! y : R⟦X⟧, constantCoeff y = 0 ∧ d⁄dX y = g.subst y :=
  existsUnique_derivative_eq_of_X_pow_dvd _ 0 fun hy _ hyz ↦ X_pow_dvd_subst_sub_subst hy hyz g

end Autonomous

section RatAlgebra

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **The linear differential equation.** Over a commutative `ℚ`-algebra, `y' = a y` and
`y(0) = c` if and only if `y = c exp(∫ a)`, where `∫ a` is the primitive of `a` with constant
coefficient `0`. -/
theorem derivative_eq_mul_iff {a y : A⟦X⟧} {c : A} :
    d⁄dX y = a * y ∧ constantCoeff y = c ↔ y = C c * (exp A).subst (primitive a) := by
  have hp : constantCoeff (primitive a) = 0 := constantCoeff_primitive a
  have hd : d⁄dX (C c * (exp A).subst (primitive a)) = a * (C c * (exp A).subst (primitive a)) := by
    rw [Derivation.leibniz, derivative_C, smul_zero, add_zero,
      derivative_subst_exp (HasSubst.of_constantCoeff_zero' hp), derivative_primitive, smul_eq_mul]
    ring
  have h₀ : constantCoeff (C c * (exp A).subst (primitive a)) = c := by
    rw [map_mul, constantCoeff_C, constantCoeff_subst_exp hp, mul_one]
  have : HasUniqueDiv A := .of_module_rat A
  refine ⟨fun h ↦ eq_of_derivative_eq_of_X_pow_dvd (Φ := (a * ·)) (fun _ _ hyz ↦ ?_) h.2 h₀ h.1 hd,
    fun h ↦ h ▸ ⟨hd, h₀⟩⟩
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right hyz a

/-- **The equation `y' = F(X, y)`.** Over a commutative `ℚ`-algebra, for every power series
`F(x, y)` in two variables there is exactly one power series `y` with `y(0) = 0` and
`y' = F(X, y)`. -/
theorem existsUnique_derivative_eq_subst (F : MvPowerSeries (Fin 2) A) :
    ∃! y : A⟦X⟧, constantCoeff y = 0 ∧ d⁄dX y = F.subst ![(X : A⟦X⟧), y] :=
  existsUnique_derivative_eq_of_X_pow_dvd _ 0 fun hy hz hyz ↦
    X_pow_dvd_subst_sub_subst_of_forall_dvd F (hasSubst_pair constantCoeff_X hy)
      (hasSubst_pair constantCoeff_X hz) fun s ↦ by fin_cases s <;> simp [hyz]

/-- **The equation `y' = F(y)` for a polynomial `F`.** Over a commutative `ℚ`-algebra, for every
polynomial `F` with coefficients in `A⟦X⟧` and every `c`, there is exactly one power series `y`
with `y(0) = c` and `y' = F(y)`. -/
theorem existsUnique_derivative_eq_eval (F : Polynomial A⟦X⟧) (c : A) :
    ∃! y : A⟦X⟧, constantCoeff y = c ∧ d⁄dX y = F.eval y :=
  existsUnique_derivative_eq_of_X_pow_dvd _ c fun _ _ hyz ↦
    hyz.trans (Polynomial.sub_dvd_eval_sub _ _ F)

end RatAlgebra

end PowerSeries
