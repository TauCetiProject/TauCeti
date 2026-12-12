/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.Jacobi.Recurrence

/-!
# The Jacobi polynomials with parameters `-1/2, -1/2` are scaled Chebyshev polynomials

The Jacobi polynomial `Pₙ^{(-1/2,-1/2)}` is the Chebyshev polynomial `Tₙ` of the first kind times
the constant `(1/2)ₙ / n!`, its value at `1` (DLMF 18.7.3). The constant cannot be dropped: at
`n = 1` the Jacobi polynomial is `X / 2` and `T₁ = X`.

The proof compares the three-term recurrences: at `α = β = -1/2` the recurrence of the Jacobi
polynomials (`Polynomial.jacobi_succ_succ`) is the recurrence `Tₙ₊₂ = 2 X Tₙ₊₁ - Tₙ`
(`Polynomial.Chebyshev.T_add_two`) multiplied by the scale.

## Main statements

* `Polynomial.jacobi_neg_half_neg_half_eq_C_mul_T`:
  `Pₙ^{(-1/2,-1/2)} = C ((1/2)ₙ / n!) * Tₙ` over every commutative `ℚ`-algebra, with the scale
  written as the image of a rational number.
* `Polynomial.jacobi_neg_half_neg_half_eq_T`: the same identity with the scale as a scalar.

## References

* NIST Digital Library of Mathematical Functions, equation 18.7.3.
-/

public section

open scoped Nat

namespace Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `P₁^{(-1/2,-1/2)} = X / 2`. -/
private theorem jacobi_neg_half_neg_half_one :
    jacobi (algebraMap ℚ R (-1 / 2)) (algebraMap ℚ R (-1 / 2)) 1 =
      C (algebraMap ℚ R (1 / 2)) * X := by
  have h := congrArg (fun q => C (algebraMap ℚ R q)) (show (2 : ℚ) * (1 / 2) = 1 by norm_num)
  have hneg := congrArg (algebraMap ℚ R) (show (-1 / 2 : ℚ) = -(1 / 2) by norm_num)
  simp only [map_mul, map_ofNat, map_one, map_neg] at h hneg
  rw [jacobi_one, hneg, Algebra.smul_def, Polynomial.algebraMap_apply]
  simp only [map_add, map_neg, map_one, map_ofNat]
  linear_combination -(1 - C (algebraMap ℚ R (1 / 2)) + C (algebraMap ℚ R (1 / 2)) * X) * h

/-- `Pₙ^{(-1/2,-1/2)} = ((1/2)ₙ / n!) Tₙ`, with the scale written as the image of a rational
number. -/
theorem jacobi_neg_half_neg_half_eq_C_mul_T (n : ℕ) :
    jacobi (algebraMap ℚ R (-1 / 2)) (algebraMap ℚ R (-1 / 2)) n =
      C (algebraMap ℚ R ((ascPochhammer ℚ n).eval (1 / 2) / n !)) * Chebyshev.T R n := by
  -- the scale `rₖ = (1/2)ₖ / k!` satisfies `rₖ₊₁ = rₖ (2k + 1) / (2k + 2)`
  have hr (k : ℕ) : (ascPochhammer ℚ (k + 1)).eval (1 / 2) / (k + 1)! =
      (ascPochhammer ℚ k).eval (1 / 2) / k ! * ((2 * k + 1) / (2 * k + 2)) := by
    rw [ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [jacobi_neg_half_neg_half_one, ascPochhammer_one, eval_X, Nat.factorial_one,
      Nat.cast_one, div_one, Chebyshev.T_one]
  | more n ih₀ ih₁ =>
    -- the coefficients of the recurrence at `α = β = -1/2`, as rational numbers
    have ha :
        (2 * (n + 2) * (n + -1 / 2 + -1 / 2 + 2) * (2 * n + -1 / 2 + -1 / 2 + 2) : ℚ) ≠ 0 := by
      rw [show (2 * (n + 2) * (n + -1 / 2 + -1 / 2 + 2) * (2 * n + -1 / 2 + -1 / 2 + 2) : ℚ) =
        2 * (n + 2) * (n + 1) * (2 * n + 1) by ring]
      positivity
    have k₁ := congrArg (fun q => C (algebraMap ℚ R q)) (show
      (2 * n + -1 / 2 + -1 / 2 + 3) * ((2 * n + -1 / 2 + -1 / 2 + 4) *
        (2 * n + -1 / 2 + -1 / 2 + 2)) *
        ((ascPochhammer ℚ (n + 1)).eval (1 / 2) / (n + 1)!) =
      2 * (n + 2) * (n + -1 / 2 + -1 / 2 + 2) * (2 * n + -1 / 2 + -1 / 2 + 2) *
        ((ascPochhammer ℚ (n + 2)).eval (1 / 2) / (n + 2)!) * 2 by
      rw [hr (n + 1)]
      push_cast
      field_simp
      ring)
    have k₂ := congrArg (fun q => C (algebraMap ℚ R q)) (show
      2 * (n + 1 + -1 / 2) * (n + 1 + -1 / 2) * (2 * n + -1 / 2 + -1 / 2 + 4) *
        ((ascPochhammer ℚ n).eval (1 / 2) / n !) =
      2 * (n + 2) * (n + -1 / 2 + -1 / 2 + 2) * (2 * n + -1 / 2 + -1 / 2 + 2) *
        ((ascPochhammer ℚ (n + 2)).eval (1 / 2) / (n + 2)!) by
      rw [hr (n + 1), hr n]
      push_cast
      field_simp
      ring)
    have hJ := jacobi_succ_succ (algebraMap ℚ R (-1 / 2)) (algebraMap ℚ R (-1 / 2)) n
    rw [ih₀, ih₁, sub_self, C_0, add_zero] at hJ
    refine ((isUnit_iff_ne_zero.mpr ha).map ((C : R →+* R[X]).comp (algebraMap ℚ R))
      ).mul_left_cancel ?_
    simp only [RingHom.coe_comp, Function.comp_apply, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] at hJ ⊢
    rw [Chebyshev.T_add_two]
    simp only [map_mul, map_add, map_natCast, map_ofNat, map_one] at hJ k₁ k₂ ⊢
    linear_combination hJ + X * Chebyshev.T R (n + 1) * k₁ - Chebyshev.T R n * k₂

/-- **Chebyshev polynomials as Jacobi polynomials** (DLMF 18.7.3). The Jacobi polynomial
`Pₙ^{(-1/2,-1/2)}` is the Chebyshev polynomial `Tₙ` of the first kind times its value
`(1/2)ₙ / n!` at `1`. -/
theorem jacobi_neg_half_neg_half_eq_T (n : ℕ) :
    jacobi (algebraMap ℚ R (-1 / 2)) (algebraMap ℚ R (-1 / 2)) n =
      (((1 : ℚ) / n.factorial) • (ascPochhammer R n).smeval (algebraMap ℚ R (1 / 2))) •
        Chebyshev.T R n := by
  rw [jacobi_neg_half_neg_half_eq_C_mul_T, smul_eq_C_mul, ascPochhammer_smeval_cast,
    ascPochhammer_smeval_eq_eval, ← ascPochhammer_map (algebraMap ℚ R), eval_map, eval₂_hom,
    Algebra.smul_def, ← map_mul, one_div_mul_eq_div]

end Polynomial
