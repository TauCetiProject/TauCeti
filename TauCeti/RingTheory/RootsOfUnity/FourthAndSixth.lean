/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Primitive fourth and sixth roots of unity

A square root of `-1` in a field of characteristic zero is a primitive fourth root of unity.
In an integral domain where `6 ≠ 0`, the primitive sixth roots of unity are the roots of
`Φ₆ = X² - X + 1`. For a square root `θ` of `-3`,
`(1 + θ)/2` is a primitive sixth root of unity in a field of characteristic zero. These are the
exceptional roots of unity of the quadratic fields `ℚ(√-1)` and `ℚ(√-3)`.

## Main results

* `TauCeti.isPrimitiveRoot_four_of_sq_eq_neg_one`: a square root of `-1` is a primitive fourth
  root of unity in characteristic zero.
* `TauCeti.isPrimitiveRoot_six_of_sq_eq_sub_one`: the sixth-root criterion when `2 ≠ 0` and the
  candidate's square is not `1`.
* `TauCeti.isPrimitiveRoot_six_iff`: `μ` is a primitive sixth root of unity if and only if
  `μ² - μ + 1 = 0`.
* `TauCeti.isPrimitiveRoot_one_add_div_two_of_sq_eq_neg_three`: for `θ² = -3`, `(1 + θ)/2` is a
  primitive sixth root of unity.
-/

public section

open Polynomial

namespace TauCeti

/-- When `2 ≠ 0`, a root of `X² - X + 1` whose square is not `1` has order six. -/
theorem isPrimitiveRoot_six_of_sq_eq_sub_one {R : Type*} [CommRing R] [NeZero (2 : R)]
    {μ : R} (hsq : μ ^ 2 = μ - 1) (hne : μ ^ 2 ≠ 1) : IsPrimitiveRoot μ 6 := by
  have hcube : μ ^ 3 = -1 := by
    -- Substitute the quadratic relation into μ² * μ and cancel the linear terms.
    rw [pow_succ, hsq, sub_mul, ← pow_two, hsq, one_mul]
    abel
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_of_pow_and_pow_div_prime (n := 6)
  · have hexp : (6 : ℕ) = 3 * 2 := rfl
    rw [hexp, pow_mul, hcube, neg_sq, one_pow]
  · intro p hp hd
    have hdvd : p ∣ 2 * 3 := hd
    rcases hp.dvd_mul.mp hdvd with h | h
    · have hp₂ := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
      subst p
      have hdiv : (6 : ℕ) / 2 = 3 := rfl
      rw [hdiv, hcube]
      exact fun he ↦ NeZero.ne (2 : R) (by
        rw [← one_add_one_eq_two, neg_eq_iff_add_eq_zero.mp he])
    · have hp₃ := ((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one
      subst p
      exact hne

/-- In an integral domain where `6 ≠ 0`, the primitive sixth roots of unity are the roots of
`Φ₆ = X² - X + 1`. -/
theorem isPrimitiveRoot_six_iff {R : Type*} [CommRing R] [IsDomain R] [NeZero ((6 : ℕ) : R)]
    {μ : R} : IsPrimitiveRoot μ 6 ↔ μ ^ 2 - μ + 1 = 0 := by
  rw [← isRoot_cyclotomic_iff, cyclotomic_six]
  simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_one]

variable {F : Type*} [Field F] [CharZero F]

/-- **The exceptional fourth root of unity.** In a field of characteristic zero, a square root of
`-1` is a primitive fourth root of unity: it is a root of `Φ₄ = X² + 1`. -/
theorem isPrimitiveRoot_four_of_sq_eq_neg_one {θ : F} (h : θ ^ 2 = -1) : IsPrimitiveRoot θ 4 := by
  -- Mathlib evaluates `Φ_{p^(k+1)}` as a geometric sum; `Φ₄` is the case `p = 2`, `k = 1`, where
  -- the sum is `1 + X²`.
  have hfour : (4 : ℕ) = 2 ^ (1 + 1) := by norm_num
  rw [← isRoot_cyclotomic_iff_charZero (by norm_num), hfour,
    cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [Finset.sum_range_succ, h]

/-- **The exceptional sixth root of unity.** In a field of characteristic zero, if `θ² = -3`, then
`(1 + θ)/2` is a primitive sixth root of unity: it is a root of `Φ₆ = X² - X + 1`. -/
theorem isPrimitiveRoot_one_add_div_two_of_sq_eq_neg_three {θ : F} (h : θ ^ 2 = -3) :
    IsPrimitiveRoot ((1 + θ) / 2) 6 :=
  isPrimitiveRoot_six_iff.2 (by linear_combination h / 4)

end TauCeti
