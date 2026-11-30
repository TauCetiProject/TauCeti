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

The primitive fourth and sixth roots of unity are governed by the quadratic cyclotomic
polynomials `Φ₄ = X² + 1` and `Φ₆ = X² - X + 1`. In a commutative ring where `2 ≠ 0`, a square
root of `-1` is a primitive fourth root of unity; where moreover `3 ≠ 0`, a root of `Φ₆` is a
primitive sixth root of unity, and in an integral domain the converse holds as well. So in a field
where `2 ≠ 0` and `3 ≠ 0`, for a square root `θ` of `-3` the element `(1 + θ)/2` is a primitive
sixth root of unity. These are the exceptional roots of unity of the quadratic fields `ℚ(√-1)`
and `ℚ(√-3)`.

## Main results

* `TauCeti.isPrimitiveRoot_four_of_sq_eq_neg_one`: a square root of `-1` is a primitive fourth
  root of unity.
* `TauCeti.isPrimitiveRoot_six_of_sq_sub_add_one_eq_zero`: a root of `Φ₆` is a primitive sixth
  root of unity.
* `TauCeti.isPrimitiveRoot_six_iff`: in an integral domain, `μ` is a primitive sixth root of unity
  if and only if `μ² - μ + 1 = 0`.
* `TauCeti.isPrimitiveRoot_one_add_div_two_of_sq_eq_neg_three`: for `θ² = -3`, `(1 + θ)/2` is a
  primitive sixth root of unity.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **The exceptional fourth root of unity.** In a commutative ring where `2 ≠ 0`, a square root
of `-1` is a primitive fourth root of unity: its square `-1` is not `1`, and its fourth power
is `1`. -/
theorem isPrimitiveRoot_four_of_sq_eq_neg_one [NeZero (2 : R)] {θ : R} (h : θ ^ 2 = -1) :
    IsPrimitiveRoot θ 4 := by
  -- `4 = 2 ^ (1 + 1)`, so the order of `θ` is `4` as soon as `θ ^ 2 ≠ 1` and `θ ^ 4 = 1`.
  refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_)
  · exact fun he ↦ NeZero.ne (2 : R) (by linear_combination h - he)
  · linear_combination (θ ^ 2 - 1) * h

/-- In a commutative ring where `2 ≠ 0` and `3 ≠ 0`, a root of `Φ₆ = X² - X + 1` is a primitive
sixth root of unity: its cube is `-1 ≠ 1`, and its square is not `1`. -/
theorem isPrimitiveRoot_six_of_sq_sub_add_one_eq_zero [NeZero (2 : R)] [NeZero (3 : R)] {μ : R}
    (h : μ ^ 2 - μ + 1 = 0) : IsPrimitiveRoot μ 6 := by
  have hcube : μ ^ 3 = -1 := by linear_combination (μ + 1) * h
  refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_of_pow_and_pow_div_prime
    (by linear_combination (μ ^ 3 - 1) * hcube) fun p hp hp6 ↦ ?_)
  -- The prime divisors of `6` are `2` and `3`.
  rcases hp.dvd_mul.1 (show p ∣ 2 * 3 from hp6) with hp2 | hp3
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hp2
    exact fun he ↦ NeZero.ne (2 : R) (by linear_combination hcube - he)
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hp3
    exact fun he ↦ NeZero.ne (3 : R) (by linear_combination (μ + 2) * h - (μ + 1) * he)

/-- In an integral domain where `2 ≠ 0` and `3 ≠ 0`, the primitive sixth roots of unity are the
roots of `Φ₆ = X² - X + 1`. -/
theorem isPrimitiveRoot_six_iff [IsDomain R] [NeZero (2 : R)] [NeZero (3 : R)] {μ : R} :
    IsPrimitiveRoot μ 6 ↔ μ ^ 2 - μ + 1 = 0 := by
  refine ⟨fun hμ ↦ ?_, isPrimitiveRoot_six_of_sq_sub_add_one_eq_zero⟩
  simpa [Polynomial.cyclotomic_six] using hμ.isRoot_cyclotomic (by norm_num)

/-- **The exceptional sixth root of unity.** In a field where `2 ≠ 0` and `3 ≠ 0`, if `θ² = -3`,
then `(1 + θ)/2` is a primitive sixth root of unity: it is a root of `Φ₆ = X² - X + 1`. -/
theorem isPrimitiveRoot_one_add_div_two_of_sq_eq_neg_three {F : Type*} [Field F]
    [NeZero (2 : F)] [NeZero (3 : F)] {θ : F} (h : θ ^ 2 = -3) :
    IsPrimitiveRoot ((1 + θ) / 2) 6 :=
  isPrimitiveRoot_six_of_sq_sub_add_one_eq_zero (by field_simp; linear_combination h)

end TauCeti
