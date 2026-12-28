/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Primitive fourth, sixth and eighth roots of unity

The primitive fourth and sixth roots of unity are governed by the quadratic cyclotomic
polynomials `Φ₄ = X² + 1` and `Φ₆ = X² - X + 1`. In a commutative ring where `2 ≠ 0`, a square
root of `-1` is a primitive fourth root of unity; where moreover `3 ≠ 0`, a root of `Φ₆` is a
primitive sixth root of unity. So if `2` is invertible and `3 ≠ 0`, for a square root `θ` of `-3`
the element `(1 + θ) * ⅟2` is a primitive sixth root of unity. These are the exceptional roots of
unity of the quadratic fields `ℚ(√-1)` and `ℚ(√-3)`. In a field where `2 ≠ 0`, square roots `x` of
`-1` and `s` of `-2` give the primitive eighth root of unity `(1 + x)/s`.

Conversely, in an integral domain, for `0 < n` every primitive `n`-th root of unity is a root
of `Φₙ` (Mathlib's `IsPrimitiveRoot.isRoot_cyclotomic`, with `Polynomial.cyclotomic_six` for
`n = 6`). So the inverse of a primitive fourth root of unity `ζ` is `-ζ`, and that of a primitive
sixth root of unity is `1 - ζ`.

## Main results

* `TauCeti.ne_zero_of_sq_eq_neg_one`, `TauCeti.sub_one_ne_zero_of_sq_eq_neg_one`,
  `TauCeti.add_one_ne_zero_of_sq_eq_neg_one`: a square root of `-1` lies outside `{0, 1, -1}`
  (the last two when `2 ≠ 0`).
* `TauCeti.isPrimitiveRoot_four_of_sq_eq_neg_one`: a square root of `-1` is a primitive fourth
  root of unity.
* `TauCeti.pow_eq_self_iff_of_sq_eq_neg_one`: for a square root `θ` of `-1`, `θ ^ p = θ` exactly
  when `p ≡ 1 mod 4`.
* `TauCeti.isIntegral_of_sq_eq_neg_one`: a square root of `-1` is integral over any base ring.
* `TauCeti.isPrimitiveRoot_six_of_sq_sub_add_one_eq_zero`: a root of `Φ₆` is a primitive sixth
  root of unity.
* `TauCeti.isPrimitiveRoot_one_add_mul_invOf_two_of_sq_eq_neg_three`: for `θ² = -3`,
  `(1 + θ) * ⅟2` is a primitive sixth root of unity.
* `TauCeti.isPrimitiveRoot_one_add_div_two_of_sq_eq_neg_three`: its field form `(1 + θ)/2`.
* `TauCeti.isPrimitiveRoot_one_add_div_of_sq_eq_neg_one_of_sq_eq_neg_two`: for `x² = -1` and
  `s² = -2`, `(1 + x)/s` is a primitive eighth root of unity.
* `IsPrimitiveRoot.inv_eq_neg`: a primitive fourth root of unity `ζ` in a field has inverse `-ζ`.
* `IsPrimitiveRoot.sq_eq_sub_one`: a primitive sixth root of unity `ζ` satisfies `ζ² = ζ - 1`.
* `IsPrimitiveRoot.inv_eq_one_sub`: a primitive sixth root of unity `ζ` in a field has inverse
  `1 - ζ`.
-/

public section

namespace TauCeti

section Ring

variable {R : Type*} [Ring R] {θ : R}

/-- In a nontrivial ring, a square root of `-1` is nonzero. -/
theorem ne_zero_of_sq_eq_neg_one [Nontrivial R] (h : θ ^ 2 = -1) : θ ≠ 0 := by
  rintro rfl
  simp at h

/-- In a ring where `2 ≠ 0`, a square root of `-1` is not `1`: otherwise `1 = -1`. -/
theorem sub_one_ne_zero_of_sq_eq_neg_one [NeZero (2 : R)] (h : θ ^ 2 = -1) : θ - 1 ≠ 0 := by
  intro h1
  rw [sub_eq_zero.mp h1, one_pow] at h
  exact NeZero.ne (2 : R) (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp h)

/-- In a ring where `2 ≠ 0`, a square root of `-1` is not `-1`: otherwise `1 = -1`. -/
theorem add_one_ne_zero_of_sq_eq_neg_one [NeZero (2 : R)] (h : θ ^ 2 = -1) : θ + 1 ≠ 0 := by
  intro h1
  rw [eq_neg_of_add_eq_zero_left h1, neg_one_sq] at h
  exact NeZero.ne (2 : R) (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp h)

end Ring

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

/-- In a commutative ring where `2 ≠ 0`, a square root `θ` of `-1` satisfies `θ ^ p = θ` exactly
when `p ≡ 1 mod 4`, as `θ` has order `4`. -/
theorem pow_eq_self_iff_of_sq_eq_neg_one [NeZero (2 : R)] {θ : R} (h : θ ^ 2 = -1) (p : ℕ) :
    θ ^ p = θ ↔ p % 4 = 1 := by
  have h4 := isPrimitiveRoot_four_of_sq_eq_neg_one h
  simpa [← h4.eq_orderOf] using (h4.isOfFinOrder four_ne_zero).pow_inj_mod (n := p) (m := 1)

/-- A square root of `-1` in an `S`-algebra is integral over `S`: its square `-1` lies in the
image of `S`. -/
theorem isIntegral_of_sq_eq_neg_one {S A : Type*} [CommRing S] [Ring A] [Algebra S A] {θ : A}
    (h : θ ^ 2 = -1) : IsIntegral S θ :=
  IsIntegral.of_pow two_pos (by simpa [h] using isIntegral_algebraMap (R := S) (A := A) (x := -1))

/-- In a commutative ring where `2 ≠ 0` and `3 ≠ 0`, a root of `Φ₆ = X² - X + 1` is a primitive
sixth root of unity: its cube is `-1 ≠ 1`, and its square is not `1`. -/
theorem isPrimitiveRoot_six_of_sq_sub_add_one_eq_zero [NeZero (2 : R)] [NeZero (3 : R)] {μ : R}
    (h : μ ^ 2 - μ + 1 = 0) : IsPrimitiveRoot μ 6 := by
  have hcube : μ ^ 3 = -1 := by linear_combination (μ + 1) * h
  refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_of_pow_and_pow_div_prime
    (by linear_combination (μ ^ 3 - 1) * hcube) fun p hp hp6 ↦ ?_)
  -- The prime divisors of `6 = 2 * 3` are `2` and `3`.
  rcases hp.dvd_mul.1 (by simpa using hp6 : p ∣ 2 * 3) with hp2 | hp3
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hp2
    exact fun he ↦ NeZero.ne (2 : R) (by linear_combination hcube - he)
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hp3
    exact fun he ↦ NeZero.ne (3 : R) (by linear_combination (μ + 2) * h - (μ + 1) * he)

-- The ring-level form `(1 + θ) * ⅟2` follows the formulation in Tau Ceti PR #45809.
/-- **The exceptional sixth root of unity.** In a commutative ring where `2` is invertible and
`3 ≠ 0`, if `θ² = -3`, then `(1 + θ) * ⅟2` is a primitive sixth root of unity: it is a root of
`Φ₆ = X² - X + 1`. -/
theorem isPrimitiveRoot_one_add_mul_invOf_two_of_sq_eq_neg_three [Invertible (2 : R)]
    [NeZero (3 : R)] {θ : R} (h : θ ^ 2 = -3) : IsPrimitiveRoot ((1 + θ) * ⅟(2 : R)) 6 := by
  -- `2 ≠ 0`, since otherwise `3 = 3 * (2 * ⅟2) = 0`.
  have : NeZero (2 : R) := ⟨fun h2 ↦ NeZero.ne (3 : R) <| by
    linear_combination (3 * ⅟(2 : R)) * h2 - 3 * mul_invOf_self (2 : R)⟩
  refine isPrimitiveRoot_six_of_sq_sub_add_one_eq_zero ?_
  linear_combination ⅟(2 : R) ^ 2 * h + (θ * ⅟(2 : R) - ⅟(2 : R) - 1) * mul_invOf_self (2 : R)

/-- **The exceptional sixth root of unity**, field form. In a field where `2 ≠ 0` and `3 ≠ 0`, if
`θ² = -3`, then `(1 + θ)/2` is a primitive sixth root of unity. -/
theorem isPrimitiveRoot_one_add_div_two_of_sq_eq_neg_three {F : Type*} [Field F]
    [NeZero (2 : F)] [NeZero (3 : F)] {θ : F} (h : θ ^ 2 = -3) :
    IsPrimitiveRoot ((1 + θ) / 2) 6 := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  simpa only [invOf_eq_inv, div_eq_mul_inv] using
    isPrimitiveRoot_one_add_mul_invOf_two_of_sq_eq_neg_three h

/-- In a field where `2 ≠ 0`, if `x² = -1` and `s² = -2`, then `(1 + x)/s` is a primitive eighth
root of unity: its square is `-x`, so its fourth power is `-1 ≠ 1`. -/
theorem isPrimitiveRoot_one_add_div_of_sq_eq_neg_one_of_sq_eq_neg_two {F : Type*} [Field F]
    [NeZero (2 : F)] {x s : F} (hx : x ^ 2 = -1) (hs : s ^ 2 = -2) :
    IsPrimitiveRoot ((1 + x) / s) 8 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact NeZero.ne (2 : F) (by linear_combination hs)
  have h2 : ((1 + x) / s) ^ 2 = -x := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hs0)]
    linear_combination hx + x * hs
  have h4 : ((1 + x) / s) ^ 2 ^ 2 = -1 := by
    linear_combination (((1 + x) / s) ^ 2 - x) * h2 + hx
  refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow (p := 2) (n := 2) ?_ ?_)
  · exact fun he ↦ NeZero.ne (2 : F) (by linear_combination h4 - he)
  · linear_combination (((1 + x) / s) ^ 2 ^ 2 - 1) * h4

/-- In a field, the inverse of a primitive fourth root of unity `ζ` is `-ζ`. -/
theorem _root_.IsPrimitiveRoot.inv_eq_neg {F : Type*} [Field F] {ζ : F}
    (hζ : IsPrimitiveRoot ζ 4) : ζ⁻¹ = -ζ :=
  inv_eq_of_mul_eq_one_right (by linear_combination -hζ.sq_eq_neg_one)

/-- In a commutative ring without zero divisors, a primitive sixth root of unity `ζ` satisfies
`ζ² = ζ - 1`: it is a root of `Φ₆ = X² - X + 1`. -/
theorem _root_.IsPrimitiveRoot.sq_eq_sub_one [NoZeroDivisors R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 6) : ζ ^ 2 = ζ - 1 := by
  have : Nontrivial R := nontrivial_of_ne ζ 1 (hζ.ne_one (by norm_num))
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have h : ζ ^ 2 - ζ + 1 = 0 := by
    simpa [Polynomial.cyclotomic_six] using hζ.isRoot_cyclotomic (by norm_num)
  linear_combination h

/-- In a field, the inverse of a primitive sixth root of unity `ζ` is `1 - ζ`. -/
theorem _root_.IsPrimitiveRoot.inv_eq_one_sub {F : Type*} [Field F] {ζ : F}
    (hζ : IsPrimitiveRoot ζ 6) : ζ⁻¹ = 1 - ζ :=
  inv_eq_of_mul_eq_one_right (by linear_combination -hζ.sq_eq_sub_one)

end TauCeti
