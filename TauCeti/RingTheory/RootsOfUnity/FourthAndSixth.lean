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

In a characteristic-zero integral domain the primitive fourth and sixth roots of unity are
the roots of the quadratic cyclotomic polynomials `Φ₄ = X² + 1` and `Φ₆ = X² - X + 1`.
A square root of `-1` is a primitive fourth root of unity. For a square root `θ` of `-3`,
`(1 + θ)/2` is a primitive sixth root of unity in a field of characteristic zero. These are the
exceptional roots of unity of the quadratic fields `ℚ(√-1)` and `ℚ(√-3)`.

## Main results

* `TauCeti.isPrimitiveRoot_four_of_sq_eq_neg_one`: a square root of `-1` is a primitive fourth
  root of unity when `2 ≠ 0`.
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

/-- If `2 ≠ 0`, a square root of `-1` is a primitive fourth root of unity. -/
theorem isPrimitiveRoot_four_of_sq_eq_neg_one {R : Type*} [CommRing R] [NeZero (2 : R)]
    {θ : R} (h : θ ^ 2 = -1) : IsPrimitiveRoot θ 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · rw [pow_one, h]
    exact fun he ↦ NeZero.ne (2 : R) (by
      rw [← one_add_one_eq_two, neg_eq_iff_add_eq_zero.mp he])
  · have hexp : (2 ^ (1 + 1) : ℕ) = 2 * 2 := rfl
    rw [hexp, pow_mul, h, neg_sq, one_pow]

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

/-- In a characteristic-zero integral domain, the primitive sixth roots of unity are the
roots of `Φ₆ = X² - X + 1`. -/
theorem isPrimitiveRoot_six_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {μ : R} : IsPrimitiveRoot μ 6 ↔ μ ^ 2 - μ + 1 = 0 := by
  refine ⟨?_, fun h ↦ isPrimitiveRoot_six_of_sq_eq_sub_one (by linear_combination h) ?_⟩
  · rw [← isRoot_cyclotomic_iff_charZero (by norm_num), cyclotomic_six]
    simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_one, imp_self]
  · intro hsq
    have hμ : μ = 2 := by linear_combination hsq - h
    norm_num [hμ] at hsq

variable {F : Type*} [Field F] [CharZero F]

/-- **The exceptional sixth root of unity.** In a field of characteristic zero, if `θ² = -3`, then
`(1 + θ)/2` is a primitive sixth root of unity: it is a root of `Φ₆ = X² - X + 1`. -/
theorem isPrimitiveRoot_one_add_div_two_of_sq_eq_neg_three {θ : F} (h : θ ^ 2 = -3) :
    IsPrimitiveRoot ((1 + θ) / 2) 6 :=
  isPrimitiveRoot_six_iff.2 (by linear_combination h / 4)

end TauCeti
