/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination

/-!
# A primitive eighth root of unity from square roots of `-1` and `-2`

In a field where `2 ≠ 0`, square roots `x` of `-1` and `s` of `-2` give the primitive eighth root
of unity `(1 + x)/s`. So a field of characteristic different from `2` that contains square roots
of `-1` and of `-2` contains the eighth roots of unity.

## Main results

* `TauCeti.isPrimitiveRoot_one_add_div_of_sq_eq_neg_one_of_sq_eq_neg_two`: for `x² = -1` and
  `s² = -2`, `(1 + x)/s` is a primitive eighth root of unity.
-/

public section

namespace TauCeti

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

end TauCeti
