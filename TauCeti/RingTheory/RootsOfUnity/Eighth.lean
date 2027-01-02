/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.RootsOfUnity.CompatibleRoots
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# A primitive eighth root of unity from square roots of `-1` and `±2`

In a field where `2 ≠ 0`, square roots `x` of `-1` and `s` of `-2` give the primitive eighth root
of unity `(1 + x)/s`. If `-1` is a square, then `2` is a square exactly when `-2` is. So a field of
characteristic different from `2` that contains square roots of `-1` and of `2` contains the eighth
roots of unity.

## Main results

* `TauCeti.isPrimitiveRoot_one_add_div_of_sq_eq_neg_one_of_sq_eq_neg_two`: for `x² = -1` and
  `s² = -2`, `(1 + x)/s` is a primitive eighth root of unity.
* `TauCeti.exists_isPrimitiveRoot_eight`: a field where `2 ≠ 0` and `-1` and one of `2`, `-2` are
  squares contains a primitive eighth root of unity.
-/

public section

namespace TauCeti

/-- In a field where `2 ≠ 0`, if `x² = -1` and `s² = -2`, then `(1 + x)/s` is a primitive eighth
root of unity: its square `-x` is a primitive fourth root of unity. -/
theorem isPrimitiveRoot_one_add_div_of_sq_eq_neg_one_of_sq_eq_neg_two {F : Type*} [Field F]
    [NeZero (2 : F)] {x s : F} (hx : x ^ 2 = -1) (hs : s ^ 2 = -2) :
    IsPrimitiveRoot ((1 + x) / s) 8 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact NeZero.ne (2 : F) (by linear_combination hs)
  have h2 : ((1 + x) / s) ^ 2 = -x := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hs0)]
    linear_combination hx + x * hs
  have h4 : IsPrimitiveRoot (((1 + x) / s) ^ 2) (2 ^ 2) := by
    rw [h2]
    exact isPrimitiveRoot_four_of_sq_eq_neg_one (by rw [neg_sq, hx])
  exact .of_pow two_ne_zero h4

/-- A field where `2 ≠ 0`, `-1` is a square, and `2` or `-2` is a square, contains a primitive
eighth root of unity. -/
theorem exists_isPrimitiveRoot_eight {F : Type*} [Field F] [NeZero (2 : F)]
    (h1 : IsSquare (-1 : F)) (h2 : IsSquare (2 : F) ∨ IsSquare (-2 : F)) :
    ∃ ζ : F, IsPrimitiveRoot ζ 8 := by
  obtain ⟨x, hx⟩ := h1.exists_sq
  obtain ⟨s, hs⟩ := (h2.elim (fun h ↦ neg_one_mul (2 : F) ▸ h1.mul h) id).exists_sq
  exact ⟨_, isPrimitiveRoot_one_add_div_of_sq_eq_neg_one_of_sq_eq_neg_two hx.symm hs.symm⟩

end TauCeti
