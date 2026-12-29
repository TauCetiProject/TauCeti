/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LSPath.StringLength

import TauCeti.RepresentationTheory.LSPath.CappedReflection

/-!
# The lowering string of a straight path

Let `f` be a linear functional and `x` a vector with `f x = 2`, for example a simple coroot and its
root. Littelmann's lowering operator `lower f x` can be applied to the straight path along `v`
exactly `n` times for the natural numbers `n ≤ f v`, or not at all if `f v < 0`. The result
reflects the initial part of relative length `n / f v` and keeps the rest.

For one simple root and a dominant weight `v` with `f v = n` these are the paths of the path crystal
of `v`: there are `n + 1` of them, with a break at `j / n`.

## Main results

* `TauCeti.PLPath.lowerIter_straight`: the lowering string of a straight path.
* `TauCeti.PLPath.lowerIter_straight_of_eq_natCast`,
  `TauCeti.PLPath.raiseIter_straight_of_eq_neg_natCast`: the ends of the strings through a straight
  path of integral height are straight.
* `TauCeti.PLPath.ncard_setOf_lowerIter_straight`: if `f v = n`, it has `n + 1` elements.

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995),
  §§1--2.
-/

public section

namespace TauCeti.PLPath

open Module

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] {f : Dual 𝕜 V} {x v : V}

/-! ### The lowering string of a straight path -/

/-- **The lowering string of a straight path.** If `f x = 2` and `n ≤ f v`, then lowering the
straight path along `v` exactly `n` times reflects its initial part of relative length `n / f v`. -/
theorem lowerIter_straight (hx : f x = 2) {n : ℕ} (hn : (n : 𝕜) ≤ f v) :
    lowerIter f x n (straight 𝕜 v) =
      some (straight 𝕜 ((n / f v) • preReflection x f v) * straight 𝕜 ((1 - n / f v) • v)) := by
  have hv : 0 ≤ f v := n.cast_nonneg.trans hn
  rw [lowerIter_eq_some_cappedReflection hx _ (by simpa [min_eq_left hv] using hn),
    minHeight_straight, min_eq_left hv, zero_add]
  rcases n.eq_zero_or_pos with rfl | h0
  · simp [min_eq_left hv]
  · have hmin : min (f v + listMinHeight f []) (n : 𝕜) = n := by
      rw [listMinHeight_nil, add_zero, min_eq_right hn]
    rw [straight_def, cappedReflection_ofSegments,
      reflectRecords_cons_of_pos (by rw [hmin]; exact_mod_cast h0), hmin, reflectRecords_nil,
      ofSegments_cons, map_smul, straight_def, straight_def]

/-- **The end of the lowering string of a straight path.** If `f x = 2` and `f v = n`, then
lowering the straight path along `v` exactly `n` times gives the straight path along the reflection
`v - n x` of `v`. -/
theorem lowerIter_straight_of_eq_natCast (hx : f x = 2) {n : ℕ} (hv : f v = n) :
    lowerIter f x n (straight 𝕜 v) = some (straight 𝕜 (v - (n : 𝕜) • x)) := by
  rcases eq_or_ne (n : 𝕜) 0 with h0 | h0
  · obtain rfl : n = 0 := Nat.cast_eq_zero.1 h0
    simp
  · rw [lowerIter_straight hx hv.ge, hv, div_self h0, one_smul, sub_self, zero_smul, straight_zero,
      mul_one, preReflection_apply, hv]

/-- **The end of the raising string of a straight path.** If `f x = 2` and `f v = -n`, then raising
the straight path along `v` exactly `n` times gives the straight path along the reflection `v + n x`
of `v`. -/
theorem raiseIter_straight_of_eq_neg_natCast (hx : f x = 2) {n : ℕ} (hv : f v = -(n : 𝕜)) :
    raiseIter f x n (straight 𝕜 v) = some (straight 𝕜 (v + (n : 𝕜) • x)) := by
  rw [raiseIter_eq_map_lowerIter_reverse, reverse_straight,
    lowerIter_straight_of_eq_natCast hx (by rw [map_neg, hv, neg_neg]), Option.map_some,
    reverse_straight, neg_sub, sub_neg_eq_add, add_comm]

/-- Lowering the straight path along `v` with `f v = 1` gives the straight path along `v - x`. -/
theorem lower_straight_of_eq_one (hv : f v = 1) :
    lower f x (straight 𝕜 v) = some (straight 𝕜 (v - x)) := by
  rw [lower_straight hv.ge, hv]
  simp [preReflection_apply, hv]

/-- Lowering the straight path along `v` with `f v = 2` bends it in the middle. -/
theorem lower_straight_of_eq_two (hv : f v = 2) :
    lower f x (straight 𝕜 v) =
      some (straight 𝕜 ((2 : 𝕜)⁻¹ • (v - (2 : 𝕜) • x)) * straight 𝕜 ((2 : 𝕜)⁻¹ • v)) := by
  rw [lower_straight (by rw [hv]; norm_num), hv, map_smul, preReflection_apply, hv]
  norm_num

/-- If `f x = 2` and `f v = 2`, then lowering the bent path of `lower_straight_of_eq_two` gives the
straight path along `v - 2x`. -/
theorem lower_bent_of_eq_two (hx : f x = 2) (hv : f v = 2) :
    lower f x (straight 𝕜 ((2 : 𝕜)⁻¹ • (v - (2 : 𝕜) • x)) * straight 𝕜 ((2 : 𝕜)⁻¹ • v)) =
      some (straight 𝕜 (v - (2 : 𝕜) • x)) := by
  have h := lowerIter_straight hx (n := 2) (v := v) (by rw [hv]; norm_num)
  rw [lowerIter_succ, lower_straight_of_eq_two hv, Option.bind_some, lowerIter_one, hv] at h
  rw [h]
  simp [preReflection_apply, hv]

/-- If `f x = 2` and `f v` is the natural number `n`, then the lowering string of the straight path
along `v` has `n + 1` elements. -/
theorem ncard_setOf_lowerIter_straight (hx : f x = 2) {n : ℕ} (hv : f v = n) :
    {p | ∃ m, lowerIter f x m (straight 𝕜 v) = some p}.ncard = n + 1 :=
  ncard_setOf_lowerIter hx (by
    rw [endpoint_straight, minHeight_straight, hv, min_eq_left n.cast_nonneg, sub_zero])

end TauCeti.PLPath
