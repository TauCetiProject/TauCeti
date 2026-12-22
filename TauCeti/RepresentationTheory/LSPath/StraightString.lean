/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.RepresentationTheory.LSPath.Word

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import TauCeti.RepresentationTheory.LSPath.Concatenation
import TauCeti.RepresentationTheory.LSPath.PartialInverse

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
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn
    have hn0 : (0 : 𝕜) ≤ n := n.cast_nonneg
    have hc : 0 < f v := by linarith
    have hs : f (preReflection x f v) = -f v := by
      rw [preReflection_apply, map_sub, map_smul, hx, smul_eq_mul]
      ring
    have hp : f ((n / f v) • preReflection x f v) = -n := by
      rw [map_smul, hs, smul_eq_mul]
      field_simp
    have hq : f ((1 - n / f v) • v) = f v - n := by
      rw [map_smul, smul_eq_mul]
      field_simp
    have hq1 : 1 ≤ f ((1 - n / f v) • v) := by rw [hq]; linarith
    have hd : f v - n ≠ 0 := by linarith
    rw [lowerIter_succ', ih (by linarith), Option.bind_some, lower_mul_of_le, lower_straight hq1,
      Option.map_some, ← mul_assoc, hq, map_smul, map_smul, smul_smul,
      straight_smul_mul_straight_smul (div_nonneg hn0 hc.le), smul_smul]
    · congr 4 <;> push_cast <;> field_simp
      ring
    · refine mul_nonneg (inv_nonneg.2 (by linarith)) (sub_nonneg.2 ?_)
      rw [div_le_one hc]
      linarith
    · simp only [endpoint_straight, minHeight_straight, hp, hq]
      rw [min_eq_right (by linarith), min_eq_left (by linarith)]
      simp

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
    {p | ∃ m, lowerIter f x m (straight 𝕜 v) = some p}.ncard = n + 1 := by
  have key (m : ℕ) (hm : m ≤ n) := lowerIter_straight hx (v := v) (n := m)
    (by rw [hv]; exact_mod_cast hm)
  let g (m : ℕ) : PLPath 𝕜 V :=
    straight 𝕜 ((m / f v) • preReflection x f v) * straight 𝕜 ((1 - m / f v) • v)
  have hS : {p | ∃ m, lowerIter f x m (straight 𝕜 v) = some p} =
      g '' (Finset.range (n + 1) : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨m, h⟩
      have hm : m ≤ n := by
        have := (isSome_lowerIter_iff hx).1 (h ▸ rfl : (lowerIter f x m (straight 𝕜 v)).isSome)
        rw [endpoint_straight, minHeight_straight, hv, min_eq_left n.cast_nonneg, sub_zero] at this
        exact_mod_cast this
      exact ⟨m, by omega, Option.some_injective _ ((key m hm).symm.trans h)⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m, key m (by omega)⟩
  rw [hS, (Set.ncard_image_iff (Finset.finite_toSet _)).2, Set.ncard_coe_finset, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have h (m : ℕ) (hm : m < n + 1) : f (g m).endpoint = n - m * 2 := by
    rw [endpoint_of_lowerIter_eq_some (key m (by omega)), endpoint_straight, map_sub, map_nsmul,
      hx, hv, nsmul_eq_mul]
  have := (h a ha).symm.trans ((congrArg (fun p => f (endpoint p)) hab).trans (h b hb))
  have : (a : 𝕜) = b := by linarith
  exact_mod_cast this

end TauCeti.PLPath
