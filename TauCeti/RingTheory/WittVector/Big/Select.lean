/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Basic

/-!
# Selecting coordinates of big Witt vectors

For a predicate `P` on the natural numbers, `select P x` keeps the coordinates `x_n` with `P n` and
replaces the others by zero. Although addition of big Witt vectors is not coordinatewise, a big Witt
vector is the sum `select P x + select (¬ P ·) x`, and more generally two big Witt vectors with
disjoint supports are added coordinate by coordinate. The truncation set may be infinite. These
facts split a big Witt vector according to divisibility properties of its indices.

## Main definitions

* `TauCeti.BigWittVector.select P x`: the coordinates of `x` at the indices satisfying `P`.

## Main results

* `TauCeti.BigWittVector.select_add_select_not`: `x` is the sum of its two complementary selections.
* `TauCeti.BigWittVector.coeff_add_of_disjoint`: big Witt vectors with disjoint supports add
  coordinatewise.

## References

The definition and the two results are the analogues for big Witt vectors of
`WittVector.select`, `WittVector.select_add_select_not` and `WittVector.coeff_add_of_disjoint` in
Mathlib's `Mathlib/RingTheory/WittVector/InitTail.lean`, by J. Commelin and R. Y. Lewis.
-/

public section

noncomputable section

namespace TauCeti.BigWittVector

open BigWitt _root_.MvPolynomial

variable {S T : TruncationSet} {R R' : Type*} [CommRing R] [CommRing R']

open scoped Classical in
/-- The big Witt vector with the coordinates `x_n` for the indices `n` satisfying `P`, and zero at
all other indices. -/
def select (P : ℕ → Prop) (x : BigWittVector S R) : BigWittVector S R :=
  mk' fun n ↦ if P n then x.coeff n else 0

@[simp]
theorem coeff_select (P : ℕ → Prop) [DecidablePred P] (x : BigWittVector S R) (n : ℕ) :
    (select P x).coeff n = if P n then x.coeff n else 0 := by
  by_cases hn : n ∈ S
  · simp [select, hn]
  · simp [coeff_eq_zero_of_notMem _ n hn]

/-- Selecting coordinates commutes with coefficient homomorphisms. -/
theorem map_select (P : ℕ → Prop) (f : R →+* R') (x : BigWittVector S R) :
    map f (select P x) = select P (map f x) := by
  classical
  ext n
  simp [apply_ite f]

/-- Selecting coordinates commutes with restriction to smaller truncation sets. -/
theorem restrict_select (P : ℕ → Prop) (h : T ≤ S) (x : BigWittVector S R) :
    restrict h (select P x) = select P (restrict h x) := by
  classical
  ext n
  by_cases hn : n ∈ T
  · simp [hn]
  · simp [coeff_eq_zero_of_notMem _ n hn]

private theorem ghostMap_select_add_select_not (P : ℕ → Prop) (x : BigWittVector S R) :
    ghostMap (select P x + select (¬ P ·) x) = ghostMap x := by
  classical
  funext n
  rw [map_add, Pi.add_apply]
  simp only [ghostMap_apply, ghostPolynomial_eq_sum, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd₀ : (n : ℕ) / d ≠ 0 :=
    (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
  by_cases hP : P d <;> simp [hP, hd₀]

/-- A big Witt vector is the sum of its coordinates satisfying `P` and of the remaining ones. -/
@[simp]
theorem select_add_select_not (P : ℕ → Prop) (x : BigWittVector S R) :
    select P x + select (¬ P ·) x = x := by
  obtain ⟨x, rfl⟩ := map_surjective (counit R) (counit_surjective R) x
  simpa only [map_add, map_select] using
    map_counit_eq_of_ghostMap_eq (ghostMap_select_add_select_not P x)

/-- Big Witt vectors with disjoint supports are added coordinate by coordinate. -/
theorem coeff_add_of_disjoint (x y : BigWittVector S R)
    (h : ∀ n, x.coeff n = 0 ∨ y.coeff n = 0) (n : ℕ) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  classical
  let z : BigWittVector S R := mk' (x.coeff + y.coeff)
  have hz (m : ℕ) : z.coeff m = x.coeff m + y.coeff m := by
    by_cases hm : m ∈ S
    · simp [z, hm]
    · simp [coeff_eq_zero_of_notMem _ m hm]
  have hx : select (y.coeff · = 0) z = x := by
    ext m
    by_cases hm : y.coeff m = 0
    · simp [hz, hm]
    · simp [hm, (h m).resolve_right hm]
  have hy : select (¬ y.coeff · = 0) z = y := by
    ext m
    by_cases hm : y.coeff m = 0
    · simp [hm]
    · simp [hz, hm, (h m).resolve_right hm]
  rw [← hz, ← select_add_select_not (y.coeff · = 0) z, hx, hy]

end TauCeti.BigWittVector
