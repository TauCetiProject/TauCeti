/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.SetTheory.ZFC.Rank

/-!
# Ranks of ordered pairs, and the rank as a von Neumann ordinal

The Kuratowski ordered pair `ZFSet.pair x y = {{x}, {x, y}}` has rank two more than the larger
rank of its entries, so both entries have rank smaller than the pair. These complement Mathlib's
`ZFSet.rank_pair`, which computes the rank of the unordered pair `{x, y}`. They bound the ranks of
sets coded by recursion through ordered pairs, such as the names of set forcing written as sets of
pairs of a name and a condition.

The rank of a set `y`, written as the von Neumann ordinal `(rank y).toZFSet`, satisfies the
`∈`-recursion `(rank y).toZFSet = C ∪ ⋃₀ C`, where `C` is the set of the ranks of the elements of
`y`, as von Neumann ordinals: the rank of `y` is the supremum of the successors of the ranks of its
elements. This is the form in which the rank is computed inside a transitive model of set theory.

## Main declarations

* `ZFSet.rank_pair_eq_succ_succ_max`: the rank of an ordered pair.
* `ZFSet.rank_lt_rank_pair_left`, `ZFSet.rank_lt_rank_pair_right`: each entry of an ordered pair
  has rank smaller than the pair.
* `ZFSet.toZFSet_rank_eq_union_sUnion`: the `∈`-recursion computing the rank of a set as a von
  Neumann ordinal.
-/

public section

universe u

namespace ZFSet

/-- The rank of the ordered pair `ZFSet.pair x y = {{x}, {x, y}}` is the second successor of the
larger rank of its entries. Mathlib's `ZFSet.rank_pair` is instead the rank of the unordered pair
`{x, y}`. -/
@[simp]
theorem rank_pair_eq_succ_succ_max (x y : ZFSet.{u}) :
    rank (pair x y) = Order.succ (Order.succ (max (rank x) (rank y))) := by
  rw [pair, rank_pair, rank_singleton, rank_pair, ← Order.succ_max, ← Order.succ_max,
    ← Order.succ_max, max_eq_right (le_max_left _ _)]

/-- The first entry of an ordered pair has rank smaller than the pair. -/
theorem rank_lt_rank_pair_left (x y : ZFSet.{u}) : rank x < rank (pair x y) := by
  rw [rank_pair_eq_succ_succ_max]
  exact (Order.lt_succ_of_le (le_max_left _ _)).trans (Order.lt_succ _)

/-- The second entry of an ordered pair has rank smaller than the pair. -/
theorem rank_lt_rank_pair_right (x y : ZFSet.{u}) : rank y < rank (pair x y) := by
  rw [rank_pair_eq_succ_succ_max]
  exact (Order.lt_succ_of_le (le_max_right _ _)).trans (Order.lt_succ _)

/-- **The rank as a von Neumann ordinal, by `∈`-recursion.** The rank of `y`, as a von Neumann
ordinal, is `C ∪ ⋃₀ C`, where `C` is the set of the ranks of the elements of `y`, as von Neumann
ordinals: an ordinal is smaller than the rank of `y` exactly when it is at most the rank of some
element of `y`. -/
theorem toZFSet_rank_eq_union_sUnion (y : ZFSet.{u}) :
    (rank y).toZFSet = (range fun z : y ↦ (rank z.val).toZFSet) ∪
      ⋃₀ range fun z : y ↦ (rank z.val).toZFSet := by
  ext w
  simp only [Ordinal.mem_toZFSet_iff, lt_rank_iff, mem_union, mem_range, mem_sUnion,
    Subtype.exists, exists_prop]
  constructor
  · rintro ⟨a, ⟨z, hz, ha⟩, rfl⟩
    rcases ha.eq_or_lt with rfl | ha
    · exact .inl ⟨z, hz, rfl⟩
    · exact .inr ⟨_, ⟨z, hz, rfl⟩, Ordinal.mem_toZFSet_iff.2 ⟨a, ha, rfl⟩⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, hw⟩)
    · exact ⟨_, ⟨z, hz, le_rfl⟩, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hw
      exact ⟨a, ⟨z, hz, ha.le⟩, rfl⟩

end ZFSet
