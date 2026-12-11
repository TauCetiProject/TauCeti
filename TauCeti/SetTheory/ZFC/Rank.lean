/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Rank
public import TauCeti.SetTheory.ZFC.Basic

/-!
# Ranks of ordered pairs

The Kuratowski ordered pair `ZFSet.pair x y = {{x}, {x, y}}` has rank two more than the larger
rank of its entries, so both entries have rank smaller than the pair. These complement Mathlib's
`ZFSet.rank_pair`, which computes the rank of the unordered pair `{x, y}`. They bound the ranks of
sets coded by recursion through ordered pairs, such as the names of set forcing written as sets of
pairs of a name and a condition.

## Main declarations

* `ZFSet.rank_pair_eq_succ_succ_max`: the rank of an ordered pair.
* `ZFSet.rank_lt_rank_pair_left`, `ZFSet.rank_lt_rank_pair_right`: each entry of an ordered pair
  has rank smaller than the pair.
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

end ZFSet
