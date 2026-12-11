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

Both entries of the Kuratowski ordered pair `ZFSet.pair x y = {{x}, {x, y}}` have rank smaller
than the pair. These complement Mathlib's `ZFSet.rank_pair`, which computes the rank of the
unordered pair `{x, y}`. They bound the ranks of sets coded by recursion through ordered pairs,
such as the names of set forcing written as sets of pairs of a name and a condition.

## Main declarations

* `ZFSet.rank_lt_rank_pair_left`, `ZFSet.rank_lt_rank_pair_right`: each entry of an ordered pair
  has rank smaller than the pair.
-/

public section

universe u

namespace ZFSet

/-- The first entry of an ordered pair has rank smaller than the pair. -/
theorem rank_lt_rank_pair_left (x y : ZFSet.{u}) : rank x < rank (pair x y) :=
  (rank_lt_of_mem (mem_singleton.2 rfl)).trans (rank_lt_of_mem (singleton_mem_pair x y))

/-- The second entry of an ordered pair has rank smaller than the pair. -/
theorem rank_lt_rank_pair_right (x y : ZFSet.{u}) : rank y < rank (pair x y) := by
  refine (rank_lt_of_mem (mem_pair.2 (Or.inr rfl) : y ∈ ({x, y} : ZFSet.{u}))).trans
    (rank_lt_of_mem ?_)
  rw [← SetLike.mem_coe, coe_pair]
  exact Or.inr rfl

end ZFSet
