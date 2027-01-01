/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.SetTheory.ZFC.Rank
public import Mathlib.SetTheory.ZFC.VonNeumann
public import TauCeti.SetTheory.ZFC.Class.Transitive

/-!
# Ranks of ordered pairs, the rank as a von Neumann ordinal, and rank slices

The Kuratowski ordered pair `ZFSet.pair x y = {{x}, {x, y}}` has rank two more than the larger
rank of its entries, so both entries have rank smaller than the pair. These complement Mathlib's
`ZFSet.rank_pair`, which computes the rank of the unordered pair `{x, y}`. They bound the ranks of
sets coded by recursion through ordered pairs, such as the names of set forcing written as sets of
pairs of a name and a condition, and they bound the ranks of the sets `ZFSet.prod x y` of ordered
pairs and `ZFSet.funs x y` of functions, by two, respectively three, more than the larger rank of
`x` and `y`.

The rank of a set `y`, written as the von Neumann ordinal `(rank y).toZFSet`, satisfies the
`∈`-recursion `(rank y).toZFSet = C ∪ ⋃₀ C`, where `C` is the set of the ranks of the elements of
`y`, as von Neumann ordinals: the rank of `y` is the supremum of the successors of the ranks of its
elements. This is the form in which the rank is computed inside a transitive model of set theory.

Likewise, for a transitive set `M`, the *rank slices* `M ∩ V_(rank y)` satisfy the `∈`-recursion
`M ∩ V_(rank y) = {x ∈ M | ∃ z ∈ y, x ⊆ M ∩ V_(rank z)}`: an element of `M` has rank smaller than
that of `y` exactly when it is included in the slice of some element of `y`.

## Main declarations

* `ZFSet.rank_pair_eq_succ_succ_max`: the rank of an ordered pair.
* `ZFSet.rank_lt_rank_pair_left`, `ZFSet.rank_lt_rank_pair_right`: each entry of an ordered pair
  has rank smaller than the pair.
* `ZFSet.rank_prod_le`, `ZFSet.rank_funs_le`: the sets of ordered pairs and of functions between
  two sets have rank at most two, respectively three, more than the larger rank of the two sets.
* `ZFSet.exists_mem_rank_lt_and_rank_lt`: two sets of rank smaller than that of sets of rank
  smaller than that of `y` both have rank smaller than that of a single element of `y`.
* `ZFSet.toZFSet_rank_eq_union_sUnion`: the `∈`-recursion computing the rank of a set as a von
  Neumann ordinal.
* `ZFSet.IsTransitive.inter_vonNeumann_rank_eq_sep`: the `∈`-recursion computing the rank slices
  of a transitive set.
* `ZFClass.IsTransitive.rank_le_rank_apply`, `ZFSet.rank_le_rank_apply`: a map from a transitive
  class, or from the universe, to sets that preserves membership does not lower ranks.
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

/-- The set `ZFSet.prod x y` of ordered pairs of an element of `x` and an element of `y` has rank
at most two more than the larger rank of `x` and `y`. -/
theorem rank_prod_le (x y : ZFSet.{u}) :
    rank (prod x y) ≤ Order.succ (Order.succ (max (rank x) (rank y))) := by
  refine rank_le_iff.2 fun z hz ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 hz
  rw [rank_pair_eq_succ_succ_max, Order.succ_lt_succ_iff, Order.succ_lt_succ_iff]
  exact max_lt (lt_max_of_lt_left (rank_lt_of_mem ha)) (lt_max_of_lt_right (rank_lt_of_mem hb))

/-- The set `ZFSet.funs x y` of functions from `x` to `y`, coded as sets of ordered pairs, has rank
at most three more than the larger rank of `x` and `y`. -/
theorem rank_funs_le (x y : ZFSet.{u}) :
    rank (funs x y) ≤ Order.succ (Order.succ (Order.succ (max (rank x) (rank y)))) := by
  have hsub : funs x y ⊆ powerset (prod x y) := fun f hf ↦ mem_powerset.2 (mem_funs.1 hf).1
  exact (rank_mono hsub).trans <| (rank_powerset _).trans_le <|
    Order.succ_le_succ (rank_prod_le x y)

/-- If `a` has rank smaller than `b` and `c` has rank smaller than `d`, where `b` and `d` have rank
smaller than `y`, then a single element of `y` has rank larger than both `a` and `c`. This bounds
recursions that run on the ranks of two sets at once. -/
theorem exists_mem_rank_lt_and_rank_lt {a b c d y : ZFSet.{u}} (hab : rank a < rank b)
    (hb : rank b < rank y) (hcd : rank c < rank d) (hd : rank d < rank y) :
    ∃ z ∈ y, rank a < rank z ∧ rank c < rank z := by
  obtain ⟨z, hz, hle⟩ := lt_rank_iff.1 (max_lt hb hd)
  exact ⟨z, hz, hab.trans_le ((le_max_left _ _).trans hle),
    hcd.trans_le ((le_max_right _ _).trans hle)⟩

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

/-- **Rank slices of a transitive set, by `∈`-recursion.** For a transitive set `M`, the elements
of `M` of rank smaller than that of `y` are the elements of `M` included in one of the
corresponding sets `M ∩ V_ (rank z)` for the elements `z` of `y`. -/
theorem IsTransitive.inter_vonNeumann_rank_eq_sep {M : ZFSet.{u}} (hM : M.IsTransitive)
    (y : ZFSet.{u}) : M ∩ V_ (rank y) =
      M.sep fun x ↦ ∃ c ∈ range fun z : y ↦ M ∩ V_ (rank z.val), x ⊆ c := by
  ext x
  simp only [mem_inter, mem_vonNeumann, mem_sep, mem_range, Subtype.exists, exists_prop,
    exists_exists_and_eq_and]
  refine and_congr_right fun hxM ↦ ?_
  -- An element `x` of `M` is included in `M ∩ V_β` exactly when its rank is at most `β`.
  have hsub (β : Ordinal.{u}) : x ⊆ M ∩ V_ β ↔ rank x ≤ β := by
    rw [← subset_vonNeumann]
    exact ⟨fun h t ht ↦ (mem_inter.1 (h ht)).2,
      fun h t ht ↦ mem_inter.2 ⟨hM.mem_trans ht hxM, h ht⟩⟩
  simp only [hsub, lt_rank_iff]

/-- A map from a transitive class to sets that preserves membership does not lower ranks. -/
theorem _root_.ZFClass.IsTransitive.rank_le_rank_apply {C : ZFClass.{u}} (hC : C.IsTransitive)
    {j : C → ZFSet.{u}} (hj : ∀ x y : C, (x : ZFSet.{u}) ∈ (y : ZFSet.{u}) → j x ∈ j y) (x : C) :
    rank x ≤ rank (j x) := by
  obtain ⟨x, hx⟩ := x
  induction x using inductionOn with
  | _ x ih =>
    exact rank_le_iff.2 fun y hy ↦
      (ih y hy (hC.mem_trans hy hx)).trans_lt (rank_lt_of_mem (hj ⟨y, _⟩ ⟨x, hx⟩ hy))

/-- A map of sets that preserves membership does not lower ranks. -/
theorem rank_le_rank_apply {j : ZFSet.{u} → ZFSet.{u}} (hj : ∀ x y, x ∈ y → j x ∈ j y)
    (x : ZFSet.{u}) : rank x ≤ rank (j x) :=
  ZFClass.isTransitive_univ.rank_le_rank_apply (j := fun y ↦ j y) (fun y z ↦ hj y z)
    ⟨x, Set.mem_univ x⟩

end ZFSet
