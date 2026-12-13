/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Order lemmas for infinite sums and products

This file supplements `Mathlib.Topology.Algebra.InfiniteSum.Order` with existence of a factor
above `1` (or a positive summand) when an infinite product exceeds `1` (or an infinite sum is
positive), and with the bound of a factor (or summand) that is at most each of `n` other ones.

## Main results

* `HasProd.exists_one_lt`, `HasSum.exists_pos`: in a linearly ordered commutative monoid with a
  closed downward interval topology and left-monotonic multiplication, an infinite product strictly
  greater than `1` (or positive infinite sum) along a nontrivial summation filter has at least one
  factor greater than `1` (or positive summand).
* `Multipliable.pow_card_add_one_le_tprod`, `Summable.card_add_one_nsmul_le_tsum`: a factor
  `f j` (or summand) which is at most each `f i` for `i` in a finite set `s ∌ j` satisfies
  `f j ^ (#s + 1) ≤ ∏' i, f i` (or `(#s + 1) • f j ≤ ∑' i, f i`) when the factors off `s` and
  `j` are at least `1` (or nonnegative). For a nonnegative summable family this bounds `n + 1`
  times a summand off a set of `n` largest summands by the sum.
-/

public section

/-- In a linearly ordered commutative monoid with closed downward rays and left-monotone
multiplication, an infinite product strictly greater than `1` along a nontrivial summation filter
has a factor strictly greater than `1`. -/
@[to_additive /-- In a linearly ordered additive commutative monoid with closed downward rays and
left-monotone addition, a positive infinite sum along a nontrivial summation filter has a positive
summand. -/]
theorem HasProd.exists_one_lt {ι α : Type*} {L : SummationFilter ι} [CommMonoid α] [LinearOrder α]
    [MulLeftMono α] [TopologicalSpace α] [ClosedIicTopology α] [L.NeBot]
    {f : ι → α} {a : α} (hprod : HasProd f a L) (ha : 1 < a) : ∃ i, 1 < f i := by
  by_contra! h
  exact (hasProd_le_of_prod_le hprod fun _ ↦ Finset.prod_le_one fun i _ ↦ h i).not_gt ha

/-- If `f j ≤ f i` for every `i` in a finite set `s` not containing `j`, and the factors off `s`
and `j` are at least `1`, then `f j ^ (#s + 1) ≤ ∏' i, f i`. -/
@[to_additive card_add_one_nsmul_le_tsum /-- If `f j ≤ f i` for every `i` in a finite set `s`
not containing `j`, and the summands off `s` and `j` are nonnegative, then
`(#s + 1) • f j ≤ ∑' i, f i`. -/]
theorem Multipliable.pow_card_add_one_le_tprod {ι α : Type*} {L : SummationFilter ι}
    [L.NeBot] [L.LeAtTop] [CommMonoid α] [Preorder α] [IsOrderedMonoid α] [TopologicalSpace α]
    [OrderClosedTopology α] {f : ι → α} (hf : Multipliable f L) {s : Finset ι} {j : ι}
    (hj : j ∉ s) (hs : ∀ i ∈ s, f j ≤ f i) (h1 : ∀ i ∉ s, i ≠ j → 1 ≤ f i) :
    f j ^ (s.card + 1) ≤ ∏'[L] i, f i := by
  classical
  calc f j ^ (s.card + 1) = f j ^ s.card * f j := pow_succ _ _
    _ ≤ (∏ i ∈ s, f i) * f j := by gcongr; exact Finset.pow_card_le_prod _ _ _ hs
    _ = ∏ i ∈ insert j s, f i := by rw [Finset.prod_insert hj, mul_comm]
    _ ≤ ∏'[L] i, f i := hf.prod_le_tprod _ fun i hi => by
      rw [Finset.mem_insert, not_or] at hi
      exact h1 i hi.2 hi.1
