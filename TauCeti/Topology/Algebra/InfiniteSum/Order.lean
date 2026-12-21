/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Topology.Order.DecreasingRearrangement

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
* `HasSum.finite_and_ncard_le_of_le`: a set of summands bounded below by a positive constant
  has cardinality at most the sum divided by that constant if the remaining terms are nonnegative.
* `HasSum.sum_indicator_compl_lt`: if a finite set `s` carries all but `η` of a sum whose
  summands off `s` are nonnegative, then the summands off `s` add up to less than `η` on every
  finite set.
-/

public section

/-- A positive lower bound on a set of summands bounds its cardinality, provided the
remaining summands are nonnegative. -/
theorem HasSum.finite_and_ncard_le_of_le {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K]
    {f : ι → K} {a c : K} {s : Set ι} (hf : HasSum f a) (hc : 0 < c)
    (hs : ∀ i ∈ s, c ≤ f i) (h : ∀ i ∉ s, 0 ≤ f i) :
    s.Finite ∧ (s.ncard : K) ≤ a / c := by
  have hfin : s.Finite :=
    (TauCeti.finite_setOf_le_of_tendsto_cofinite_zero hf.summable.tendsto_cofinite_zero hc).subset
      fun i hi ↦ hs i hi
  refine ⟨hfin, (le_div_iff₀ hc).mpr ?_⟩
  rw [Set.ncard_eq_toFinset_card s hfin, ← nsmul_eq_mul]
  exact (hfin.toFinset.card_nsmul_le_sum f c fun i hi ↦ hs i (by simpa using hi)).trans
    (sum_le_hasSum _ (fun i hi ↦ h i (by simpa using hi)) hf)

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

/-- If a finite set `s` carries all but `η` of the sum `a` of `f`, and the summands off `s` are
nonnegative, then the summands off `s` add up to less than `η` on every finite set. -/
theorem HasSum.sum_indicator_compl_lt {ι α : Type*} [AddCommGroup α] [PartialOrder α]
    [IsOrderedAddMonoid α] [TopologicalSpace α] [OrderClosedTopology α] {f : ι → α} {a : α}
    (hf : HasSum f a) {s : Finset ι} (hf0 : ∀ i ∉ s, 0 ≤ f i) {η : α}
    (hs : a - η < ∑ i ∈ s, f i) (t : Finset ι) :
    ∑ i ∈ t, (↑s : Set ι)ᶜ.indicator f i < η := by
  classical
  have hle := sum_le_hasSum (t.filter (· ∉ s) ∪ s)
    (fun i hi ↦ hf0 i fun h ↦ hi (Finset.mem_union_right _ h)) hf
  rw [Finset.sum_union (Finset.disjoint_left.2 fun i hi ↦ (Finset.mem_filter.1 hi).2)] at hle
  rw [← Finset.sum_filter_add_sum_filter_not t (· ∈ s), Finset.sum_eq_zero fun i hi ↦
    Set.indicator_of_notMem (by simpa using (Finset.mem_filter.1 hi).2) f, _root_.zero_add]
  rw [Finset.sum_congr rfl fun i hi ↦
    Set.indicator_of_mem (by simpa using (Finset.mem_filter.1 hi).2) f]
  exact (le_sub_iff_add_le.2 hle).trans_lt (sub_lt_comm.1 hs)
