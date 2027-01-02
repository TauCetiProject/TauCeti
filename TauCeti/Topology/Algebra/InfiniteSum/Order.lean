/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Topology.Order.OrderClosed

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
* `HasSum.finite_and_ncard_nsmul_le`: a set of summands bounded below by a positive constant
  is finite, with cardinality times that constant at most the sum for nonnegative remaining terms.
* `HasSum.sum_indicator_compl_lt`: if a finite set `s` carries all but `η` of a sum whose
  summands off `s` are nonnegative, then the summands off `s` add up to less than `η` on every
  finite set.
* `HasSum.finite_and_abs_ncard_sub_le_div_min`: for a family with values in `[0, 1]` summing to
  `v`, a superlevel set at a threshold `t ∈ (0, 1)` is finite and its cardinality differs from `v`
  by at most `∑ μ i * (1 - μ i)` divided by `min t (1 - t)`.
-/

public section

/-- A positive lower bound on a set of summands bounds its cardinality, provided the
remaining summands are nonnegative. -/
theorem HasSum.finite_and_ncard_nsmul_le {ι α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] [TopologicalSpace α] [OrderTopology α]
    {f : ι → α} {a c : α} {s : Set ι} (hf : HasSum f a) (hc : 0 < c)
    (hs : ∀ i ∈ s, c ≤ f i) (h : ∀ i ∉ s, 0 ≤ f i) :
    s.Finite ∧ s.ncard • c ≤ a := by
  have hfin : s.Finite :=
    (hf.summable.tendsto_cofinite_zero.finite_setOf_le hc).subset fun i hi ↦ hs i hi
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hfin]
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

/-- Let `μ` be a family with values in `[0, 1]` summing to `v`, and let `D` be the sum of the
defects `μ i * (1 - μ i)`. For `0 < t < 1`, every set `s` of indices lying between the superlevel
sets `{i | t < μ i}` and `{i | t ≤ μ i}` is finite, and its cardinality differs from `v` by at
most `D / min t (1 - t)`. -/
theorem HasSum.finite_and_abs_ncard_sub_le_div_min {ι α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] [TopologicalSpace α] [OrderTopology α] {μ : ι → α} {v D t : α}
    (hv : HasSum μ v) (hD : HasSum (fun i ↦ μ i * (1 - μ i)) D) (hμ : ∀ i, μ i ∈ Set.Icc 0 1)
    (ht₀ : 0 < t) (ht₁ : t < 1) {s : Set ι} (hs : ∀ i ∈ s, t ≤ μ i) (hs' : ∀ i ∉ s, μ i ≤ t) :
    s.Finite ∧ |(s.ncard : α) - v| ≤ D / min t (1 - t) := by
  have hfin : s.Finite :=
    (hv.summable.tendsto_cofinite_zero.finite_setOf_le ht₀).subset fun i hi ↦ hs i hi
  refine ⟨hfin, ?_⟩
  have hm : 0 < min t (1 - t) := lt_min ht₀ (sub_pos.2 ht₁)
  have hcard : HasSum (s.indicator 1) (s.ncard : α) := by
    rw [Set.ncard_eq_toFinset_card s hfin]
    have h : HasSum (s.indicator (1 : ι → α)) (∑ i ∈ hfin.toFinset, s.indicator 1 i) :=
      hasSum_sum_of_ne_finset_zero fun i hi ↦ Set.indicator_of_notMem (by simpa using hi) _
    rw [Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem (hfin.mem_toFinset.1 hi) _] at h
    simpa only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  have hterm (i : ι) : |s.indicator 1 i - μ i| ≤ μ i * (1 - μ i) / min t (1 - t) := by
    obtain ⟨h0, h1⟩ := hμ i
    rw [le_div_iff₀ hm]
    by_cases hi : i ∈ s
    · rw [Set.indicator_of_mem hi, Pi.one_apply, abs_of_nonneg (sub_nonneg.2 h1)]
      nlinarith [min_le_left t (1 - t), hs i hi]
    · rw [Set.indicator_of_notMem hi, zero_sub, abs_neg, abs_of_nonneg h0]
      nlinarith [min_le_right t (1 - t), hs' i hi]
  have hsub := hcard.sub hv
  have hDm := hD.div_const (min t (1 - t))
  refine abs_le.2 ⟨?_, hasSum_le (fun i ↦ (abs_le.1 (hterm i)).2) hsub hDm⟩
  exact hasSum_le (fun i ↦ (abs_le.1 (hterm i)).1) hDm.neg hsub
