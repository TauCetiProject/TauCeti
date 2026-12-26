/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Splitting a sum along a set and its complement

In a complete canonically ordered additive monoid such as `ℝ≥0∞`, every family is summable, so a
sum over the indices `i ≠ j`, for `j ∈ A`, is the sum over the indices `i ≠ j` in `A` plus the
sum over `Aᶜ`, which does not contain `j`. In the same way a double sum over all pairs splits into
four parts along a set `s`; if its two mixed parts agree term by term, one of them counts twice.

## Main results

* `TauCeti.tsum_ite_eq_add_tsum_indicator_compl`.
* `TauCeti.tsum_tsum_eq_add_of_symm`: the splitting of a double sum along `s`, in a complete
  canonically ordered additive monoid with a T3 topology.
-/

public section

namespace TauCeti

variable {ι α : Type*} [AddCommMonoid α] [CompleteLattice α] [CanonicallyOrderedAdd α]
  [TopologicalSpace α] [SupConvergenceClass α] [T2Space α] [ContinuousAdd α] [DecidableEq ι]

/-- For `j ∈ A`, a sum over the indices `i ≠ j` in a complete canonically ordered additive monoid
splits into the sum over the indices `i ≠ j` in `A` and the sum over `Aᶜ`; the second sum never
meets `j`. -/
theorem tsum_ite_eq_add_tsum_indicator_compl {A : Set ι} {j : ι} (hj : j ∈ A) (f : ι → α) :
    (∑' i, if i = j then 0 else f i) =
      (∑' i, if i = j then 0 else A.indicator f i) + ∑' i, Aᶜ.indicator f i := by
  rw [← tsum_add]
  refine tsum_congr fun i ↦ ?_
  split_ifs with hij
  · rw [zero_add, Set.indicator_of_notMem (Set.notMem_compl_iff.2 (hij ▸ hj))]
  · rw [Set.indicator_self_add_compl_apply]

omit [T2Space α] [DecidableEq ι] in
/-- Let `s` be a set and `E` a double family with `E i j = E j i` for `i ∈ s` and `j ∉ s`, in a
complete canonically ordered additive monoid with a T3 topology and continuous addition, in which
increasing families converge to their suprema, such as `ℝ≥0∞`. Then in the sum of `E` over all
pairs, the pairs with exactly one entry in `s` are the sum over `s × sᶜ` counted twice. -/
theorem tsum_tsum_eq_add_of_symm [T3Space α] {E : ι → ι → α} {s : Set ι}
    (hE : ∀ i ∈ s, ∀ j ∉ s, E i j = E j i) :
    ∑' i, ∑' j, E i j = ∑' i : s, (∑' j : s, E i j + 2 • ∑' j : ↥sᶜ, E i j) +
      ∑' i : ↥sᶜ, ∑' j : ↥sᶜ, E i j := by
  have hs (f : ι → α) : ∑' i, f i = ∑' i : s, f i + ∑' i : ↥sᶜ, f i :=
    (CompleteLattice.summable.tsum_add_tsum_compl CompleteLattice.summable).symm
  have hcross : ∑' i : ↥sᶜ, ∑' j : s, E i j = ∑' i : s, ∑' j : ↥sᶜ, E i j := by
    rw [tsum_comm]
    exact tsum_congr fun i ↦ tsum_congr fun j ↦ (hE i i.property j j.property).symm
  rw [hs]
  simp only [hs (E _), tsum_add, hcross, two_nsmul, add_assoc]

end TauCeti
