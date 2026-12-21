/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Counting large terms of a real series

A bound on the sum controls how many terms can exceed a positive threshold.
The lower bound may hold on just the set being counted.
-/

public section

open Filter

/-- A positive lower bound on a set of summands bounds its cardinality, provided the
remaining summands are nonnegative. -/
theorem HasSum.finite_and_ncard_le_of_le {ι : Type*} {f : ι → ℝ} {a c : ℝ} {s : Set ι}
    (hf : HasSum f a) (hc : 0 < c) (hs : ∀ i ∈ s, c ≤ f i) (h : ∀ i ∉ s, 0 ≤ f i) :
    s.Finite ∧ (s.ncard : ℝ) ≤ a / c := by
  have ht := hf.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : s.Finite :=
    (eventually_cofinite.mp ht).subset fun i hi ↦ not_lt.mpr (hs i hi)
  refine ⟨hfin, (le_div_iff₀ hc).mpr ?_⟩
  rw [Set.ncard_eq_toFinset_card s hfin]
  calc
    _ = ∑ _i ∈ hfin.toFinset, c := by simp
    _ ≤ ∑ i ∈ hfin.toFinset, f i := Finset.sum_le_sum fun i hi ↦ hs i (by simpa using hi)
    _ ≤ a := sum_le_hasSum _ (fun i hi ↦ h i (by simpa using hi)) hf
