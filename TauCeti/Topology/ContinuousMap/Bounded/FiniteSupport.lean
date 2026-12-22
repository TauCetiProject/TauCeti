/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Uniform closure of finitely supported bounded continuous functions

A bounded continuous family is in the uniform closure of the finitely supported families exactly
when it tends to zero along the cofinite filter; on sequences, this is convergence along `atTop`.
-/

public section

open Set Filter
open scoped BoundedContinuousFunction NNReal Topology

/-- A bounded continuous family is in the uniform closure of the finitely supported families
if and only if it tends to zero along the cofinite filter. -/
theorem BoundedContinuousFunction.mem_closure_setOf_hasFiniteSupport_iff_tendsto_cofinite
    {I β : Type*} [TopologicalSpace I] [PseudoMetricSpace β] [Zero β] (f : I →ᵇ β) :
    f ∈ closure {g : I →ᵇ β | Function.HasFiniteSupport g} ↔ Tendsto f cofinite (𝓝 0) := by
  classical
  rw [Metric.mem_closure_iff, Metric.tendsto_nhds]
  refine ⟨fun hf ε hε ↦ ?_, fun hf ε hε ↦ ?_⟩
  · obtain ⟨g, hg, hfg⟩ := hf ε hε
    filter_upwards [tendsto_pure.mp (tendsto_cofinite_pure_iff.mpr hg)] with i hi
    exact hi ▸ (BoundedContinuousFunction.dist_coe_le_dist i).trans_lt hfg
  · let d : I → ℝ := fun i ↦ dist (f i) 0
    have hfinite : {i | ¬d i < ε / 2}.Finite := eventually_cofinite.mp (hf _ (half_pos hε))
    obtain ⟨r, hr, hnot⟩ := (Ioo_infinite (half_lt_self hε)).exists_notMem_finite (hfinite.image d)
    have hne (i : I) : d i ≠ r := fun hi ↦ hnot ⟨i, not_lt.mpr (hi ▸ hr.1.le), hi⟩
    let s := d ⁻¹' Ioi r
    have heq : s = d ⁻¹' Ici r := Set.ext fun i ↦ (Ne.symm (hne i)).le_iff_lt.symm
    have hd : Continuous d := f.continuous.dist continuous_const
    have hs : IsClopen s := ⟨heq.symm ▸ isClosed_Ici.preimage hd, isOpen_Ioi.preimage hd⟩
    have hfin : (s.indicator f).HasFiniteSupport :=
      hfinite.subset fun i hi ↦ not_lt.mpr (hr.1.trans (support_indicator_subset hi)).le
    obtain ⟨g, hcoe⟩ : ∃ g : I →ᵇ β, (g : I → β) = s.indicator f := by
      have hrange : range (s.indicator f) ⊆ insert 0 (range f) := by
        rintro x ⟨i, rfl⟩
        by_cases hi : i ∈ s <;> simp [hi]
      obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp ((f.isBounded_range.insert 0).subset hrange)
      exact ⟨BoundedContinuousFunction.mkOfBound
        ⟨s.indicator f, hs.continuous_indicator f.continuous⟩ C hC,
        BoundedContinuousFunction.mkOfBound_coe.trans (ContinuousMap.coe_mk _ _)⟩
    refine ⟨g, by simpa only [mem_ofPred_eq, hcoe] using hfin, ?_⟩
    have hr₀ : 0 ≤ r := (half_pos hε).le.trans hr.1.le
    refine ((BoundedContinuousFunction.dist_le hr₀).mpr fun i ↦ ?_).trans_lt hr.2
    rw [congrFun hcoe i]
    by_cases hi : i ∈ s
    · simpa only [indicator_of_mem hi, dist_self] using hr₀
    · simpa only [indicator_of_notMem hi] using (not_lt.mp hi : d i ≤ r)

/-- A bounded sequence is in the uniform closure of the finitely supported sequences if and only
if it tends to zero along `atTop`. -/
theorem BoundedContinuousFunction.mem_closure_setOf_hasFiniteSupport_iff_tendsto_atTop
    {β : Type*} [PseudoMetricSpace β] [Zero β] (f : ℕ →ᵇ β) :
    f ∈ closure {g : ℕ →ᵇ β | Function.HasFiniteSupport g} ↔ Tendsto f atTop (𝓝 0) := by
  simpa only [Nat.cofinite_eq_atTop] using f.mem_closure_setOf_hasFiniteSupport_iff_tendsto_cofinite
