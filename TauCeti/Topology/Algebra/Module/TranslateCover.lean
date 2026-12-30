/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Shrinking a cover by translates

When translates of the interior of a set cover a compact set, compactness yields a single
contraction ratio that works for all the translates, even for an infinite family.
-/

public section

open Set Filter
open scoped Pointwise Topology

variable {E : Type*}

/-- If translates of the interior of `K` cover a compact set, then the same translations
of a common contraction of `K` still cover it. No convexity is required. -/
theorem IsCompact.exists_subset_iUnion_vadd_smul_of_subset_iUnion_vadd_interior
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [TopologicalSpace 𝕜] [OrderTopology 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatelyContinuousAdd E]
    [ContinuousSMul 𝕜 E] {S K : Set E} (hS : IsCompact S) {ι : Type*} {w : ι → E}
    (h : S ⊆ ⋃ i, w i +ᵥ interior K) :
    ∃ t ∈ Ioo (0 : 𝕜) 1, S ⊆ ⋃ i, w i +ᵥ t • K := by
  have hev : ∀ᶠ r : 𝕜 in 𝓝 1, ∀ x ∈ S, ∃ i, r • (x - w i) ∈ interior K := by
    apply hS.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (h hx)
    obtain ⟨y, hy, rfl⟩ := mem_vadd_set.mp hi
    have hc : Continuous (fun z : 𝕜 × E ↦ z.1 • (z.2 - w i)) := by
      simp only [sub_eq_add_neg]
      exact continuous_fst.smul (continuous_snd.add_const _)
    have hmem := ((isOpen_interior (s := K)).preimage hc).mem_nhds
      (x := ((1 : 𝕜), w i +ᵥ y)) (by simpa [vadd_eq_add] using hy)
    filter_upwards [hmem] with z hz using ⟨i, hz⟩
  have hgt : ∀ᶠ r in 𝓝[>] (1 : 𝕜), 1 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hcov⟩ := (hgt.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  have hr₀ := zero_lt_one.trans hr
  refine ⟨r⁻¹, ⟨inv_pos.mpr hr₀, inv_lt_one_of_one_lt₀ hr⟩, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcov x hx
  refine mem_iUnion.mpr ⟨i, mem_vadd_set.mpr ⟨_, smul_mem_smul_set (interior_subset hi), ?_⟩⟩
  rw [vadd_eq_add, inv_smul_smul₀ hr₀.ne', add_sub_cancel]
