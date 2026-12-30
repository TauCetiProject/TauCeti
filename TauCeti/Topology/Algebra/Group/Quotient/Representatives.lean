/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Compactness.Compact

/-!
# Local representatives for a compact family of cosets

Suppose a map separates the left cosets of a subgroup and is continuous
on a compact set of representatives. Near a given value, each value
from this compact family has a representative near the given point.
This gives local lifts without assuming a continuous section.
-/

public section

open Set Filter Topology MulOpposite
open scoped Pointwise

/-- A compact set of representatives lets us lift nearby values of the coset map
into any prescribed neighborhood of `x`. -/
theorem IsCompact.eventually_exists_mem_of_cosets {G Y : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul Gᵐᵒᵖ G] [TopologicalSpace Y] [T2Space Y] {U : Subgroup G}
    {q : G → Y} {W V : Set G} {x : G} (hw : IsCompact W) (hq : ContinuousOn q W)
    (hs : ∀ a b, q a = q b ↔ a⁻¹ * b ∈ U) (hv : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (q x), y ∈ q '' W → ∃ v ∈ V, q v = y := by
  obtain ⟨O, hov, ho, hx⟩ := mem_nhds_iff.mp hv
  obtain ⟨t, ht, hsub⟩ := hw.exists_mem_nhds_inter_preimage_subset_of_forall_eq hq
    (ho.mul_right (t := (U : Set G))) (y := q x) fun g _ hg ↦
      ⟨x, hx, x⁻¹ * g, (hs x g).mp hg.symm, mul_inv_cancel_left _ _⟩
  filter_upwards [ht] with y hy
  rintro ⟨g, hg, rfl⟩
  obtain ⟨v, hv', u, hu, rfl⟩ := hsub ⟨hg, hy⟩
  exact ⟨v, hov hv', (hs _ _).mpr (by simpa using hu)⟩
