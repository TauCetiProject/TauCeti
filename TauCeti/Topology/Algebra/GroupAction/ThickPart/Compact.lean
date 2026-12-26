/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.ThickPart.Basic

/-!
# Compact subsets of an orbit with discrete stabilizer

Let a topological group act with an open orbit map at a point with discrete
stabilizer. Every compact subset of the orbit avoids `MulAction.thinPart X V`
for some neighborhood `V` of the identity. This gives a uniform initial condition
for estimates of nondivergence along trajectories that meet the compact set.
-/

public section

open Set
open scoped Topology Pointwise

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]

variable [IsTopologicalGroup G] [TopologicalSpace X]

/-- If the orbit map is open and the stabilizer is discrete, each compact subset of
the orbit misses the thin part for some neighborhood of the identity. -/
theorem exists_subset_compl_thinPart_of_isCompact (x : X) [DiscreteTopology (stabilizer G x)]
    (ho : IsOpenMap (fun g : G ↦ g • x)) {S : Set X} (hS : IsCompact S) (hs : S ⊆ orbit G x) :
    ∃ V ∈ 𝓝 (1 : G), S ⊆ (thinPart X V)ᶜ := by
  obtain ⟨U, hu, hU⟩ := exists_notMem_thinPart_of_discreteTopology_stabilizer (G := G) x
  refine hS.induction_on (p := fun s ↦ ∃ V ∈ 𝓝 (1 : G), s ⊆ (thinPart X V)ᶜ)
    ⟨U, hu, empty_subset _⟩ ?_ ?_ ?_
  · rintro s t hst ⟨V, hv, ht⟩
    exact ⟨V, hv, hst.trans ht⟩
  · rintro s t ⟨V, hv, hv'⟩ ⟨W, hw, hw'⟩
    exact ⟨V ∩ W, Filter.inter_mem hv hw, union_subset
      (hv'.trans (compl_subset_compl.mpr (thinPart_mono inter_subset_left)))
      (hw'.trans (compl_subset_compl.mpr (thinPart_mono inter_subset_right)))⟩
  · intro y hy
    obtain ⟨g, rfl⟩ := hs hy
    have hc : Continuous (fun p : G × G ↦ p.1⁻¹ * p.2 * p.1) := by fun_prop
    obtain ⟨W, hw, V, hv, h⟩ := mem_nhds_prod_iff.mp
      (hc.continuousAt (x := (g, 1)) (show U ∈ 𝓝 (g⁻¹ * 1 * g) by simpa using hu))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (ho.image_mem_nhds hw), V, hv, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_compl_iff, smul_mem_thinPart_iff]
    refine fun ht ↦ hU (thinPart_mono ?_ ht)
    intro b hb
    have hm : a⁻¹ * (a * b * a⁻¹) * a ∈ U := h (show (a, a * b * a⁻¹) ∈ W ×ˢ V from ⟨ha, hb⟩)
    simpa [mul_assoc] using hm

end MulAction
