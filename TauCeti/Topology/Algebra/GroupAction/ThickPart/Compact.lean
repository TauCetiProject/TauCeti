/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.ThickPart
import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Compact subsets of an orbit with discrete stabilizer

A single neighborhood of the identity excludes nonidentity stabilizer elements at
every point of a compact subset of the orbit, provided that the orbit map is open.
-/

public section

open Set
open scoped Topology Pointwise

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]

/-- A discrete stabilizer gives a neighborhood whose thin part misses the base point. -/
theorem exists_notMem_thinPart_of_discrete_stabilizer (x : X)
    [DiscreteTopology (stabilizer G x)] :
    ∃ U ∈ 𝓝 (1 : G), x ∉ thinPart X U := by
  have hd : IsDiscrete (stabilizer G x : Set G) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨U, hu, hU⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd 1 (stabilizer G x).one_mem
  have h1 : (1 : G) ∈ U ∩ (stabilizer G x : Set G) := by rw [hU]; exact mem_singleton _
  refine ⟨U, hu.mem_nhds h1.1, mem_compl_thinPart_iff.mpr fun g hg hx ↦ ?_⟩
  have h : g ∈ U ∩ (stabilizer G x : Set G) := ⟨hg, hx⟩
  rwa [hU, mem_singleton_iff] at h

variable [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [TopologicalSpace X]

/-- If the orbit map is open and the stabilizer is discrete, each compact subset of
the orbit misses the thin part for some neighborhood of the identity. -/
theorem exists_subset_compl_thinPart_of_isCompact (x : X) [DiscreteTopology (stabilizer G x)]
    (ho : IsOpenMap (fun g : G ↦ g • x)) {S : Set X} (hS : IsCompact S) (hs : S ⊆ orbit G x) :
    ∃ V ∈ 𝓝 (1 : G), S ⊆ (thinPart X V)ᶜ := by
  obtain ⟨K, hk, hK⟩ := ho.exists_isCompact_subset_image hS hs
  obtain ⟨U, hu, hU⟩ := exists_notMem_thinPart_of_discrete_stabilizer (G := G) x
  obtain ⟨V, hv, hV⟩ := hk.inv.exists_nhds_one_conj_subset hu
  refine ⟨V, hv, ?_⟩
  intro y hy
  obtain ⟨g, hg, rfl⟩ := hK hy
  rw [mem_compl_iff, smul_mem_thinPart_iff]
  refine fun h ↦ hU (thinPart_mono ?_ h)
  intro a ha
  have hm := hV g⁻¹ (inv_mem_inv.mpr hg) (g * a * g⁻¹) ha
  simpa [mul_assoc] using hm

end MulAction
