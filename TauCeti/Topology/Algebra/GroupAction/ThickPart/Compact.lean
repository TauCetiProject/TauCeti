/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.ThickPart.Basic
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.Topology.Algebra.GroupAction.Covering
import TauCeti.Topology.Algebra.GroupAction.Stabilizer

/-!
# Compact subsets of an orbit with discrete stabilizer

Let a topological group act on a space. Suppose the stabilizer of `x` is discrete
and the map from the group to the orbit of `x` is open in the subspace topology.
Each compact subset of the orbit avoids `MulAction.thinPart X V` for some
neighborhood `V` of the identity. This gives a uniform initial condition for
estimates of nondivergence along trajectories that meet the compact set.
-/

public section

open Filter Set
open scoped Topology

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]

variable [IsTopologicalGroup G] [TopologicalSpace X]

/-- Suppose the map from a topological group to the orbit of `x` is open in the
subspace topology and the stabilizer of `x` is discrete. Then each compact subset
of the orbit misses the thin part for some neighborhood of the identity. -/
theorem exists_subset_compl_thinPart_of_isCompact (x : X) [DiscreteTopology (stabilizer G x)]
    (ho : IsOpenMap (fun g : G ↦ g • (⟨x, mem_orbit_self x⟩ : orbit G x)))
    {S : Set X} (hS : IsCompact S) (hs : S ⊆ orbit G x) :
    ∃ V ∈ 𝓝 (1 : G), S ⊆ (thinPart X V)ᶜ := by
  let P (a : G) (y : X) := y ∈ orbit G x → a • y = y → a = 1
  suffices h : ∀ᶠ a in 𝓝 (1 : G), ∀ y ∈ S, P a y by
    refine ⟨{a | ∀ y ∈ S, P a y}, h, fun y hy ↦ mem_compl_thinPart_iff.mpr ?_⟩
    exact fun _ ha ↦ ha y hy (hs hy)
  apply hS.eventually_forall_of_forall_eventually (P := P)
  intro y hy
  obtain ⟨g, rfl⟩ := hs hy
  let z : orbit G x := ⟨x, mem_orbit_self x⟩
  have : DiscreteTopology (stabilizer G (g • z)) := by
    rw [TauCeti.stabilizer_orbit_coe]
    exact TauCeti.discreteTopology_stabilizer_of_mem_orbit (g • z).property
  have hopen : IsOpenMap (fun a : G ↦ a • (g • z)) := by
    simpa only [Function.comp_def, mul_smul] using ho.comp (isOpenMap_mul_right g)
  obtain ⟨V, hv, W, hw, hinj⟩ := hopen.exists_uniform_injOn_smul_const
  have hw' := mem_nhds_subtype_iff_nhdsWithin.mp hw
  rw [nhds_prod_eq, Filter.eventually_prod_iff]
  refine ⟨(· ∈ V), hv, _, mem_nhdsWithin_iff_eventually.mp hw', ?_⟩
  intro a ha u hu hu' hfix
  obtain ⟨w, hw, rfl⟩ := hu hu'
  exact hinj w hw ha (mem_of_mem_nhds hv)
    ((Subtype.ext hfix : a • w = w).trans (one_smul G w).symm)

end MulAction
