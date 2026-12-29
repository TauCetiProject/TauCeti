/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups

/-!
# Groups with no small subgroups are Hausdorff

In a topological group the closure of the trivial subgroup is a subgroup that lies in every
neighbourhood of `1`. If the group has no small subgroups, then this closure is trivial, so the
group is Hausdorff (`TauCeti.HasNoSmallSubgroups.t2Space`).
-/

public section

open scoped Topology

namespace TauCeti

/-- A topological group with no small subgroups is Hausdorff: the closure of the trivial subgroup is
a subgroup contained in every neighbourhood of `1`. -/
@[to_additive /-- A topological additive group with no small additive subgroups is Hausdorff: the
closure of the trivial subgroup is a subgroup contained in every neighbourhood of `0`. -/]
theorem HasNoSmallSubgroups.t2Space {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : HasNoSmallSubgroups G) : T2Space G := by
  obtain ⟨U, hU, hbot⟩ := hasNoSmallSubgroups_iff.mp hG
  have h : (⊥ : Subgroup G).topologicalClosure = ⊥ := by
    refine hbot _ fun g hg ↦ ?_
    obtain ⟨V, ⟨hV, hVc⟩, hVU⟩ := (closed_nhds_basis (1 : G)).mem_iff.1 hU
    refine hVU (closure_minimal ?_ hVc hg)
    simpa using mem_of_mem_nhds hV
  have h1 : IsClosed ({1} : Set G) := by
    simpa [h] using (⊥ : Subgroup G).isClosed_topologicalClosure
  have : T1Space G := IsTopologicalGroup.t1Space G h1
  infer_instance

end TauCeti
