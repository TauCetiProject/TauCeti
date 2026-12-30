/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups

/-!
# Groups with no small subgroups are Hausdorff

If an element `g` of a topological group lies in every neighbourhood of `1`, then so do all its
powers. If the group has no small subgroups, then `g = 1`, so the group is Hausdorff
(`TauCeti.HasNoSmallSubgroups.t2Space`).
-/

public section

open scoped Topology

namespace TauCeti

/-- A topological group with no small subgroups is Hausdorff: the powers of an element that lies
in every neighbourhood of `1` do so too. -/
@[to_additive /-- A topological additive group with no small additive subgroups is Hausdorff: the
multiples of an element that lies in every neighbourhood of `0` do so too. -/]
theorem HasNoSmallSubgroups.t2Space {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : HasNoSmallSubgroups G) : T2Space G := by
  obtain ⟨U, hU, hpow⟩ := hasNoSmallSubgroups_iff_forall_zpow_mem.1 hG
  refine IsTopologicalGroup.t2Space_of_one_sep fun g hg ↦ ?_
  by_contra! h
  exact hg <| hpow g fun n ↦
    h _ ((continuous_zpow n).continuousAt.preimage_mem_nhds (by simpa using hU))

end TauCeti
