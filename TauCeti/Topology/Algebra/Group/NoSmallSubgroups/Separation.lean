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

A continuous homomorphism from a topological group to a group with no small subgroups has closed
kernel (`ContinuousMonoidHom.isClosed_ker_of_hasNoSmallSubgroups`). The operations of the target
need not be continuous.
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

/-- A continuous homomorphism from a topological group to a group with no small subgroups has closed
kernel. The operations of the target need not be continuous. -/
@[to_additive /-- A continuous homomorphism from an additive topological group to an additive group
with no small additive subgroups has closed kernel. -/]
theorem ContinuousMonoidHom.isClosed_ker_of_hasNoSmallSubgroups {G G' : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] (f : G →ₜ* G')
    (hG' : TauCeti.HasNoSmallSubgroups G') : IsClosed (f.ker : Set G) := by
  obtain ⟨U, hU, hbot⟩ := TauCeti.hasNoSmallSubgroups_iff.1 hG'
  have hmap : f.ker.topologicalClosure.map (f : G →* G') = ⊥ := by
    refine hbot _ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hN : (fun y ↦ y⁻¹ * x) ⁻¹' (f ⁻¹' U) ∈ 𝓝 x :=
      (continuous_inv.mul_const x).continuousAt.preimage_mem_nhds
        (by simpa using f.continuous.continuousAt.preimage_mem_nhds (by simpa using hU))
    obtain ⟨y, hy, hyker⟩ := mem_closure_iff_nhds.1 hx _ hN
    have hy1 : f y = 1 := (f : G →* G').mem_ker.1 hyker
    simpa [hy1] using hy
  exact isClosed_of_closure_subset ((Subgroup.map_eq_bot_iff _).1 hmap)
