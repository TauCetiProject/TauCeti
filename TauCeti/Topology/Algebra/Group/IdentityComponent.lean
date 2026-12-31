/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# The identity component, open subgroups and totally disconnected images

The identity component of a topological group is contained in every open subgroup, and in the kernel
of every continuous homomorphism with totally disconnected range. In a locally compact group it is
the intersection of the open subgroups, because the quotient by it is locally profinite.

## Main results

* `Subgroup.mem_connectedComponentOfOne_iff_forall_openSubgroup`: the identity component of a
  weakly locally compact group is the intersection of its open subgroups.
* `ContinuousMonoidHom.connectedComponentOfOne_le_ker`: a continuous homomorphism with totally
  disconnected range is trivial on the identity component.

## References

* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis I*, §7.
-/

public section

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The identity component of a weakly locally compact group is the intersection of its open
subgroups.** -/
theorem Subgroup.mem_connectedComponentOfOne_iff_forall_openSubgroup [WeaklyLocallyCompactSpace G]
    {g : G} : g ∈ Subgroup.connectedComponentOfOne G ↔ ∀ U : OpenSubgroup G, g ∈ U := by
  refine ⟨fun hg U ↦ Subgroup.connectedComponentOfOne_le_of_isOpen U.isOpen hg, fun h ↦ ?_⟩
  -- The quotient by the identity component is locally profinite.
  rw [← QuotientGroup.eq_one_iff]
  exact NonarchimedeanGroup.eq_one_of_forall_mem_isCompact_openSubgroup fun V _ ↦
    h (V.comap (QuotientGroup.mk' _) QuotientGroup.continuous_mk)

/-- A continuous homomorphism from a topological group to a monoid is trivial on the identity
component if its range is totally disconnected, for instance if the target is, or if the target is
`T₁` and the range is finite. -/
theorem ContinuousMonoidHom.connectedComponentOfOne_le_ker {M : Type*} [Monoid M]
    [TopologicalSpace M] (f : G →ₜ* M) (hf : IsTotallyDisconnected (Set.range f)) :
    Subgroup.connectedComponentOfOne G ≤ (f : G →* M).ker := fun _ hg ↦
  hf _ (Set.image_subset_range _ _)
    (isPreconnected_connectedComponent.image _ (map_continuous f).continuousOn)
    (Set.mem_image_of_mem f hg) ⟨1, mem_connectedComponent, map_one f⟩
