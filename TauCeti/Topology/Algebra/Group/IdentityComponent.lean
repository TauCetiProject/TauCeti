/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# The identity component as an intersection of open subgroups

The identity component of a topological group is contained in every open subgroup. In a locally
compact group it is the intersection of the open subgroups, because the quotient by it is locally
profinite.

## Main results

* `Subgroup.mem_connectedComponentOfOne_iff_forall_openSubgroup`: the identity component of a
  weakly locally compact group is the intersection of its open subgroups. The additive version is
  `AddSubgroup.mem_connectedComponentOfZero_iff_forall_openAddSubgroup`.

## References

* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis I*, §7.
-/

public section

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The identity component of a weakly locally compact group is the intersection of its open
subgroups.** -/
@[to_additive /-- **The identity component of a weakly locally compact additive group is the
intersection of its open additive subgroups.** -/]
theorem Subgroup.mem_connectedComponentOfOne_iff_forall_openSubgroup [WeaklyLocallyCompactSpace G]
    {g : G} : g ∈ Subgroup.connectedComponentOfOne G ↔ ∀ U : OpenSubgroup G, g ∈ U := by
  refine ⟨fun hg U ↦ Subgroup.connectedComponentOfOne_le_of_isOpen U.isOpen hg, fun h ↦ ?_⟩
  -- The quotient by the identity component is locally profinite.
  rw [← QuotientGroup.eq_one_iff]
  exact NonarchimedeanGroup.eq_one_of_forall_mem_isCompact_openSubgroup fun V _ ↦
    h (V.comap (QuotientGroup.mk' _) QuotientGroup.continuous_mk)
