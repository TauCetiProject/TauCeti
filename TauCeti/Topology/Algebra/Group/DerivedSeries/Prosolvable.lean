/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.DerivedSeries
public import TauCeti.Topology.Algebra.Group.Profinite.Basic

/-!
# The closed derived series of a prosolvable group

The closed derived series of a profinite group has trivial intersection exactly when every
quotient by an open normal subgroup is solvable. In one direction, each solvable quotient kills
some term of the series, and the open normal subgroups separate points. In the other direction,
compactness makes the series cofinal among neighbourhoods of the identity, so each open normal
subgroup contains a term.
-/

public section

open scoped Topology

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- In a prosolvable profinite group, the closed derived series has trivial intersection. -/
theorem iInf_closedDerivedSeries_eq_bot [TotallyDisconnectedSpace G]
    (h : ∀ U : OpenNormalSubgroup G, Group.IsSolvable (G ⧸ U.toSubgroup)) :
    (⨅ n, closedDerivedSeries G n) = ⊥ := by
  apply bot_unique
  rw [← Subgroup.iInf_openNormalSubgroup_eq_bot (G := G)]
  refine le_iInf fun U ↦ ?_
  obtain ⟨n, hn⟩ := (h U).solvable
  exact (iInf_le _ n).trans
    ((closedDerivedSeries_le_iff_derivedSeries_quotient_eq_bot U.toOpenSubgroup.isClosed n).mpr hn)

/-- A profinite group is prosolvable exactly when its closed derived series has trivial
intersection. -/
theorem iInf_closedDerivedSeries_eq_bot_iff [TotallyDisconnectedSpace G] :
    (⨅ n, closedDerivedSeries G n) = ⊥ ↔
      ∀ U : OpenNormalSubgroup G, Group.IsSolvable (G ⧸ U.toSubgroup) := by
  refine ⟨fun h U ↦ ?_, iInf_closedDerivedSeries_eq_bot⟩
  have hanti : Antitone fun n ↦ (closedDerivedSeries G n : Set G) :=
    fun _ _ hmn ↦ SetLike.coe_subset_coe.mpr (closedDerivedSeries_antitone G hmn)
  have hU : (U.toSubgroup : Set G) ∈ 𝓝ˢ (⋂ n, (closedDerivedSeries G n : Set G)) := by
    rw [← Subgroup.coe_iInf, h, Subgroup.coe_bot, nhdsSet_singleton]
    exact U.toOpenSubgroup.isOpen.mem_nhds U.toSubgroup.one_mem
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_compactSpace hanti.directed_ge
    (isClosed_closedDerivedSeries G) hU
  exact ⟨⟨n, (closedDerivedSeries_le_iff_derivedSeries_quotient_eq_bot
    U.toOpenSubgroup.isClosed n).mp (SetLike.coe_subset_coe.mp hn)⟩⟩

end TauCeti
