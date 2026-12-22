/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.ResiduallyFinite
public import TauCeti.Topology.Algebra.Group.Profinite.Basic

/-!
# Divisibility in profinite groups

Profinite groups are residually finite, so `TauCeti.iInf_range_powMonoidHom_eq_bot` applies
to profinite abelian groups. In particular, to show that a class in a profinite abelianization
is trivial it suffices to realize it as an `n`-th power separately for each positive `n`.
-/

public section

/-- Profinite groups are residually finite since open normal subgroups have finite index
and separate points. -/
instance (priority := low) TauCeti.residuallyFinite_of_profinite (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    Group.ResiduallyFinite G :=
  Group.residuallyFinite_iff_forall_finiteIndex.mpr fun _ hx ↦
    Subgroup.eq_one_of_mem_iInf_openNormalSubgroup fun U ↦
      @hx U.toSubgroup Subgroup.finiteIndex_of_finite_quotient
