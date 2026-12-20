/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Conjugacy

/-!
# Intersection of Sylow pro-p subgroups

The intersection is intrinsic to the topological group. In particular it singles out
a normal Sylow pro-`p` subgroup without making any choice of Sylow subgroup.
-/

public section

open TauCeti

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- A continuous group isomorphism preserves the intersection of all Sylow pro-`p`
subgroups, including when the family is empty. -/
theorem ContinuousMulEquiv.map_sInf_isProPSylow (e : G ≃ₜ* H) (p : ℕ) :
    (sInf {P : Subgroup G | IsProPSylow p P}).map e.toMulEquiv.toMonoidHom =
      sInf {P : Subgroup H | IsProPSylow p P} := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_sInf, Subgroup.mem_sInf]
  constructor
  · intro hx P hP
    have h := hx _ (IsProPSylow.map_continuousMulEquiv hP e.symm)
    exact (Subgroup.mem_map_iff_mem e.symm.injective).mp h
  · intro hx P hP
    exact Subgroup.mem_map_equiv.mp (hx _ (IsProPSylow.map_continuousMulEquiv hP e))

/-- A normal Sylow pro-`p` subgroup of a compact totally disconnected group is the
intersection of all Sylow pro-`p` subgroups. -/
theorem TauCeti.IsProPSylow.sInf_eq_of_normal [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {p : ℕ} [Fact p.Prime] {P : Subgroup G}
    (hP : IsProPSylow p P) (hn : P.Normal) :
    sInf {Q : Subgroup G | IsProPSylow p Q} = P := by
  refine le_antisymm (sInf_le hP) (le_sInf fun Q hQ ↦ ?_)
  exact (IsProPSylow.eq_of_normal p G P Q hP hQ hn).le
