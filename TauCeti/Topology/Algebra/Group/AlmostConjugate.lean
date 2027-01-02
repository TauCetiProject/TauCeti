/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.GroupTheory.AlmostConjugate.FiniteIndex
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Testing almost conjugacy in a compact group

In particular, for open subgroups of a profinite group one may use any open normal subgroup
contained in their intersection. Only compactness and separate continuity are needed.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G]

/-- In a compact group, reduction modulo an open normal subgroup tests almost conjugacy of
any two subgroups containing it. These subgroups are automatically open. -/
theorem almostConjugateOfFiniteIndex_iff_almostConjugate_map_of_isOpen
    {H K N : Subgroup G} [N.Normal]
    (hN : IsOpen (N : Set G)) (h : N ≤ H ⊓ K) :
    H.AlmostConjugateOfFiniteIndex K ↔
      (H.map (QuotientGroup.mk' N)).AlmostConjugate (K.map (QuotientGroup.mk' N)) := by
  have : N.FiniteIndex := OpenSubgroup.finiteIndex_toSubgroup ⟨N, hN⟩
  exact almostConjugateOfFiniteIndex_iff_almostConjugate_map h

end Subgroup
