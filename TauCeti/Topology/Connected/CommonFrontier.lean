/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Frontier

/-!
# Equality of closed sets with a common frontier

Each preconnected interior avoids the common frontier. If the interiors meet, each lies in the
other, and the common frontier then determines the closed sets from their interiors.
-/

public section

open Set

variable {X : Type*} [TopologicalSpace X] {S T : Set X}

/-- Closed sets with equal frontiers and intersecting preconnected interiors are equal. -/
theorem IsClosed.eq_of_frontier_eq_of_preconnected_interiors
    (hS : IsClosed S) (hT : IsClosed T)
    (hSi : IsPreconnected (interior S)) (hTi : IsPreconnected (interior T))
    (hf : frontier S = frontier T) (hi : (interior S ∩ interior T).Nonempty) : S = T := by
  have interior_subset_of_frontier_eq {s t : Set X} (hs : IsPreconnected (interior s))
      (hfront : frontier s = frontier t) (hoverlap : (interior s ∩ interior t).Nonempty) :
      interior s ⊆ interior t := by
    refine interior_maximal (hs.subset_of_disjoint_frontier ?_ ?_) isOpen_interior
    · rw [← hfront]
      exact disjoint_interior_frontier
    · exact hoverlap.mono (inter_subset_inter_right _ interior_subset)
  have hinter : interior S = interior T :=
    (interior_subset_of_frontier_eq hSi hf hi).antisymm
      (interior_subset_of_frontier_eq hTi hf.symm (by simpa only [inter_comm] using hi))
  rw [← hS.closure_eq, ← hT.closure_eq]
  simp only [closure_eq_interior_union_frontier, hinter, hf]
