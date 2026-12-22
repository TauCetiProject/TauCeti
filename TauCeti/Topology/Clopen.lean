/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Basic

/-!
# Clopen sets from finite closed covers

The complement of each member of a finite disjoint closed cover is a finite union of closed sets.
-/

public section

open Function Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- Every member of a finite pairwise disjoint closed cover is clopen. -/
theorem isClopen_of_finite_pairwiseDisjoint_closed_cover {ι : Type*} [Finite ι] {U : ι → Set X}
    (hclosed : ∀ i, IsClosed (U i)) (hdisj : Pairwise (Disjoint on U))
    (hunion : ⋃ i, U i = univ) (i : ι) : IsClopen (U i) := by
  refine ⟨hclosed i, ?_⟩
  rw [← isClosed_compl_iff, compl_eq_univ_sdiff, ← hunion, iUnion_sdiff]
  refine isClosed_iUnion_of_finite fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hne
  · simp
  · simpa only [(hdisj hne).sdiff_eq_left] using hclosed j

end TauCeti
