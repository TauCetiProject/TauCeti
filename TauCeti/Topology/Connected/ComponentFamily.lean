/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Clopen
import TauCeti.Topology.ConnectedComponents

/-!
# Indexed families of connected components

A family of sets `U a`, indexed by `a : ι`, **is the family of connected components of a set
`s`** (`TauCeti.IsComponentFamily`) when each `U a` is nonempty and is the connected component of
`s` through any of its points, distinct indices give distinct sets, and the sets cover `s`. This is
how a critical set or a set of periodic points is presented as a disjoint union of pieces, for
instance by the images of a family of embeddings.

Then each set lies in `s` (`TauCeti.IsComponentFamily.subset`) and the sets cover exactly `s`
(`TauCeti.IsComponentFamily.iUnion_eq`). Distinct sets are disjoint
(`TauCeti.IsComponentFamily.pairwise_disjoint`), so each point of `s` lies in exactly one of them
(`TauCeti.IsComponentFamily.existsUnique_mem`). Each set is preconnected
(`TauCeti.IsComponentFamily.isPreconnected`), contains every preconnected subset of `s` which it
meets (`TauCeti.IsComponentFamily.subset_of_isPreconnected`), and is closed when `s` is
(`TauCeti.IsComponentFamily.isClosed`).
-/

public section

open Function Set

namespace TauCeti

variable {X ι : Type*} [TopologicalSpace X]

/-- A family of sets `U a` **is the family of connected components of `s`** when each `U a` is
nonempty and is the connected component of `s` through any of its points, distinct indices give
distinct sets, and the sets cover `s`. -/
structure IsComponentFamily (s : Set X) (U : ι → Set X) : Prop where
  /-- Each set is nonempty. -/
  nonempty (a : ι) : (U a).Nonempty
  /-- Each set is the connected component of `s` through any of its points. -/
  eq_connectedComponentIn (a : ι) {x : X} (hx : x ∈ U a) : U a = connectedComponentIn s x
  /-- Distinct indices give distinct sets. -/
  injective : Injective U
  /-- Every point of `s` lies in some set. -/
  subset_iUnion : s ⊆ ⋃ a, U a

namespace IsComponentFamily

variable {s : Set X} {U : ι → Set X} {x : X} (h : IsComponentFamily s U)
include h

/-- Each set of the family lies in `s`. -/
theorem subset (a : ι) : U a ⊆ s := by
  obtain ⟨x, hx⟩ := h.nonempty a
  rw [h.eq_connectedComponentIn a hx]
  exact connectedComponentIn_subset _ _

/-- The sets of the family cover exactly `s`. -/
theorem iUnion_eq : ⋃ a, U a = s :=
  (iUnion_subset h.subset).antisymm h.subset_iUnion

/-- Two sets of the family through the same point have the same index. -/
theorem eq_of_mem {a b : ι} (ha : x ∈ U a) (hb : x ∈ U b) : a = b :=
  h.injective ((h.eq_connectedComponentIn a ha).trans (h.eq_connectedComponentIn b hb).symm)

/-- Distinct sets of the family are disjoint. -/
theorem pairwise_disjoint : Pairwise (Disjoint on U) := fun _ _ hab ↦
  disjoint_left.2 fun _ ha hb ↦ hab (h.eq_of_mem ha hb)

/-- Each point of `s` lies in exactly one set of the family. -/
theorem existsUnique_mem (hx : x ∈ s) : ∃! a, x ∈ U a := by
  obtain ⟨a, ha⟩ := mem_iUnion.1 (h.subset_iUnion hx)
  exact ⟨a, ha, fun b hb ↦ h.eq_of_mem hb ha⟩

/-- Each set of the family is preconnected. -/
theorem isPreconnected (a : ι) : IsPreconnected (U a) := by
  obtain ⟨x, hx⟩ := h.nonempty a
  rw [h.eq_connectedComponentIn a hx]
  exact isPreconnected_connectedComponentIn

/-- A preconnected subset of `s` lies in every set of the family which it meets. -/
theorem subset_of_isPreconnected {t : Set X} (ht : IsPreconnected t) (hts : t ⊆ s) {a : ι}
    (hxt : x ∈ t) (hxa : x ∈ U a) : t ⊆ U a := by
  rw [h.eq_connectedComponentIn a hxa]
  exact ht.subset_connectedComponentIn hxt hts

/-- The sets of the family of connected components of a closed set are closed. -/
theorem isClosed (hs : IsClosed s) (a : ι) : IsClosed (U a) := by
  obtain ⟨x, hx⟩ := h.nonempty a
  rw [h.eq_connectedComponentIn a hx]
  exact hs.connectedComponentIn

end IsComponentFamily

end TauCeti
