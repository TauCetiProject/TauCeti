/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.LocallyClosed

import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Locally closed sets

A set is locally closed exactly when it is a difference of two open sets
(`TauCeti.isLocallyClosed_iff_exists_sdiff`).

The frontier of a closed or open set is nowhere dense (`IsClosed.isNowhereDense_frontier`,
`IsOpen.isNowhereDense_frontier`), and the sets with nowhere dense frontier are closed under unions
of two sets (`IsNowhereDense.frontier_union`). Such a set is nowhere dense exactly when its interior
is empty (`IsNowhereDense.isNowhereDense_iff_of_frontier`). In particular a locally closed set is
nowhere dense exactly when its interior is empty (`IsLocallyClosed.isNowhereDense_iff`). Since
finite unions of nowhere dense sets are nowhere dense, a nonempty space covered by finitely many
locally closed sets has one of them with nonempty interior
(`TauCeti.nonempty_interior_of_iUnion_of_isLocallyClosed`). This is the finite analogue of the Baire
category argument `nonempty_interior_of_iUnion_of_closed`, valid in every topological space.

A nonempty open set has a point off a given nowhere dense set (`IsNowhereDense.exists_mem_notMem`).

A set with empty interior need not be nowhere dense: the rationals have empty interior and are
dense in the real line. They are not locally closed.

A locally compact subspace of a Hausdorff space is locally closed
(`TauCeti.isLocallyClosed_of_locallyCompactSpace`), the converse of
`IsLocallyClosed.locallyCompactSpace`. So is the range of an embedding of a locally compact space
into a Hausdorff space (`Topology.IsEmbedding.isLocallyClosed_range`).
-/

public section

open Set

variable {X ι : Type*} [TopologicalSpace X] {s t : Set X}

/-- The frontier of a closed set is nowhere dense. -/
theorem IsClosed.isNowhereDense_frontier (hs : IsClosed s) : IsNowhereDense (frontier s) :=
  isClosed_frontier.isNowhereDense_iff.2 (interior_frontier hs)

/-- The frontier of an open set is nowhere dense. -/
theorem IsOpen.isNowhereDense_frontier (hs : IsOpen s) : IsNowhereDense (frontier s) :=
  frontier_compl s ▸ hs.isClosed_compl.isNowhereDense_frontier

/-- If two sets have nowhere dense frontiers, then so does their union. -/
theorem IsNowhereDense.frontier_union (hs : IsNowhereDense (frontier s))
    (ht : IsNowhereDense (frontier t)) : IsNowhereDense (frontier (s ∪ t)) :=
  (hs.union ht).mono <| (frontier_union_subset s t).trans <|
    union_subset_union inter_subset_left inter_subset_right

/-- A set with nowhere dense frontier is nowhere dense exactly when its interior is empty. -/
theorem IsNowhereDense.isNowhereDense_iff_of_frontier (h : IsNowhereDense (frontier s)) :
    IsNowhereDense s ↔ interior s = ∅ := by
  refine ⟨fun hs ↦ subset_empty_iff.1 (hs ▸ interior_mono subset_closure), fun hs ↦ h.mono ?_⟩
  rw [frontier, hs, sdiff_empty]
  exact subset_closure

/-- A locally closed set is nowhere dense exactly when its interior is empty. -/
theorem IsLocallyClosed.isNowhereDense_iff (hs : IsLocallyClosed s) :
    IsNowhereDense s ↔ interior s = ∅ := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hs
  exact ((hU.isNowhereDense_frontier.union hZ.isNowhereDense_frontier).mono <|
    (frontier_inter_subset U Z).trans <| union_subset_union inter_subset_left
      inter_subset_right).isNowhereDense_iff_of_frontier

/-- A nonempty open set has a point off a given nowhere dense set. -/
theorem IsNowhereDense.exists_mem_notMem {U : Set X} (hs : IsNowhereDense s) (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, x ∉ s :=
  let ⟨x, hxs, hxU⟩ := (interior_eq_empty_iff_dense_compl.1 hs).exists_mem_open hU hne
  ⟨x, hxU, fun h ↦ hxs (subset_closure h)⟩

namespace TauCeti

/-- A set is locally closed exactly when it is a difference of two open sets. -/
theorem isLocallyClosed_iff_exists_sdiff :
    IsLocallyClosed s ↔ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ s = U \ V := by
  constructor
  · rintro ⟨U, Z, hU, hZ, rfl⟩
    exact ⟨U, Zᶜ, hU, hZ.isOpen_compl, by rw [Set.sdiff_eq, compl_compl]⟩
  · rintro ⟨U, V, hU, hV, rfl⟩
    exact ⟨U, Vᶜ, hU, hV.isClosed_compl, Set.sdiff_eq _ _⟩

/-- **A locally compact subspace of a Hausdorff space is locally closed.** This is the converse of
`IsLocallyClosed.locallyCompactSpace`. -/
theorem isLocallyClosed_of_locallyCompactSpace [T2Space X] [LocallyCompactSpace s] :
    IsLocallyClosed s := by
  rw [isLocallyClosed_iff_isLocallyClosedAt]
  intro x hx
  rw [isLocallyClosedAt_iff_exists_inter_closure_subset]
  obtain ⟨K, hK, -, hKc⟩ := local_compact_nhds (x := (⟨x, hx⟩ : s)) (n := univ) Filter.univ_mem
  obtain ⟨V, hV, hVK⟩ := mem_nhds_subtype _ _ _ |>.1 hK
  refine ⟨interior V, interior_mem_nhds.2 hV, fun y hy ↦ ?_⟩
  have hKcl := (hKc.image continuous_subtypeVal).isClosed
  have h1 : interior V ∩ s ⊆ Subtype.val '' K := fun z ⟨hz, hzu⟩ ↦
    ⟨⟨z, hzu⟩, hVK (mem_preimage.2 (interior_subset hz)), rfl⟩
  obtain ⟨z, -, rfl⟩ := closure_minimal h1 hKcl (isOpen_interior.inter_closure hy)
  exact z.property

/-- **Finite covers by locally closed sets.** If a nonempty space is the union of finitely many
locally closed sets, one of them has nonempty interior. -/
theorem nonempty_interior_of_iUnion_of_isLocallyClosed [Nonempty X] [Finite ι] {f : ι → Set X}
    (hf : ∀ i, IsLocallyClosed (f i)) (hU : ⋃ i, f i = univ) :
    ∃ i, (interior (f i)).Nonempty := by
  by_contra! h
  have hnd : IsNowhereDense (⋃ i, f i) :=
    IsNowhereDense.iUnion fun i ↦ (hf i).isNowhereDense_iff.2 (h i)
  rw [hU, IsNowhereDense, closure_univ, interior_univ] at hnd
  exact univ_nonempty.ne_empty hnd

end TauCeti

/-- **An embedding of a locally compact space into a Hausdorff space has locally closed range.**
The range is homeomorphic to the source, hence locally compact
(`TauCeti.isLocallyClosed_of_locallyCompactSpace`). -/
theorem Topology.IsEmbedding.isLocallyClosed_range {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [T2Space X] {f : Y → X} (hf : IsEmbedding f) :
    IsLocallyClosed (range f) :=
  have : LocallyCompactSpace (range f) := hf.toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  TauCeti.isLocallyClosed_of_locallyCompactSpace
