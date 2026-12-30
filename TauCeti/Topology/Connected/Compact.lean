/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic

/-!
# Compact sets that are not preconnected

In an R₁ space, for instance in a Hausdorff space, a compact set that is not preconnected is covered
by two disjoint open sets, each meeting it
(`IsCompact.exists_isOpen_disjoint_of_not_isPreconnected`). For closed sets in normal spaces this is
`IsClosed.exists_isOpen_disjoint_of_not_isPreconnected`.
-/

public section

open Set

/-- In an R₁ space a compact set that is not preconnected admits a cover by two disjoint open sets,
each meeting it. -/
theorem IsCompact.exists_isOpen_disjoint_of_not_isPreconnected {X : Type*} [TopologicalSpace X]
    [R1Space X] {s : Set X} (hs : IsCompact s) (h : ¬ IsPreconnected s) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ s ⊆ U ∪ V ∧
      (s ∩ U).Nonempty ∧ (s ∩ V).Nonempty := by
  simp only [IsPreconnected, not_forall, exists_prop] at h
  obtain ⟨u, v, hu, hv, huv, ⟨x, hxs, hxu⟩, ⟨y, hys, hyv⟩, hsuv⟩ := h
  -- the disjoint compact sets `s \ u` and `s \ v` have disjoint neighbourhoods
  have hcl : closure (s \ v) ⊆ u :=
    (hs.diff hv).closure_subset_of_isOpen hu (sdiff_subset_iff.2 (union_comm u v ▸ huv))
  obtain ⟨U, V, hU, hV, hsU, hsV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact_isClosed
    (hs.diff hu) (hs.diff hv).closure isClosed_closure (disjoint_sdiff_left.mono_right hcl)
  have hsV' : s \ v ⊆ V := subset_closure.trans hsV
  refine ⟨U, V, hU, hV, hUV, fun z hz ↦ ?_, ⟨y, hys, hsU ⟨hys, fun hyu ↦ ?_⟩⟩,
    ⟨x, hxs, hsV' ⟨hxs, fun hxv ↦ ?_⟩⟩⟩
  · by_cases hzu : z ∈ u
    · exact .inr (hsV' ⟨hz, fun hzv ↦ hsuv ⟨z, hz, hzu, hzv⟩⟩)
    · exact .inl (hsU ⟨hz, hzu⟩)
  · exact hsuv ⟨y, hys, hyu, hyv⟩
  · exact hsuv ⟨x, hxs, hxu, hxv⟩
