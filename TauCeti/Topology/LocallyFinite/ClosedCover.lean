/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyFinite

/-!
# Closed sets detected by a locally finite closed cover

A set containing or missing each member of such a cover is closed. For instance, this
applies to the nonvanishing locus of a section that vanishes everywhere or nowhere on
each member of the cover.
-/

public section

/-- A set containing or missing each member of a locally finite closed cover is closed. -/
theorem LocallyFinite.isClosed_of_forall_subset_or_disjoint {X ι : Type*} [TopologicalSpace X]
    {Z : ι → Set X} (hl : LocallyFinite Z) (hc : ∀ i, IsClosed (Z i))
    (hcov : ⋃ i, Z i = Set.univ) {U : Set X} (h : ∀ i, Z i ⊆ U ∨ Disjoint (Z i) U) :
    IsClosed U := by
  have he : (⋃ i, Z i ∩ U) = U := by rw [← Set.iUnion_inter, hcov, Set.univ_inter]
  rw [← he]
  refine (hl.subset fun _ ↦ Set.inter_subset_left).isClosed_iUnion fun i ↦ ?_
  rcases h i with hi | hi
  · rw [Set.inter_eq_left.mpr hi]
    exact hc i
  · rw [Set.disjoint_iff_inter_eq_empty.mp hi]
    exact isClosed_empty
