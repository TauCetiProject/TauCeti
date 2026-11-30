/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Restricting open partial homeomorphisms to preserved subsets

An open partial homeomorphism that detects membership in a source set from its target set
restricts to a homeomorphism onto any chosen part of the target set within its target.
-/

public section

open Set

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (e : OpenPartialHomeomorph X Y) {P : Set X} {Q T : Set Y}

/-- The inverse detects membership in the corresponding source set wherever the forward map
detects membership in the target set. -/
theorem symm_mem_iff_of_image_mem_iff
    (hSide : ∀ x ∈ e.source, e x ∈ Q ↔ x ∈ P) {y : Y} (hy : y ∈ e.target) :
    e.symm y ∈ P ↔ y ∈ Q := by
  simpa only [e.right_inv hy] using (hSide (e.symm y) (e.map_target hy)).symm

/-- Restrict an open partial homeomorphism preserving membership in corresponding sets to the
part of the prescribed target lying in the target set. -/
def homeomorphOnPreservedSubset (hT : T ⊆ e.target)
    (hSide : ∀ x ∈ e.source, e x ∈ Q ↔ x ∈ P) :
    {x : X // x ∈ e.source ∧ e x ∈ T ∧ x ∈ P} ≃ₜ {y : Y // y ∈ T ∧ y ∈ Q} :=
  e.homeomorphOfImageSubsetSource
    (s := {x | x ∈ e.source ∧ e x ∈ T ∧ x ∈ P}) (t := {y | y ∈ T ∧ y ∈ Q})
    (fun _ hx => hx.1) (by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxT, hxP⟩, rfl⟩
      exact ⟨hxT, (hSide x hx).2 hxP⟩
    · intro hy
      have hy' := hT hy.1
      refine ⟨e.symm y, ⟨e.map_target hy', ?_, (e.symm_mem_iff_of_image_mem_iff hSide hy').2 hy.2⟩,
        e.right_inv hy'⟩
      rw [e.right_inv hy']
      exact hy.1)

/-- The restricted homeomorphism acts by the original forward map. -/
@[simp]
theorem homeomorphOnPreservedSubset_apply_coe (hT : T ⊆ e.target)
    (hSide : ∀ x ∈ e.source, e x ∈ Q ↔ x ∈ P)
    (x : {x : X // x ∈ e.source ∧ e x ∈ T ∧ x ∈ P}) :
    (e.homeomorphOnPreservedSubset hT hSide x : Y) = e x := by
  unfold homeomorphOnPreservedSubset
  rfl

/-- The inverse restricted homeomorphism acts by the original inverse map. -/
@[simp]
theorem homeomorphOnPreservedSubset_symm_apply_coe (hT : T ⊆ e.target)
    (hSide : ∀ x ∈ e.source, e x ∈ Q ↔ x ∈ P)
    (y : {y : Y // y ∈ T ∧ y ∈ Q}) :
    ((e.homeomorphOnPreservedSubset hT hSide).symm y : X) = e.symm y := by
  unfold homeomorphOnPreservedSubset
  rfl

end OpenPartialHomeomorph
