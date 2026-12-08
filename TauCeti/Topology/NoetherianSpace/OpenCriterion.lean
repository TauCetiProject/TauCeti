/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.NoetherianSpace

/-!
# Testing openness on irreducible closed subsets

In a Noetherian space a subset is open if its intersection with every irreducible closed
subset it meets contains a nonempty relatively open subset. This allows openness of the
regular locus of a spectrum to be tested near generic points.

See the Stacks Project, Lemma 5.16.5 (Tag 0541).
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

/-- A subset of a Noetherian space is open if and only if every irreducible closed subset
that meets it contains a nonempty relatively open subset lying in it. -/
@[stacks 0541]
theorem isOpen_iff_nonempty_open_inter_of_isIrreducible {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] {s : Set X} :
    IsOpen s ↔ ∀ Z : Set X, IsClosed Z → IsIrreducible Z → (Z ∩ s).Nonempty →
      ∃ U : Set X, IsOpen U ∧ (Z ∩ U).Nonempty ∧ Z ∩ U ⊆ s := by
  refine ⟨fun hs _ _ _ hne ↦ ⟨s, hs, hne, inter_subset_right⟩, fun h ↦ ?_⟩
  rw [← isClosed_compl_iff, ← closure_subset_iff_isClosed]
  intro x hx
  by_contra hxs
  let C := closure sᶜ
  let xC : C := ⟨x, hx⟩
  let D := irreducibleComponent xC
  have hD : D ∈ irreducibleComponents C := irreducibleComponent_mem_irreducibleComponents xC
  let Z : Set X := Subtype.val '' D
  obtain ⟨U, hU, hZU, hsub⟩ := h Z
    (isClosed_closure.isClosedMap_subtypeVal _ (isClosed_of_mem_irreducibleComponents _ hD))
    (hD.1.image _ continuous_subtypeVal.continuousOn)
    ⟨x, ⟨xC, mem_irreducibleComponent, rfl⟩, by simpa using hxs⟩
  -- A nonempty open subset of the closure is supported on this component.
  obtain ⟨W, hW, hWne, hWD⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent D hD
  have hDU : (D ∩ Subtype.val ⁻¹' U).Nonempty := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hyU⟩ := hZU
    exact ⟨y, hy, hyU⟩
  obtain ⟨V, hV, hVW⟩ := IsInducing.subtypeVal.isOpen_iff.mp hW
  have hCVU : (C ∩ (V ∩ U)).Nonempty := by
    obtain ⟨y, -, hyW, hyU⟩ := hD.1.2 W (Subtype.val ⁻¹' U) hW
      (hU.preimage continuous_subtypeVal) (hWne.mono (subset_inter hWD subset_rfl)) hDU
    have hyV : y ∈ Subtype.val ⁻¹' V := hVW.symm ▸ hyW
    exact ⟨y.val, y.property, mem_preimage.mp hyV, hyU⟩
  obtain ⟨y, hys, hyV, hyU⟩ := (closure_inter_open_nonempty_iff (hV.inter hU)).mp hCVU
  exact hys (hsub ⟨⟨⟨y, subset_closure hys⟩, hWD (hVW ▸ hyV), rfl⟩, hyU⟩)

end TauCeti
