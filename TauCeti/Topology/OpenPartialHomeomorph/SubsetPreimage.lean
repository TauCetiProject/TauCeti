/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Preimages of a subset under a local homeomorphism

Let `φ` be an open partial homeomorphism from `X` to `Y` and `S` a subset of `Y`, for instance a
slice of a product or a subspace of a normed space. The preimage `φ⁻¹(S)` is straightened by `φ`:
the restriction of `φ⁻¹` to the part of `S` in the target of `φ` parametrizes it. The same holds for
every subset `T` of `X` that agrees with `φ⁻¹(S)` on the source of `φ`
(`OpenPartialHomeomorph.IsImage`).

## Main results

* `OpenPartialHomeomorph.isEmbedding_symm_comp_val_comp_val`: the restriction of `φ⁻¹` to a subset
  of `S` in the target of `φ` is a topological embedding.
* `OpenPartialHomeomorph.IsImage.exists_isOpen_range_symm_comp_val_comp_val_eq`: on a relatively
  open subset of `S`, its range is `T` intersected with an open set, for every `T` that agrees with
  `φ⁻¹(S)` on the source of `φ`.
-/

public section

open Set Topology

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : OpenPartialHomeomorph X Y)
  {S : Set Y}

/-- The restriction of `φ⁻¹` to a subset `U` of a set `S` in the target of `φ` is a topological
embedding. -/
theorem isEmbedding_symm_comp_val_comp_val {U : Set S} (hU : ∀ y ∈ U, (y : Y) ∈ φ.target) :
    IsEmbedding (φ.symm ∘ Subtype.val ∘ (Subtype.val : U → S)) :=
  φ.symm.isEmbedding_restrict.comp
    ((IsEmbedding.subtypeVal.comp .subtypeVal).codRestrict φ.target fun y ↦ hU y y.property)

/-- Let `T` be a set that `φ` straightens onto `S` on its source, for instance `φ⁻¹(S)`. On a
relatively open subset `U` of `S` in the target of `φ`, the range of the restriction of `φ⁻¹` is the
intersection of `T` with an open set. -/
theorem IsImage.exists_isOpen_range_symm_comp_val_comp_val_eq {φ : OpenPartialHomeomorph X Y}
    {T : Set X} (hT : φ.IsImage T S) {U : Set S} (hUo : IsOpen U)
    (hU : ∀ y ∈ U, (y : Y) ∈ φ.target) : ∃ N : Set X, IsOpen N ∧
      range (φ.symm ∘ Subtype.val ∘ (Subtype.val : U → S)) = N ∩ T := by
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hUo
  refine ⟨φ.source ∩ φ ⁻¹' O, φ.isOpen_inter_preimage hO, ?_⟩
  have hSO : S ∩ O ⊆ φ.target := fun y hy ↦ hU ⟨y, hy.1⟩ hy.2
  rw [range_comp, range_comp, Subtype.range_val, Subtype.image_preimage_coe,
    φ.symm_image_eq_source_inter_preimage hSO]
  ext a
  simp only [mem_inter_iff, mem_preimage]
  exact ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, (hT h.1).1 h.2.1⟩, fun h ↦ ⟨h.1.1, (hT h.1.1).2 h.2, h.1.2⟩⟩

end OpenPartialHomeomorph
