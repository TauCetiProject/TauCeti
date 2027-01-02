/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Preimages of a subset under a local homeomorphism

Let `φ` be an open partial homeomorphism from `X` to `Y` and `S` a subset of `Y`, for instance a
slice of a product or a subspace of a normed space. The preimage `φ⁻¹(S)` is straightened by `φ`:
the restriction of `φ⁻¹` to the part of `S` in the target of `φ` parametrizes it.

## Main results

* `OpenPartialHomeomorph.isEmbedding_symm_comp_val_comp_val`: the restriction of `φ⁻¹` to a subset
  of `S` in the target of `φ` is a topological embedding.
* `OpenPartialHomeomorph.exists_isOpen_range_symm_comp_val_comp_val_eq`: on a relatively open subset
  of `S`, its range is `φ⁻¹(S)` intersected with an open set.
* `OpenPartialHomeomorph.exists_range_symm_comp_val_comp_val_eq`: if a set `T` is `φ⁻¹(S)` in the
  source of `φ`, this range is `T` near the image of any point of the subset.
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

/-- On a relatively open subset `U` of a set `S` in the target of `φ`, the range of the restriction
of `φ⁻¹` is the intersection of `φ⁻¹(S)` with an open set. -/
theorem exists_isOpen_range_symm_comp_val_comp_val_eq {U : Set S} (hUo : IsOpen U)
    (hU : ∀ y ∈ U, (y : Y) ∈ φ.target) : ∃ N : Set X, IsOpen N ∧
      range (φ.symm ∘ Subtype.val ∘ (Subtype.val : U → S)) = N ∩ φ ⁻¹' S := by
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hUo
  refine ⟨φ.source ∩ φ ⁻¹' O, φ.isOpen_inter_preimage hO, ?_⟩
  have hSO : S ∩ O ⊆ φ.target := fun y hy ↦ hU ⟨y, hy.1⟩ hy.2
  rw [range_comp, range_comp, Subtype.range_val, Subtype.image_preimage_coe,
    φ.symm_image_eq_source_inter_preimage hSO, preimage_inter, inter_comm (φ ⁻¹' S), inter_assoc]

/-- Let `T` be a set which is `φ⁻¹(S)` in the source of `φ`. On a relatively open subset `U` of `S`
in the target of `φ`, the range of the restriction of `φ⁻¹` is `T` near `φ⁻¹(y)`, for any `y ∈ U`:
it is the intersection of `T` with a neighbourhood of `φ⁻¹(y)`. -/
theorem exists_range_symm_comp_val_comp_val_eq {T : Set X} (hT : ∀ a ∈ φ.source, a ∈ T ↔ φ a ∈ S)
    {U : Set S} (hUo : IsOpen U) (hU : ∀ y ∈ U, (y : Y) ∈ φ.target) {y : S} (hy : y ∈ U) :
    ∃ N ∈ 𝓝 (φ.symm y), range (φ.symm ∘ Subtype.val ∘ (Subtype.val : U → S)) = N ∩ T := by
  obtain ⟨N, hN, hrange⟩ := φ.exists_isOpen_range_symm_comp_val_comp_val_eq hUo hU
  have hyN : φ.symm y ∈ range (φ.symm ∘ Subtype.val ∘ (Subtype.val : U → S)) := ⟨⟨y, hy⟩, rfl⟩
  refine ⟨N ∩ φ.source, Filter.inter_mem (hN.mem_nhds (hrange.le hyN).1)
    (φ.open_source.mem_nhds (φ.map_target (hU y hy))), ?_⟩
  ext a
  refine ⟨?_, fun ⟨⟨haN, ha⟩, haT⟩ ↦ hrange ▸ ⟨haN, (hT a ha).1 haT⟩⟩
  rintro ⟨z, rfl⟩
  have hz := φ.map_target (hU z z.property)
  have h := hrange.le ⟨z, rfl⟩
  exact ⟨⟨h.1, hz⟩, (hT _ hz).2 h.2⟩

end OpenPartialHomeomorph
