/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Homeomorphisms onto the range and onto images of an embedding

An embedding `f : X → Y` is a homeomorphism `Topology.IsEmbedding.toHomeomorph` onto its range.
Applying `f` to the inverse of this homeomorphism at a point of the range returns that point
(`Topology.IsEmbedding.apply_toHomeomorph_symm`), complementing Mathlib's
`Topology.IsEmbedding.toHomeomorph_symm_apply`, which evaluates the inverse at points `f x`.

For a set `s`, the homeomorphism `Topology.IsEmbedding.homeomorphImage` from `s` onto `f '' s`
sends `x` to `f x` (`Topology.IsEmbedding.homeomorphImage_apply_coe`), as Mathlib's
`Topology.IsEmbedding.homeomorphOfSubsetRange_apply_coe` does for preimages.

A homeomorphism of the target of an embedding `f` that maps the range of `f` onto itself is, along
`f`, a homeomorphism of the source (`Topology.IsEmbedding.exists_homeomorph_semiconj`).

Through these homeomorphisms onto images, a homeomorphism from an open subset of a space onto a set
`A` restricts, over an open set `O`, to one from an open subset of the same space onto `A ∩ O`
(`TauCeti.exists_homeomorph_inter_of_isOpen`).
-/

public section

namespace Topology.IsEmbedding

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An embedding `f` undoes the inverse of its homeomorphism onto its range. -/
theorem apply_toHomeomorph_symm {f : X → Y} (hf : IsEmbedding f) (y : Set.range f) :
    f (hf.toHomeomorph.symm y) = y :=
  Equiv.apply_ofInjective_symm hf.injective y

/-- The homeomorphism of a set onto its image under an embedding `f` applies `f`. -/
@[simp]
theorem homeomorphImage_apply_coe {f : X → Y} (hf : IsEmbedding f) (s : Set X) (x : s) :
    (hf.homeomorphImage s x : Y) = f x :=
  rfl

/-- A homeomorphism `F` of the target of an embedding `f` that maps the range of `f` onto itself
restricts to the source: there is a homeomorphism `G` of the source with `f ∘ G = F ∘ f`. -/
theorem exists_homeomorph_semiconj {f : X → Y} (hf : IsEmbedding f) (F : Y ≃ₜ Y)
    (hF : ∀ y, F y ∈ Set.range f ↔ y ∈ Set.range f) :
    ∃ G : X ≃ₜ X, Function.Semiconj f G F :=
  ⟨hf.toHomeomorph.trans ((F.subtype fun y ↦ (hF y).symm).trans hf.toHomeomorph.symm),
    fun _ ↦ hf.apply_toHomeomorph_symm _⟩

end Topology.IsEmbedding

namespace TauCeti

open Topology

/-- A homeomorphism from an open subset `V` of a space `T` onto a set `A` restricts, over an open
set `O`, to one from an open subset of `T` onto `A ∩ O`. -/
theorem exists_homeomorph_inter_of_isOpen {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {A O : Set X} (hO : IsOpen O) {V : Set T} (hV : IsOpen V) (e : V ≃ₜ A) :
    ∃ V' : Set T, IsOpen V' ∧ Nonempty (V' ≃ₜ (A ∩ O : Set X)) := by
  set W : Set V := e ⁻¹' ((↑) ⁻¹' O)
  exact ⟨(↑) '' W,
    hV.isOpenMap_subtypeVal _ (hO.preimage (continuous_subtypeVal.comp e.continuous)),
    ⟨(IsEmbedding.subtypeVal.homeomorphImage W).symm.trans ((e.image W).trans
      ((Homeomorph.setCongr (e.image_preimage _)).trans
        ((IsEmbedding.subtypeVal.homeomorphImage _).trans
          (Homeomorph.setCongr (Subtype.image_preimage_coe A O)))))⟩⟩

end TauCeti
