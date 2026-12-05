/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.KSheaf

/-!
# Basic facts about K-presheaves

This file collects general facts about Mathlib's K-presheaves (`TopCat.KPresheaf`) with values in
an arbitrary category.

## Main results

* `TopCat.KPresheaf.commSq_map`: the restriction maps of a K-presheaf along a bicartesian square
  of compact sets form a commutative square.
* `TopCat.KPresheaf.mono_coe_functor_op_comp_map`: the diagram of `coconeOfCompacts K` sends a
  morphism between compact neighbourhoods of `K` to the corresponding restriction map.
* `TopCat.KPresheaf.map_opHomOfLE_comp_map_opHomOfLE` and `TopCat.KPresheaf.map_opHomOfLE_refl`:
  restriction maps compose, and restriction to the same compact set is the identity.
-/

public section

open CategoryTheory Opposite TopologicalSpace

namespace TopCat.KPresheaf

variable {X : TopCat} {A : Type*} [Category* A] (F : KPresheaf A X)

/-- The diagram `(Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ F` of the cocone
`F.coconeOfCompacts K`
sends a morphism `f : L ⟶ M` between compact neighbourhoods of `K` (so `M ⊆ L`) to the restriction
map `F.map (opHomOfLE _)` from `L` to `M`. -/
theorem mono_coe_functor_op_comp_map {K : Compacts X} {L M : (K.compactNhds)ᵒᵖ} (f : L ⟶ M) :
    ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ F).map f =
      F.map (opHomOfLE (show M.unop.val ≤ L.unop.val from leOfHom f.unop)) :=
  rfl

/-- Restriction along `L ≤ K` followed by restriction along `M ≤ L` is restriction along `M ≤ K`. -/
@[reassoc, elementwise]
theorem map_opHomOfLE_comp_map_opHomOfLE {K L M : Compacts X} (h : L ≤ K) (h' : M ≤ L) :
    F.map (opHomOfLE h) ≫ F.map (opHomOfLE h') = F.map (opHomOfLE (h'.trans h)) := by
  rw [← F.map_comp, Subsingleton.elim (opHomOfLE h ≫ opHomOfLE h') _]

/-- Restriction along `K ≤ K` is the identity. -/
@[elementwise]
theorem map_opHomOfLE_refl (K : Compacts X) : F.map (opHomOfLE (le_refl K)) = 𝟙 _ := by
  rw [Subsingleton.elim (opHomOfLE (le_refl K)) (𝟙 (op K)), F.map_id]

variable [T2Space X]

/-- The restriction maps of a K-presheaf along a bicartesian square `K₁ = K₂ ⊓ K₃`,
`K₄ = K₂ ⊔ K₃` of compact sets form a commutative square. -/
theorem commSq_map {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄) :
    CommSq (F.map (opHomOfLE h.le₂₄)) (F.map (opHomOfLE h.le₃₄)) (F.map (opHomOfLE h.le₁₂))
      (F.map (opHomOfLE h.le₁₃)) :=
  ⟨by simp only [← F.map_comp]; rfl⟩

end TopCat.KPresheaf
