/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import TauCeti.RingTheory.Huber.Completion.Basic
public import TauCeti.RingTheory.Huber.Pair.Category

/-!
# Completion of Huber pairs as a reflector

The complete Hausdorff Huber pairs form a reflective full subcategory of `TauCeti.HuberPairCat`:
the completion `(Â, Â⁺)` of `TauCeti.Huber.Pair.completion` is left adjoint to the inclusion, with
unit the completion map `TauCeti.Huber.Pair.completionHom`. The adjunction packages the
universal property of the completion, `TauCeti.Huber.Pair.Hom.extension`,
`TauCeti.Huber.Pair.Hom.extension_comp_completionHom` and `TauCeti.Huber.Pair.Hom.ext_completion`.

## Main definitions

* `TauCeti.CompleteSeparatedHuberPairCat`: the full subcategory of complete Hausdorff Huber pairs,
  with object constructor `CompleteSeparatedHuberPairCat.of`.
* `TauCeti.HuberPairCat.completion`: the completion functor into it.
* `TauCeti.HuberPairCat.completionAdjunction`: completion is left adjoint to the inclusion, and
  the inclusion is `Reflective`.
-/

public section

open CategoryTheory UniformSpace

universe u

namespace TauCeti

open Huber

/-- The full subcategory of complete Hausdorff Huber pairs. -/
abbrev CompleteSeparatedHuberPairCat : Type (u + 1) :=
  HuberPairCat.isCompleteSeparated.{u}.FullSubcategory

/-- A Huber pair on a complete Hausdorff uniform Huber ring, as a complete Hausdorff Huber pair. -/
abbrev CompleteSeparatedHuberPairCat.of {D : Type u} [CommRing D] [UniformSpace D]
    [IsUniformAddGroup D] [IsTopologicalRing D] [IsHuberRing D] [CompleteSpace D] [T0Space D]
    (V : Pair D) : CompleteSeparatedHuberPairCat.{u} :=
  ⟨HuberPairCat.of V, (TopCommRingCat.isCompleteSeparated_iff _).mpr
    (TopCommRingCat.isCompleteSeparated_of_completeSpace_of_t0Space D)⟩

namespace HuberPairCat

/-- The ring of a complete Hausdorff Huber pair is complete for the group uniformity. -/
scoped instance completeSpace_completeSeparated (Y : CompleteSeparatedHuberPairCat.{u}) :
    CompleteSpace Y.obj :=
  completeSpace_of_isCompleteSeparated Y.property

/-- The ring of a complete Hausdorff Huber pair is separated. -/
scoped instance t0Space_completeSeparated (Y : CompleteSeparatedHuberPairCat.{u}) : T0Space Y.obj :=
  t0Space_of_isCompleteSeparated Y.property

/-- The completion `(Â, Â⁺)` of a Huber pair, as a complete Hausdorff Huber pair. -/
noncomputable abbrev completionObj (X : HuberPairCat.{u}) : CompleteSeparatedHuberPairCat.{u} :=
  CompleteSeparatedHuberPairCat.of X.pair.completion

/-- The completion map `(A, A⁺) → (Â, Â⁺)` as a categorical morphism. -/
noncomputable def toCompletion (X : HuberPairCat.{u}) : X ⟶ (completionObj X).obj :=
  ConcreteCategory.ofHom (C := HuberPairCat) X.pair.completionHom

/-- The underlying morphism of `toCompletion` is `TauCeti.Huber.Pair.completionHom`. -/
@[simp]
theorem hom_toCompletion (X : HuberPairCat.{u}) : (toCompletion X).hom = X.pair.completionHom :=
  ConcreteCategory.hom_ofHom _

/-- The universal property of the completion: morphisms from `(Â, Â⁺)` into a complete Hausdorff
Huber pair are morphisms from `(A, A⁺)`, by restriction along `toCompletion`, with inverse
`TauCeti.Huber.Pair.Hom.extension`. -/
noncomputable def completionHomEquiv (X : HuberPairCat.{u})
    (Y : CompleteSeparatedHuberPairCat.{u}) :
    (completionObj X ⟶ Y) ≃ (X ⟶ Y.obj) where
  toFun g := toCompletion X ≫ g.hom
  invFun h := ObjectProperty.homMk (ConcreteCategory.ofHom (C := HuberPairCat) h.hom.extension)
  left_inv g := ObjectProperty.hom_ext _ <| ConcreteCategory.ext <| Pair.Hom.ext_completion <| by
    simp
  right_inv h := ConcreteCategory.ext <| by simp

/-- `completionHomEquiv` is restriction along the completion map. -/
@[simp]
theorem completionHomEquiv_apply (X : HuberPairCat.{u}) (Y : CompleteSeparatedHuberPairCat.{u})
    (g : completionObj X ⟶ Y) : completionHomEquiv X Y g = toCompletion X ≫ g.hom :=
  (rfl)

/-- The inverse of `completionHomEquiv` is `TauCeti.Huber.Pair.Hom.extension`. -/
@[simp]
theorem hom_hom_completionHomEquiv_symm_apply (X : HuberPairCat.{u})
    (Y : CompleteSeparatedHuberPairCat.{u})
    (h : X ⟶ Y.obj) : ((completionHomEquiv X Y).symm h).hom.hom = h.hom.extension :=
  ConcreteCategory.hom_ofHom _

/-- **Completion as a functor** into complete Hausdorff Huber pairs: the left adjoint of the
inclusion, whose action on morphisms extends `toCompletion` composed with the morphism. -/
-- Exposed so that `completion.obj X` is `completionObj X` in public statements:
-- `completionAdjunction_homEquiv` does not typecheck otherwise.
@[expose] noncomputable def completion : HuberPairCat.{u} ⥤ CompleteSeparatedHuberPairCat.{u} :=
  Adjunction.leftAdjointOfEquiv (G := isCompleteSeparated.ι) completionHomEquiv
    fun _ _ _ _ _ ↦ by simp

/-- **Completion is left adjoint to the inclusion of complete Hausdorff Huber pairs**, with hom
bijection `completionHomEquiv`. -/
noncomputable def completionAdjunction : completion.{u} ⊣ isCompleteSeparated.{u}.ι :=
  Adjunction.adjunctionOfEquivLeft _ _

/-- The complete Hausdorff Huber pairs form a reflective subcategory, with reflector
`completion`. -/
noncomputable instance : Reflective isCompleteSeparated.{u}.ι where
  L := completion
  adj := completionAdjunction

/-- `completion` sends a Huber pair to `completionObj`. -/
@[simp]
theorem completion_obj (X : HuberPairCat.{u}) : completion.obj X = completionObj X :=
  (rfl)

/-- The hom bijection of `completionAdjunction` is `completionHomEquiv`. -/
@[simp]
theorem completionAdjunction_homEquiv (X : HuberPairCat.{u})
    (Y : CompleteSeparatedHuberPairCat.{u}) :
    completionAdjunction.homEquiv X Y = completionHomEquiv X Y := by
  unfold completionAdjunction Adjunction.adjunctionOfEquivLeft
  exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) Y

/-- The unit of `completionAdjunction` is the completion map. -/
@[simp]
theorem completionAdjunction_unit_app (X : HuberPairCat.{u}) :
    completionAdjunction.unit.app X = toCompletion X := by
  rw [← completionAdjunction.homEquiv_id, completionAdjunction_homEquiv]
  -- `completion.obj X` is `completionObj X` (`completion_obj`), so this is `toCompletion X ≫ 𝟙 _`.
  exact Category.comp_id (toCompletion X)

/-- `completion` sends `φ` to the morphism corresponding to `φ` followed by the completion map,
that is, to the extension of `φ ≫ toCompletion Y` (`hom_hom_completionHomEquiv_symm_apply`). -/
@[simp]
theorem completion_map {X Y : HuberPairCat.{u}} (φ : X ⟶ Y) :
    completion.map φ = (completionHomEquiv X (completion.obj Y)).symm (φ ≫ toCompletion Y) := by
  unfold completion
  rw [Adjunction.leftAdjointOfEquiv_map, completionHomEquiv_apply,
    ObjectProperty.FullSubcategory.id_hom, Category.comp_id]
  -- The remaining difference is the target object, `(leftAdjointOfEquiv _ _).obj Y` against
  -- `completionObj Y`, equal by `Adjunction.leftAdjointOfEquiv_obj`, which is `rfl`.
  rfl

end HuberPairCat

end TauCeti
