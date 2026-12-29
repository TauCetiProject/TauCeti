/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.FiniteProjective.Equivalence

/-!
# Base change of patching data

Let `R → R₁, R₂ → L` and `A → A₁, A₂ → M` be two squares of commutative rings, with a map from the
first square to the second. A patching datum `D` over the first square extends piecewise to a
patching datum over the second one. This file proves that patching commutes with this base change:
over an exact second square, the sections of the extended datum are the scalar extension to `A` of
the sections of `D`, if the comparison morphism of `D` is an isomorphism and the patching diagonal
of this scalar extension is injective. This holds for finite projective data over an exact first
square, under the surjectivity and covering hypotheses of `TauCeti.ExactSquare.projective_sections`.

## Main definitions

* `TauCeti.PatchingData.baseChange`: the extension of a patching datum to the second square.
* `TauCeti.PatchingData.baseChangeMap`, `TauCeti.PatchingData.baseChangeFunctor`: the base change
  of a morphism, and base change as a functor.
* `TauCeti.PatchingData.baseChangeCanIso`: the base change of the canonical datum of an `R`-module
  `N` is the canonical datum of `A ⊗[R] N`.
* `TauCeti.PatchingData.sectionsBaseChange`: the map `A ⊗[R] sections D → sections (D ⊗ A)`.

## Main results

* `TauCeti.ExactSquare.bijective_sectionsBaseChange_of_isIso_compareHom`: this map is bijective if
  the comparison morphism of `D` is an isomorphism and the patching diagonal of `A ⊗[R] sections D`
  is injective.
* `TauCeti.ExactSquare.bijective_sectionsBaseChange`: this map is bijective for a finite
  projective datum `D`.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 1.3.7 and Lemmas 1.3.8–1.3.9 ([arXiv:1301.0792](https://arxiv.org/abs/1301.0792)).
-/

public section

universe u

open CategoryTheory TensorProduct

namespace TauCeti

namespace PatchingData

open TensorProduct.AlgebraTensorModule (cancelBaseChange lTensor_comp_cancelBaseChange)

variable {R R₁ R₂ L : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]
  (A A₁ A₂ M : Type u) [CommRing A] [CommRing A₁] [CommRing A₂] [CommRing M]
  [Algebra A A₁] [Algebra A A₂] [Algebra A₁ M] [Algebra A₂ M]
  [Algebra R₁ A₁] [Algebra R₂ A₂] [Algebra L M] [Algebra R₁ M] [Algebra R₂ M]
  [IsScalarTower R₁ A₁ M] [IsScalarTower R₁ L M] [IsScalarTower R₂ A₂ M] [IsScalarTower R₂ L M]

/-- The base change of a patching datum `D` along a map of squares: the two pieces are
`A₁ ⊗[R₁] D.left` and `A₂ ⊗[R₂] D.right`, and they are identified over `M` through the
identification of `D` over `L`. -/
-- An `abbrev` like `PatchingData.can`: elements of the two pieces are pure tensors and their sums.
noncomputable abbrev baseChange (D : PatchingData R R₁ R₂ L) : PatchingData A A₁ A₂ M where
  left := A₁ ⊗[R₁] D.left
  right := A₂ ⊗[R₂] D.right
  transition := (cancelBaseChange R₁ A₁ M M D.left).trans <|
    (cancelBaseChange R₁ L M M D.left).symm.trans <|
    (D.transition.baseChange L M _ _).trans <|
    (cancelBaseChange R₂ L M M D.right).trans (cancelBaseChange R₂ A₂ M M D.right).symm

/-- The identification over `M` of the base change, on pure tensors. -/
theorem baseChange_transition_tmul (D : PatchingData R R₁ R₂ L) (m : M) (a : A₁) (x : D.left) :
    (D.baseChange A A₁ A₂ M).transition (m ⊗ₜ (a ⊗ₜ x)) =
      (cancelBaseChange R₂ A₂ M M D.right).symm
        (cancelBaseChange R₂ L M M D.right ((a • m) ⊗ₜ D.transition (1 ⊗ₜ x))) := by
  simp [baseChange]

/-- The base change of a morphism of patching data along a map of squares: the scalar extensions
of its two components. -/
noncomputable def baseChangeMap {D E : PatchingData R R₁ R₂ L} (f : D ⟶ E) :
    D.baseChange A A₁ A₂ M ⟶ E.baseChange A A₁ A₂ M where
  left := (Hom.left f).baseChange A₁
  right := (Hom.right f).baseChange A₂
  comm y := by
    have natural (m : M) (z : L ⊗[R₂] D.right) :
        (cancelBaseChange R₂ A₂ M M E.right).symm
            (cancelBaseChange R₂ L M M E.right (m ⊗ₜ (Hom.right f).baseChange L z)) =
          ((Hom.right f).baseChange A₂).baseChange M
            ((cancelBaseChange R₂ A₂ M M D.right).symm
              (cancelBaseChange R₂ L M M D.right (m ⊗ₜ z))) := by
      rw [LinearMap.baseChange_baseChange]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      exact congrArg _ (LinearMap.congr_fun
        (lTensor_comp_cancelBaseChange R₂ L M (Hom.right f)).symm (m ⊗ₜ z))
    induction y using TensorProduct.inductionOn with
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, baseChange_transition_tmul, baseChange_transition_tmul,
        Hom.comm f x]
      exact natural _ _
    | add y z hy hz => simp only [map_add, tmul_add, hy, hz]

/-- The map over `A₁` of the base change of a morphism. -/
@[simp]
theorem baseChangeMap_left {D E : PatchingData R R₁ R₂ L} (f : D ⟶ E) :
    Hom.left (baseChangeMap A A₁ A₂ M f) = (Hom.left f).baseChange A₁ :=
  (rfl)

/-- The map over `A₂` of the base change of a morphism. -/
@[simp]
theorem baseChangeMap_right {D E : PatchingData R R₁ R₂ L} (f : D ⟶ E) :
    Hom.right (baseChangeMap A A₁ A₂ M f) = (Hom.right f).baseChange A₂ :=
  (rfl)

/-- Base change of patching data along a map of squares, as a functor. -/
-- Exposed so that its objects unfold to the base changes, as for `PatchingData.canFunctor`.
@[expose, simps]
noncomputable def baseChangeFunctor :
    PatchingData R R₁ R₂ L ⥤ PatchingData A A₁ A₂ M where
  obj D := D.baseChange A A₁ A₂ M
  map f := baseChangeMap A A₁ A₂ M f
  map_id D := by ext <;> simp
  map_comp f g := by ext <;> simp [LinearMap.baseChange_comp]

section Can

variable [Algebra R A] [Algebra R A₁] [Algebra R A₂] [IsScalarTower R R₁ A₁]
  [IsScalarTower R A A₁] [IsScalarTower R R₂ A₂] [IsScalarTower R A A₂]
  [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]
  [Algebra A M] [IsScalarTower A A₁ M] [IsScalarTower A A₂ M]
  (N : Type u) [AddCommGroup N] [Module R N]

/-- The base change of the canonical patching datum of an `R`-module `N` is the canonical patching
datum of `A ⊗[R] N`, by associativity of the tensor product. -/
noncomputable def baseChangeCanIso :
    (can R R₁ R₂ L N).baseChange A A₁ A₂ M ≅ can A A₁ A₂ M (A ⊗[R] N) :=
  let f : (can R R₁ R₂ L N).baseChange A A₁ A₂ M ⟶ can A A₁ A₂ M (A ⊗[R] N) :=
    { left := ((cancelBaseChange R R₁ A₁ A₁ N).trans
        (cancelBaseChange R A A₁ A₁ N).symm).toLinearMap
      right := ((cancelBaseChange R R₂ A₂ A₂ N).trans
        (cancelBaseChange R A A₂ A₂ N).symm).toLinearMap
      comm := fun y ↦ by
        induction y using TensorProduct.inductionOn with
        | tmul a z =>
          induction z using TensorProduct.inductionOn with
          | tmul r n => simp
          | add z w hz hw => simp only [tmul_add, map_add, hz, hw]
        | add y z hy hz => simp only [map_add, tmul_add, hy, hz] }
  haveI : IsIso f := isIso_of_bijective f
    ((cancelBaseChange R R₁ A₁ A₁ N).trans (cancelBaseChange R A A₁ A₁ N).symm).bijective
    ((cancelBaseChange R R₂ A₂ A₂ N).trans (cancelBaseChange R A A₂ A₂ N).symm).bijective
  asIso f

/-- The isomorphism of `baseChangeCanIso` over `A₁` is associativity of the tensor product. -/
@[simp]
theorem baseChangeCanIso_hom_left :
    Hom.left (baseChangeCanIso (R := R) (R₁ := R₁) (R₂ := R₂) (L := L) A A₁ A₂ M N).hom =
      ((cancelBaseChange R R₁ A₁ A₁ N).trans
        (cancelBaseChange R A A₁ A₁ N).symm).toLinearMap :=
  (rfl)

/-- The isomorphism of `baseChangeCanIso` over `A₂` is associativity of the tensor product. -/
@[simp]
theorem baseChangeCanIso_hom_right :
    Hom.right (baseChangeCanIso (R := R) (R₁ := R₁) (R₂ := R₂) (L := L) A A₁ A₂ M N).hom =
      ((cancelBaseChange R R₂ A₂ A₂ N).trans
        (cancelBaseChange R A A₂ A₂ N).symm).toLinearMap :=
  (rfl)

/-- The inverse of `baseChangeCanIso` over `A₁` is associativity of the tensor product, in the
direction from `A₁ ⊗[A] (A ⊗[R] N)` to `A₁ ⊗[R₁] (R₁ ⊗[R] N)`. -/
@[simp]
theorem baseChangeCanIso_inv_left :
    Hom.left (baseChangeCanIso (R := R) (R₁ := R₁) (R₂ := R₂) (L := L) A A₁ A₂ M N).inv =
      ((cancelBaseChange R A A₁ A₁ N).trans
        (cancelBaseChange R R₁ A₁ A₁ N).symm).toLinearMap := by
  have h := congrArg Hom.left
    (baseChangeCanIso (R := R) (R₁ := R₁) (R₂ := R₂) (L := L) A A₁ A₂ M N).hom_inv_id
  rw [comp_left, id_left, baseChangeCanIso_hom_left] at h
  rw [(LinearEquiv.eq_comp_toLinearMap_symm _ _).2 h, LinearMap.id_comp, LinearEquiv.trans_symm,
    LinearEquiv.symm_symm]

/-- The inverse of `baseChangeCanIso` over `A₂` is associativity of the tensor product, in the
direction from `A₂ ⊗[A] (A ⊗[R] N)` to `A₂ ⊗[R₂] (R₂ ⊗[R] N)`. -/
@[simp]
theorem baseChangeCanIso_inv_right :
    Hom.right (baseChangeCanIso (R := R) (R₁ := R₁) (R₂ := R₂) (L := L) A A₁ A₂ M N).inv =
      ((cancelBaseChange R A A₂ A₂ N).trans
        (cancelBaseChange R R₂ A₂ A₂ N).symm).toLinearMap := by
  have h := congrArg Hom.right
    (baseChangeCanIso (R := R) (R₁ := R₁) (R₂ := R₂) (L := L) A A₁ A₂ M N).hom_inv_id
  rw [comp_right, id_right, baseChangeCanIso_hom_right] at h
  rw [(LinearEquiv.eq_comp_toLinearMap_symm _ _).2 h, LinearMap.id_comp, LinearEquiv.trans_symm,
    LinearEquiv.symm_symm]

end Can

section Sections

variable [Algebra R A] [Algebra R A₁] [Algebra R A₂] [IsScalarTower R R₁ A₁]
  [IsScalarTower R A A₁] [IsScalarTower R R₂ A₂] [IsScalarTower R A A₂]
  [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]
  [Algebra A M] [IsScalarTower A A₁ M] [IsScalarTower A A₂ M]
  (D : PatchingData R R₁ R₂ L)

/-- The comparison map from the scalar extension of the sections of `D` to the sections of the
base change of `D`. -/
noncomputable def sectionsBaseChange :
    A ⊗[R] D.sections →ₗ[A] (D.baseChange A A₁ A₂ M).sections :=
  homEquiv (A ⊗[R] D.sections) (D.baseChange A A₁ A₂ M)
    ((baseChangeCanIso A A₁ A₂ M D.sections).inv ≫
      baseChangeMap A A₁ A₂ M D.compareHom)

/-- The comparison map is the canonical unit of `A ⊗[R] sections D`, followed by the map on
sections of the inverse of `baseChangeCanIso` and of the base change of the comparison morphism
`D.compareHom`. -/
theorem sectionsBaseChange_eq :
    sectionsBaseChange A A₁ A₂ M D =
      sectionsMap ((baseChangeCanIso (R := R) (R₁ := R₁) (R₂ := R₂) (L := L)
            A A₁ A₂ M D.sections).inv ≫ baseChangeMap A A₁ A₂ M D.compareHom) ∘ₗ
        canUnit A A₁ A₂ M (A ⊗[R] D.sections) := by
  have hunit : homEquiv _ _ (𝟙 (can A A₁ A₂ M (A ⊗[R] D.sections))) =
      canUnit A A₁ A₂ M (A ⊗[R] D.sections) := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    rw [homEquiv_apply_coe, coe_canUnit_apply, id_left, id_right, LinearMap.id_apply,
      LinearMap.id_apply]
  rw [sectionsBaseChange, ← hunit, ← homEquiv_comp, Category.id_comp]

/-- The comparison map sends `a ⊗ x` to the section `(a ⊗ x₁, a ⊗ x₂)`, where `x = (x₁, x₂)`. -/
@[simp]
theorem coe_sectionsBaseChange_tmul (a : A) (x : D.sections) :
    (sectionsBaseChange A A₁ A₂ M D (a ⊗ₜ x) :
        (A₁ ⊗[R₁] D.left) × (A₂ ⊗[R₂] D.right)) =
      (algebraMap A A₁ a ⊗ₜ x.val.1, algebraMap A A₂ a ⊗ₜ x.val.2) := by
  rw [sectionsBaseChange, homEquiv_apply_coe]
  simp [Algebra.algebraMap_eq_smul_one]

end Sections

end PatchingData

namespace ExactSquare

open PatchingData

variable {R R₁ R₂ L : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]
  [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]
  {A A₁ A₂ M : Type u} [CommRing A] [CommRing A₁] [CommRing A₂] [CommRing M]
  [Algebra A A₁] [Algebra A A₂] [Algebra A₁ M] [Algebra A₂ M]
  [Algebra A M] [IsScalarTower A A₁ M] [IsScalarTower A A₂ M]
  [Algebra R₁ A₁] [Algebra R₂ A₂] [Algebra L M] [Algebra R₁ M] [Algebra R₂ M]
  [IsScalarTower R₁ A₁ M] [IsScalarTower R₁ L M] [IsScalarTower R₂ A₂ M] [IsScalarTower R₂ L M]
  [Algebra R A] [Algebra R A₁] [Algebra R A₂] [IsScalarTower R R₁ A₁]
  [IsScalarTower R A A₁] [IsScalarTower R R₂ A₂] [IsScalarTower R A A₂]

/-- **Patching commutes with base change**, for effective data: let `D` be a patching datum whose
comparison morphism `D.compareHom` is an isomorphism. Over an exact second square, the sections of
the base change of `D` are the scalar extension `A ⊗[R] D.sections`, if the patching diagonal of
this `A`-module is injective. The first square does not have to be exact, and the pieces of `D` do
not have to be finite or projective. -/
theorem bijective_sectionsBaseChange_of_isIso_compareHom (h' : ExactSquare A A₁ A₂ M)
    (D : PatchingData R R₁ R₂ L) [IsIso D.compareHom]
    (hD : Function.Injective (patchingDiagonal A A₁ A₂ (A ⊗[R] D.sections))) :
    Function.Bijective (sectionsBaseChange A A₁ A₂ M D) := by
  let e : can A A₁ A₂ M (A ⊗[R] D.sections) ≅ D.baseChange A A₁ A₂ M :=
    (baseChangeCanIso A A₁ A₂ M D.sections).symm ≪≫
      (baseChangeFunctor A A₁ A₂ M).mapIso (asIso D.compareHom)
  have he : sectionsBaseChange A A₁ A₂ M D =
      sectionsMap e.hom ∘ₗ canUnit A A₁ A₂ M (A ⊗[R] D.sections) :=
    sectionsBaseChange_eq A A₁ A₂ M D
  have hsec : Function.Bijective (sectionsMap e.hom) :=
    ((sectionsFunctor A A₁ A₂ M).mapIso e).toLinearEquiv.bijective
  rw [he, LinearMap.coe_comp]
  exact hsec.comp (h'.bijective_canUnit _ hD)

/-- **Patching commutes with base change**, for finite projective data: let the first square be
exact, with surjective comparison maps for finite projective data (`UniversalPatching`) and with
each maximal ideal of `R` coming from a prime of `R₁` or of `R₂` (`CoversMaximal`). Then, for a map
to a second exact square, the sections of the base change of a finite projective patching datum are
the scalar extension of its sections. -/
theorem bijective_sectionsBaseChange (h : ExactSquare R R₁ R₂ L) (h' : ExactSquare A A₁ A₂ M)
    (hs : UniversalPatching R R₁ R₂ L) (hcover : CoversMaximal R R₁ R₂)
    (D : PatchingData R R₁ R₂ L)
    [Module.Finite R₁ D.left] [Module.Projective R₁ D.left]
    [Module.Finite R₂ D.right] [Module.Projective R₂ D.right] :
    Function.Bijective (sectionsBaseChange A A₁ A₂ M D) := by
  have := h.projective_sections hs hcover D
  have := h.isIso_compareHom hs D
  exact h'.bijective_sectionsBaseChange_of_isIso_compareHom D
    (h'.injective_patchingDiagonal (M := A ⊗[R] D.sections))

end ExactSquare

end TauCeti
