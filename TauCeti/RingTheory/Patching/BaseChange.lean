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
over exact squares, the sections of the extended datum of a finite projective datum are the scalar
extension to `A` of the sections of `D`, under the surjectivity and covering hypotheses of
`TauCeti.ExactSquare.projective_sections` on the first square.

## Main definitions

* `TauCeti.PatchingData.baseChange`: the extension of a patching datum to the second square.
* `TauCeti.PatchingData.baseChangeFunctor`: base change as a functor.
* `TauCeti.PatchingData.baseChangeCanIso`: the base change of the canonical datum of an `R`-module
  `N` is the canonical datum of `A ⊗[R] N`.
* `TauCeti.PatchingData.sectionsBaseChange`: the map `A ⊗[R] sections D → sections (D ⊗ A)`.

## Main results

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

open TensorProduct.AlgebraTensorModule (cancelBaseChange)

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

/-- Base change of patching data along a map of squares, as a functor. -/
-- Exposed: the statements about the maps of the functor type-check only if its objects unfold.
@[expose, simps obj]
noncomputable def baseChangeFunctor :
    PatchingData R R₁ R₂ L ⥤ PatchingData A A₁ A₂ M where
  obj D := D.baseChange A A₁ A₂ M
  map {D E} f :=
    { left := (Hom.left f).baseChange A₁
      right := (Hom.right f).baseChange A₂
      comm := fun y ↦ by
        have natural (m : M) (z : L ⊗[R₂] D.right) :
            (cancelBaseChange R₂ A₂ M M E.right).symm
                (cancelBaseChange R₂ L M M E.right (m ⊗ₜ (Hom.right f).baseChange L z)) =
              ((Hom.right f).baseChange A₂).baseChange M
                ((cancelBaseChange R₂ A₂ M M D.right).symm
                  (cancelBaseChange R₂ L M M D.right (m ⊗ₜ z))) := by
          induction z using TensorProduct.inductionOn with
          | tmul l n => simp
          | add z w hz hw => simp only [map_add, tmul_add, hz, hw]
        induction y using TensorProduct.inductionOn with
        | tmul a x =>
          rw [LinearMap.baseChange_tmul, baseChange_transition_tmul, baseChange_transition_tmul,
            Hom.comm f x]
          exact natural _ _
        | add y z hy hz => simp only [map_add, tmul_add, hy, hz] }
  map_id D := by
    refine hom_ext ?_ ?_
    · simp [id_left, LinearMap.baseChange_id]
    · simp [id_right, LinearMap.baseChange_id]
  map_comp f g := by
    refine hom_ext ?_ ?_
    · simp [comp_left, LinearMap.baseChange_comp]
    · simp [comp_right, LinearMap.baseChange_comp]

/-- The map over `A₁` of the base change of a morphism. -/
@[simp]
theorem baseChangeFunctor_map_left {D E : PatchingData R R₁ R₂ L} (f : D ⟶ E) :
    Hom.left ((baseChangeFunctor A A₁ A₂ M).map f) = (Hom.left f).baseChange A₁ :=
  (rfl)

/-- The map over `A₂` of the base change of a morphism. -/
@[simp]
theorem baseChangeFunctor_map_right {D E : PatchingData R R₁ R₂ L} (f : D ⟶ E) :
    Hom.right ((baseChangeFunctor A A₁ A₂ M).map f) = (Hom.right f).baseChange A₂ :=
  (rfl)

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
      (baseChangeFunctor A A₁ A₂ M).map D.compareHom)

/-- The comparison map is the canonical unit of `A ⊗[R] sections D`, followed by the map on
sections of the isomorphism `baseChangeCanIso` and of the comparison morphism of `D`. -/
theorem sectionsBaseChange_eq :
    sectionsBaseChange A A₁ A₂ M D =
      sectionsMap ((baseChangeCanIso (R := R) (R₁ := R₁) (R₂ := R₂) (L := L)
            A A₁ A₂ M D.sections).inv ≫ (baseChangeFunctor A A₁ A₂ M).map D.compareHom) ∘ₗ
        canUnit A A₁ A₂ M (A ⊗[R] D.sections) := by
  have hunit : homEquiv _ _ (𝟙 (can A A₁ A₂ M (A ⊗[R] D.sections))) =
      canUnit A A₁ A₂ M (A ⊗[R] D.sections) := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    rw [homEquiv_apply_coe, coe_canUnit_apply, id_left, id_right]
    rfl
  rw [← hunit, ← homEquiv_comp, Category.id_comp]
  rfl

/-- The comparison map sends `a ⊗ x` to the section `(a ⊗ x₁, a ⊗ x₂)`, where `x = (x₁, x₂)`. -/
@[simp]
theorem coe_sectionsBaseChange_tmul (a : A) (x : D.sections) :
    (sectionsBaseChange A A₁ A₂ M D (a ⊗ₜ x) :
        (A₁ ⊗[R₁] D.left) × (A₂ ⊗[R₂] D.right)) =
      (algebraMap A A₁ a ⊗ₜ x.val.1, algebraMap A A₂ a ⊗ₜ x.val.2) := by
  let e := baseChangeCanIso (R := R) (R₁ := R₁) (R₂ := R₂) (L := L) A A₁ A₂ M D.sections
  have hl : Hom.left e.inv (1 ⊗ₜ (a ⊗ₜ x)) = algebraMap A A₁ a ⊗ₜ (1 ⊗ₜ x) := by
    have h : Hom.left e.hom (algebraMap A A₁ a ⊗ₜ (1 ⊗ₜ x)) = 1 ⊗ₜ (a ⊗ₜ x) := by
      suffices (algebraMap A A₁ a) ⊗ₜ[A] (1 ⊗ₜ[R] x) = 1 ⊗ₜ[A] (a ⊗ₜ[R] x) by simpa [e] using this
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [← h]
    exact LinearMap.congr_fun (congrArg Hom.left e.hom_inv_id) _
  have hr : Hom.right e.inv (1 ⊗ₜ (a ⊗ₜ x)) = algebraMap A A₂ a ⊗ₜ (1 ⊗ₜ x) := by
    have h : Hom.right e.hom (algebraMap A A₂ a ⊗ₜ (1 ⊗ₜ x)) = 1 ⊗ₜ (a ⊗ₜ x) := by
      suffices (algebraMap A A₂ a) ⊗ₜ[A] (1 ⊗ₜ[R] x) = 1 ⊗ₜ[A] (a ⊗ₜ[R] x) by simpa [e] using this
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [← h]
    exact LinearMap.congr_fun (congrArg Hom.right e.hom_inv_id) _
  rw [sectionsBaseChange_eq]
  refine (coe_sectionsMap_apply _ _).trans (Prod.ext ?_ ?_)
  · refine (LinearMap.congr_fun (comp_left _ _) _).trans ?_
    refine (congrArg _ ((congrArg _ (congrArg Prod.fst
      (coe_canUnit_apply (R := A) (A ⊗[R] D.sections) (a ⊗ₜ x)))).trans hl)).trans ?_
    refine (LinearMap.baseChange_tmul _ _ _).trans (congrArg _ ?_)
    simp [compareHom_left, compareLeft_tmul]
  · refine (LinearMap.congr_fun (comp_right _ _) _).trans ?_
    refine (congrArg _ ((congrArg _ (congrArg Prod.snd
      (coe_canUnit_apply (R := A) (A ⊗[R] D.sections) (a ⊗ₜ x)))).trans hr)).trans ?_
    refine (LinearMap.baseChange_tmul _ _ _).trans (congrArg _ ?_)
    simp [compareHom_right, compareRight_tmul]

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

/-- **Patching commutes with base change**: for a finite projective patching datum over an exact
square and a map to a second exact square, the sections of the base change of the datum are the
scalar extension of its sections. -/
theorem bijective_sectionsBaseChange (h : ExactSquare R R₁ R₂ L) (h' : ExactSquare A A₁ A₂ M)
    (hs : UniversalPatching R R₁ R₂ L) (hcover : CoversMaximal R R₁ R₂)
    (D : PatchingData R R₁ R₂ L)
    [Module.Finite R₁ D.left] [Module.Projective R₁ D.left]
    [Module.Finite R₂ D.right] [Module.Projective R₂ D.right] :
    Function.Bijective (sectionsBaseChange A A₁ A₂ M D) := by
  have := h.projective_sections hs hcover D
  have := h.isIso_compareHom hs D
  let e : can A A₁ A₂ M (A ⊗[R] D.sections) ≅ D.baseChange A A₁ A₂ M :=
    (baseChangeCanIso A A₁ A₂ M D.sections).symm ≪≫
      (baseChangeFunctor A A₁ A₂ M).mapIso (asIso D.compareHom)
  have he : (sectionsBaseChange A A₁ A₂ M D : _ → _) =
      ((sectionsFunctor A A₁ A₂ M).mapIso e).toLinearEquiv ∘
        canUnit A A₁ A₂ M (A ⊗[R] D.sections) := by
    have : sectionsBaseChange A A₁ A₂ M D =
        sectionsMap e.hom ∘ₗ canUnit A A₁ A₂ M (A ⊗[R] D.sections) :=
      sectionsBaseChange_eq A A₁ A₂ M D
    rw [this]
    rfl
  rw [he]
  exact (LinearEquiv.bijective _).comp
    (h'.bijective_canUnit _ (h'.injective_patchingDiagonal (M := A ⊗[R] D.sections)))

end ExactSquare

end TauCeti
