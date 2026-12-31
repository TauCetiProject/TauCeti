/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.SupportedCohomology.Sections
public import TauCeti.CategoryTheory.Abelian.Injective.Ext
public import TauCeti.CategoryTheory.Abelian.RightDerived
import TauCeti.CategoryTheory.Abelian.RightDerived.Naturality

/-!
# Derived supported sections and supported Ext groups

For a closed subset `S` and an open `W`, the supported-section functor
`F ↦ Γ_S(W,F)` is represented by the relative free module sheaf `Q_S(W)`.
Right deriving this representation identifies its native right derived functors
with the existing supported cohomology groups `Extⁿ(Q_S(W),F)`, naturally in `F`.
Thus supported Ext groups and derived supported sections are two computations of
the same functor, rather than unrelated cohomology carriers. The comparison also
commutes with restriction to smaller opens: right deriving supported-section
restriction gives the existing restriction in `supportedModuleHPresheaf`.
Exactness of evaluation assembles these comparisons into the presheaf isomorphism
`TopologicalSpace.Closeds.rightDerivedSupportedSubmodulePresheafIso`.

The construction uses `Closeds.supportedFreeModuleSheafHomEquiv` for the
representation, `NatIso.rightDerived` for its transport, and
`CategoryTheory.rightDerivedLinearCoyonedaIsoExt` for the injective-resolution
computation of Ext. No flasqueness hypothesis on the coefficient sheaf is needed.
On a derived class computed by the chosen injective resolution `I` of `F`, the comparison is the
`Ext` class of the corresponding cocycle `Q_S(W) ⟶ Iⁿ`
(`CategoryTheory.Sheaf.rightDerivedSupportedSubmoduleSectionsIso_hom_app_apply`).

## References

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R] (S : Closeds X) (W : Opens X)

noncomputable section

/-- The relative free module sheaf `Q_S(W)` represents sections on `W` supported in `S`,
naturally in the coefficient sheaf. -/
def supportedSubmoduleSectionsRepresentableIso :
    (linearCoyoneda R _).obj (op ((S.supportedFreeModuleSheafFunctor R).obj W)) ≅
      supportedSubmoduleSectionsFunctor (R := R) S W :=
  NatIso.ofComponents (fun F ↦ (S.supportedFreeModuleSheafHomEquiv R W F).toModuleIso)
    fun {F G} f ↦ by
      ext g
      apply Subtype.ext
      -- The functor's section object is bundled by evaluation; the ambient-section
      -- computation lemma avoids unfolding the supported-section lift.
      change (S.supportedFreeModuleSheafHomEquiv R W G (g ≫ f) : G.obj.obj (op W)) =
        Subtype.val (p := (· ∈ G.supportedSubmodule S W))
          ((supportedSubmoduleSectionsFunctor S W).map f
            (S.supportedFreeModuleSheafHomEquiv R W F g))
      exact (S.coe_supportedFreeModuleSheafHomEquiv_comp R W g f).trans
        (coe_supportedSubmoduleFunctor_map_hom_app_apply S f (op W) _).symm

/-- The representing isomorphism sends a morphism out of `Q_S(W)` to its supported section. -/
-- Rewrite before functor evaluation simplifies the bundled section object.
@[simp↓]
lemma supportedSubmoduleSectionsRepresentableIso_hom_app_apply
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (g : (S.supportedFreeModuleSheafFunctor R).obj W ⟶ F) :
    (supportedSubmoduleSectionsRepresentableIso (R := R) S W).hom.app F g =
      S.supportedFreeModuleSheafHomEquiv R W F g :=
  (rfl)

/-- The inverse representing isomorphism recovers the morphism associated with a supported
section. -/
-- Rewrite before functor evaluation simplifies the bundled section object.
@[simp↓]
lemma supportedSubmoduleSectionsRepresentableIso_inv_app_apply
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (s : F.supportedSubmodule S W) :
    (supportedSubmoduleSectionsRepresentableIso (R := R) S W).inv.app F s =
      (S.supportedFreeModuleSheafHomEquiv R W F).symm s :=
  (rfl)

/-- The representation of supported sections by `Q_S(W)` respects restriction of opens. -/
@[reassoc]
lemma supportedSubmoduleSectionsRepresentableIso_hom_restrict {W' : Opens X} (i : W' ⟶ W) :
    (linearCoyoneda R _).map ((S.supportedFreeModuleSheafFunctor R).map i).op ≫
        (supportedSubmoduleSectionsRepresentableIso (R := R) S W').hom =
      (supportedSubmoduleSectionsRepresentableIso (R := R) S W).hom ≫
        supportedSubmoduleSectionsRestrict S i := by
  ext F g
  apply Subtype.ext
  -- Unbundle composition and the linear coyoneda action before using the opaque
  -- representing isomorphism's application lemmas.
  change (((supportedSubmoduleSectionsRepresentableIso (R := R) S W').hom.app F)
      ((S.supportedFreeModuleSheafFunctor R).map i ≫ g)).val =
    (((supportedSubmoduleSectionsRestrict (R := R) S i).app F)
      (((supportedSubmoduleSectionsRepresentableIso (R := R) S W).hom.app F) g)).val
  -- `erw` identifies the evaluated `linearCoyoneda` module containing `g` with
  -- the sheaf Hom module, and the evaluated section module with its supported subtype.
  -- Plain `rw` cannot typecheck `map i ≫ g` across the first of these wrappers.
  erw [supportedSubmoduleSectionsRepresentableIso_hom_app_apply,
    coe_supportedSubmoduleSectionsRestrict_app_apply,
    supportedSubmoduleSectionsRepresentableIso_hom_app_apply]
  exact S.coe_supportedFreeModuleSheafHomEquiv_map_comp R i F g

/-- Right derived supported sections are the supported Ext groups, naturally in the
coefficient sheaf. The target evaluates the existing supported cohomology presheaf on `W`. -/
def rightDerivedSupportedSubmoduleSectionsIso (n : ℕ) :
    (supportedSubmoduleSectionsFunctor (R := R) S W).rightDerived n ≅
      supportedModuleHPresheafFunctor (R := R) S n ⋙
        (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj (op W) :=
  (NatIso.rightDerived (supportedSubmoduleSectionsRepresentableIso (R := R) S W) n).symm ≪≫
    rightDerivedLinearCoyonedaIsoExt R
    ((S.supportedFreeModuleSheafFunctor R).obj W) n

/-- The derived comparison is the transport of the canonical derived Hom-to-Ext
comparison along the supported-section representation. This characterizes its normalization. -/
@[reassoc (attr := simp)]
lemma rightDerivedSupportedSubmoduleSectionsIso_hom_comp (n : ℕ) :
    (supportedSubmoduleSectionsRepresentableIso (R := R) S W).hom.rightDerived n ≫
        (rightDerivedSupportedSubmoduleSectionsIso (R := R) S W n).hom =
      (rightDerivedLinearCoyonedaIsoExt R
        ((S.supportedFreeModuleSheafFunctor R).obj W) n).hom := by
  have h :=
    (NatIso.rightDerived (supportedSubmoduleSectionsRepresentableIso S W) n).hom_inv_id_assoc
      (rightDerivedLinearCoyonedaIsoExt R ((S.supportedFreeModuleSheafFunctor R).obj W) n).hom
  rw [NatIso.rightDerived_hom] at h
  exact h

/-- On the class of `x`, computed by the chosen injective resolution `I` of `F`, the comparison of
derived supported sections with supported `Ext` is the `Ext` class of the corresponding homology
class of `Hom(Q_S(W), I)`, transported along the supported-section representation. -/
lemma rightDerivedSupportedSubmoduleSectionsIso_hom_app_apply (n : ℕ)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (x : ((supportedSubmoduleSectionsFunctor (R := R) S W).rightDerived n).obj F) :
    (rightDerivedSupportedSubmoduleSectionsIso (R := R) S W n).hom.app F x =
      (injectiveResolution F).homologyLinearCoyonedaEquiv n (HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          (supportedSubmoduleSectionsRepresentableIso (R := R) S W).inv _).app
            (injectiveResolution F).cocomplex) n
        (((injectiveResolution F).isoRightDerivedObj
          (supportedSubmoduleSectionsFunctor (R := R) S W) n).hom x)) := by
  have h := ConcreteCategory.congr_hom
    (congr_app (rightDerivedSupportedSubmoduleSectionsIso_hom_comp (R := R) S W n) F)
    ((NatTrans.rightDerived (supportedSubmoduleSectionsRepresentableIso S W).inv n).app _ x)
  have hx : (NatTrans.rightDerived (supportedSubmoduleSectionsRepresentableIso (R := R) S W).hom
      n).app _ ((NatTrans.rightDerived
        (supportedSubmoduleSectionsRepresentableIso (R := R) S W).inv n).app _ x) = x := by
    rw [← NatIso.rightDerived_inv, ← NatIso.rightDerived_hom]
    exact ((NatIso.rightDerived _ n).app _).inv_hom_id_apply x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hx,
    (injectiveResolution F).rightDerived_app_eq, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  -- `erw`: in `h` the derived Hom-to-Ext comparison is applied as a natural transformation into
  -- `supportedModuleHPresheafFunctor S n ⋙ evaluation`, which is its target `Ext(Q_S(W), -)` only
  -- up to unfolding, so plain `rw` cannot typecheck the motive.
  erw [rightDerivedLinearCoyonedaIsoExt_hom_app_isoRightDerivedObj_inv_apply] at h
  exact h

/-- The derived supported-section-to-Ext comparison commutes with restriction in every
cohomological degree, naturally in the coefficient sheaf. -/
@[reassoc]
lemma rightDerivedSupportedSubmoduleSectionsIso_hom_restrict {W' W : Opens X}
    (i : W' ⟶ W) (n : ℕ) :
    (supportedSubmoduleSectionsRestrict (R := R) S i).rightDerived n ≫
        (rightDerivedSupportedSubmoduleSectionsIso (R := R) S W' n).hom =
      (rightDerivedSupportedSubmoduleSectionsIso (R := R) S W n).hom ≫
        Functor.whiskerLeft (supportedModuleHPresheafFunctor S n)
          ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).map i.op) := by
  have : IsIso ((supportedSubmoduleSectionsRepresentableIso (R := R) S W).hom.rightDerived n) := by
    rw [← NatIso.rightDerived_hom]
    infer_instance
  apply (cancel_epi
    ((supportedSubmoduleSectionsRepresentableIso (R := R) S W).hom.rightDerived n)).1
  rw [← Category.assoc, ← NatTrans.rightDerived_comp,
    ← supportedSubmoduleSectionsRepresentableIso_hom_restrict,
    NatTrans.rightDerived_comp, Category.assoc,
    rightDerivedSupportedSubmoduleSectionsIso_hom_comp,
    rightDerivedSupportedSubmoduleSectionsIso_hom_comp_assoc]
  exact rightDerivedLinearCoyonedaIsoExt_hom_naturality_left R _
    ((S.supportedFreeModuleSheafFunctor R).map i) n

end

end CategoryTheory.Sheaf

namespace TopologicalSpace.Closeds

open CategoryTheory.Sheaf CategoryTheory.Functor

variable {X : TopCat.{u}} {R : Type u} [CommRing R] (S : Closeds X)

noncomputable section

/-- Evaluation on an open commutes with the derived presheaf of supported sections. -/
def rightDerivedSupportedSubmoduleEvalIso (W : Opens X) (n : ℕ) :
    (supportedSubmoduleFunctor (R := R) S ⋙ sheafToPresheaf _ _).rightDerived n ⋙
      (evaluation _ _).obj (op W) ≅ (supportedSubmoduleSectionsFunctor S W).rightDerived n :=
  rightDerivedCompIso (supportedSubmoduleFunctor S ⋙ sheafToPresheaf _ _)
    ((evaluation _ _).obj (op W)) (𝟭 _) (supportedSubmoduleSectionsFunctor S W)
    (Iso.refl _) n

/-- The evaluation comparison is the derived composition isomorphism for the identity
identification of evaluated supported sections with sections on `W`. -/
lemma rightDerivedSupportedSubmoduleEvalIso_hom (W : Opens X) (n : ℕ) :
    (rightDerivedSupportedSubmoduleEvalIso (R := R) S W n).hom =
      (rightDerivedCompIso (supportedSubmoduleFunctor S ⋙ sheafToPresheaf _ _)
        ((evaluation _ _).obj (op W)) (𝟭 _) (supportedSubmoduleSectionsFunctor S W)
        (Iso.refl _) n).hom :=
  (rfl)

/-- Evaluation of the derived presheaf commutes with restriction to a smaller open. -/
@[reassoc]
lemma rightDerivedSupportedSubmoduleEvalIso_hom_restrict {W' W : Opens X} (i : W' ⟶ W) (n : ℕ) :
    whiskerLeft ((supportedSubmoduleFunctor (R := R) S ⋙ sheafToPresheaf _ _).rightDerived n)
        ((evaluation _ _).map i.op) ≫
        (rightDerivedSupportedSubmoduleEvalIso S W' n).hom =
      (rightDerivedSupportedSubmoduleEvalIso S W n).hom ≫
        (supportedSubmoduleSectionsRestrict S i).rightDerived n := by
  let P := supportedSubmoduleFunctor (R := R) S ⋙ sheafToPresheaf _ _
  have h := P.rightDerivedCompIso_hom_naturality (𝟭 _)
    (Iso.refl _) (Iso.refl _) ((evaluation _ _).map i.op)
    (supportedSubmoduleSectionsRestrict (R := R) S i) (by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      ext F x
      apply Subtype.ext
      exact (coe_supportedSubmoduleSectionsRestrict_app_apply S i F x).symm) n
  -- Composition on the left by the identity functor is definitionally trivial.
  exact h

/-- Deriving supported sections with presheaf values recovers the supported Ext presheaf,
naturally in the coefficient sheaf. -/
def rightDerivedSupportedSubmodulePresheafIso (n : ℕ) :
    (supportedSubmoduleFunctor (R := R) S ⋙ sheafToPresheaf _ _).rightDerived n ≅
      supportedModuleHPresheafFunctor S n :=
  let P := (supportedSubmoduleFunctor (R := R) S ⋙ sheafToPresheaf _ _).rightDerived n
  (flipFunctor _ _ _).mapIso (X := P.flip) (Y := (supportedModuleHPresheafFunctor S n).flip)
    (NatIso.ofComponents (fun W ↦ rightDerivedSupportedSubmoduleEvalIso S W.unop n ≪≫
      rightDerivedSupportedSubmoduleSectionsIso S W.unop n) fun {W W'} i ↦ by
        rw [Iso.trans_hom, Iso.trans_hom, Category.assoc]
        -- The maps of the flipped functors are restriction whiskered by each presheaf.
        exact (rightDerivedSupportedSubmoduleEvalIso_hom_restrict_assoc (R := R) S i.unop n
          (rightDerivedSupportedSubmoduleSectionsIso S W'.unop n).hom).trans
          (congrArg ((rightDerivedSupportedSubmoduleEvalIso S W.unop n).hom ≫ ·)
            (rightDerivedSupportedSubmoduleSectionsIso_hom_restrict S i.unop n)))

/-- On each open the presheaf comparison is evaluation followed by the canonical
identification of derived supported sections with supported Ext. -/
@[simp]
lemma rightDerivedSupportedSubmodulePresheafIso_hom_app_app (n : ℕ)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) (W : (Opens X)ᵒᵖ) :
    ((rightDerivedSupportedSubmodulePresheafIso S n).hom.app F).app W =
      (rightDerivedSupportedSubmoduleEvalIso S W.unop n).hom.app F ≫
        (rightDerivedSupportedSubmoduleSectionsIso S W.unop n).hom.app F :=
  (rfl)

end

end TopologicalSpace.Closeds
