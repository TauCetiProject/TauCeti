/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.SupportedCohomology.Sections
public import TauCeti.CategoryTheory.Abelian.Injective.Ext
public import TauCeti.CategoryTheory.Abelian.RightDerived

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

The construction uses `Closeds.supportedFreeModuleSheafHomEquiv` for the
representation, `NatIso.rightDerived` for its transport, and
`CategoryTheory.rightDerivedLinearCoyonedaIsoExt` for the injective-resolution
computation of Ext. No flasqueness hypothesis on the coefficient sheaf is needed.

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

/-- In degree zero, `rightDerivedSupportedSubmoduleSectionsIso` identifies the canonical map
`Functor.toRightDerivedZero` with the inverse of `supportedModuleHPresheafZeroIso`. -/
@[reassoc]
lemma toRightDerivedZero_app_comp_rightDerivedSupportedSubmoduleSectionsIso_hom
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) :
    (supportedSubmoduleSectionsFunctor (R := R) S W).toRightDerivedZero.app F ≫
        (rightDerivedSupportedSubmoduleSectionsIso (R := R) S W 0).hom.app F =
      (F.supportedModuleHPresheafZeroIso S).inv.app (op W) := by
  refine (cancel_epi ((supportedSubmoduleSectionsRepresentableIso (R := R) S W).hom.app F)).1 ?_
  have hnat := NatTrans.congr_app (NatTrans.toRightDerivedZero_comp_rightDerived_zero
    (supportedSubmoduleSectionsRepresentableIso (R := R) S W).hom) F
  have hr := NatTrans.congr_app
    (rightDerivedSupportedSubmoduleSectionsIso_hom_comp (R := R) S W 0) F
  simp only [NatTrans.comp_app] at hnat hr
  -- `supportedModuleHPresheafFunctor` is unexposed, so the domain/codomain equality between
  -- `ModuleCat.ofHom Abelian.Ext.linearEquiv₀.symm` and the RHS only holds definitionally.
  have hL : (supportedSubmoduleSectionsRepresentableIso (R := R) S W).hom.app F ≫
      (supportedSubmoduleSectionsFunctor (R := R) S W).toRightDerivedZero.app F ≫
        (rightDerivedSupportedSubmoduleSectionsIso (R := R) S W 0).hom.app F =
      ((linearCoyoneda R _).obj
          (op ((S.supportedFreeModuleSheafFunctor R).obj W))).toRightDerivedZero.app F ≫
        (rightDerivedLinearCoyonedaIsoExt R
          ((S.supportedFreeModuleSheafFunctor R).obj W) 0).hom.app F := by
    rw [← Category.assoc, ← hnat, Category.assoc]; erw [hr]; rfl
  erw [hL, toRightDerivedZero_app_comp_rightDerivedLinearCoyonedaIsoExt_hom_app]
  ext g; apply (F.supportedModuleHZeroEquiv S W).injective
  erw [supportedModuleHPresheafZeroIso_inv_app_apply, LinearEquiv.apply_symm_apply,
    supportedSubmoduleSectionsRepresentableIso_hom_app_apply, Abelian.Ext.linearEquiv₀_symm_apply]
  apply Subtype.ext
  erw [coe_supportedModuleHZeroEquiv_apply,
    TauCeti.CategoryTheory.coe_relativeFreeModuleYonedaExtZeroEquiv_apply,
    ← Abelian.Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply,
    Closeds.coe_supportedFreeModuleSheafHomEquiv_apply,
    TauCeti.CategoryTheory.coe_relativeFreeModuleYonedaSheafHomEquiv_apply]

/-- In degree zero, the inverse of `rightDerivedSupportedSubmoduleSectionsIso` factors through
`supportedModuleHPresheafZeroIso` and `Functor.toRightDerivedZero`. -/
lemma rightDerivedSupportedSubmoduleSectionsIso_inv_app_zero
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) :
    (rightDerivedSupportedSubmoduleSectionsIso (R := R) S W 0).inv.app F =
      (F.supportedModuleHPresheafZeroIso S).hom.app (op W) ≫
        (supportedSubmoduleSectionsFunctor (R := R) S W).toRightDerivedZero.app F := by
  refine (cancel_mono ((rightDerivedSupportedSubmoduleSectionsIso (R := R) S W 0).hom.app F)).1 ?_
  rw [Iso.inv_hom_id_app]
  erw [Category.assoc, toRightDerivedZero_app_comp_rightDerivedSupportedSubmoduleSectionsIso_hom,
    Iso.hom_inv_id_app]; rfl

end

end CategoryTheory.Sheaf
