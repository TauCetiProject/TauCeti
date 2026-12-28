/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.LocalCohomology.LongExactSequence
public import TauCeti.Topology.Sheaves.SupportedCohomology.Derived
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Acyclic
import TauCeti.CategoryTheory.Abelian.RightDerived.Naturality

/-!
# Local cohomology as a derived functor

For a closed set `S`, derive the supported-section functor with values in presheaves.
Exactness of evaluation identifies the result on each open `W` with the derived functor of
`Γ_S(W, -)`. The comparison `CategoryTheory.Sheaf.rightDerivedSupportedSubmoduleSectionsIso`
then identifies this presheaf with `W ↦ Extⁿ(Q_S(W), -)`, including its restriction maps.

Exact sheafification gives the sheaf-valued comparison
`CategoryTheory.Sheaf.rightDerivedSupportedSubmoduleIso`. Thus the cohomology sheaves of
derived supported sections on a sheaf in degree zero are the local cohomology sheaves,
naturally in the sheaf of modules. In particular, flasque sheaves are acyclic for supported
sections, so the bounded below derived functor can be computed on complexes of flasque
sheaves.

## References

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
-/

public section

open CategoryTheory Functor Limits Opposite TopologicalSpace

universe u

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R] (S : Closeds X)

noncomputable section

/-- Evaluation on an open commutes with the derived presheaf of supported sections. -/
def rightDerivedSupportedSubmoduleEvalIso (W : Opens X) (n : ℕ) :
    (supportedSubmoduleFunctor (R := R) S ⋙ sheafToPresheaf _ _).rightDerived n ⋙
      (evaluation _ _).obj (op W) ≅ (supportedSubmoduleSectionsFunctor S W).rightDerived n :=
  rightDerivedCompIso (supportedSubmoduleFunctor S ⋙ sheafToPresheaf _ _)
    ((evaluation _ _).obj (op W)) (𝟭 _) (supportedSubmoduleSectionsFunctor S W)
    (Iso.refl _) n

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
  NatIso.ofComponents (fun F ↦ NatIso.ofComponents
    (fun W ↦ (rightDerivedSupportedSubmoduleEvalIso S W.unop n ≪≫
      rightDerivedSupportedSubmoduleSectionsIso S W.unop n).app F)
    (fun {W W'} i ↦ by
      have h := congr_app (rightDerivedSupportedSubmoduleEvalIso_hom_restrict (R := R) S i.unop n) F
      have h' := congr_app (rightDerivedSupportedSubmoduleSectionsIso_hom_restrict
        (R := R) S i.unop n) F
      simp only [NatTrans.comp_app, whiskerLeft_app, evaluation_map_app, Quiver.Hom.op_unop] at h h'
      simp only [Iso.app_hom, Iso.trans_hom, NatTrans.comp_app]
      rw [reassoc_of% h, h', Category.assoc])) (fun {F G} f ↦ by
    apply NatTrans.ext
    funext W
    exact (rightDerivedSupportedSubmoduleEvalIso S W.unop n ≪≫
      rightDerivedSupportedSubmoduleSectionsIso S W.unop n).hom.naturality f)

/-- On each open the presheaf comparison is evaluation followed by the canonical
identification of derived supported sections with supported Ext. -/
@[simp]
lemma rightDerivedSupportedSubmodulePresheafIso_hom_app_app (n : ℕ)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) (W : (Opens X)ᵒᵖ) :
    ((rightDerivedSupportedSubmodulePresheafIso S n).hom.app F).app W =
      (rightDerivedSupportedSubmoduleEvalIso S W.unop n).hom.app F ≫
        (rightDerivedSupportedSubmoduleSectionsIso S W.unop n).hom.app F :=
  (rfl)

/-- Sheafifying the right derived presheaf of supported sections gives the right derived
functor of the sheaf of supported sections. -/
def rightDerivedSupportedSubmoduleSheafificationIso (n : ℕ) :
    (supportedSubmoduleFunctor (R := R) S ⋙ sheafToPresheaf _ _).rightDerived n ⋙
      presheafToSheaf _ _ ≅ (supportedSubmoduleFunctor S).rightDerived n :=
  rightDerivedCompIso _ _ (𝟭 _) (supportedSubmoduleFunctor S)
    (associator _ _ _ ≪≫ isoWhiskerLeft _ (sheafificationNatIso _ _).symm ≪≫
      rightUnitor _ ≪≫ (leftUnitor _).symm) n ≪≫ leftUnitor _

/-- The right derived functors of the supported-section sheaf are the local cohomology
sheaves, naturally in the coefficient sheaf. -/
def rightDerivedSupportedSubmoduleIso (n : ℕ) :
    (supportedSubmoduleFunctor (R := R) S).rightDerived n ≅
      supportedModuleHSheafFunctor S n :=
  (rightDerivedSupportedSubmoduleSheafificationIso S n).symm ≪≫
    isoWhiskerRight (rightDerivedSupportedSubmodulePresheafIso S n) (presheafToSheaf _ _)

/-- The sheaf-valued comparison is induced by the presheaf comparison under exact
sheafification. -/
@[reassoc (attr := simp)]
lemma rightDerivedSupportedSubmoduleSheafificationIso_hom_comp (n : ℕ) :
    (rightDerivedSupportedSubmoduleSheafificationIso (R := R) S n).hom ≫
        (rightDerivedSupportedSubmoduleIso S n).hom =
      whiskerRight (rightDerivedSupportedSubmodulePresheafIso S n).hom
        (presheafToSheaf _ _) :=
  (rightDerivedSupportedSubmoduleSheafificationIso S n).hom_inv_id_assoc _

/-- The functor of sections with closed support is left exact. -/
instance preservesFiniteLimits_supportedSubmoduleFunctor :
    PreservesFiniteLimits (supportedSubmoduleFunctor (R := R) S) := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro T hT
  have := hT.mono_f
  exact ⟨exact_map_supportedSubmoduleFunctor S hT.exact, mono_supportedSubmoduleFunctor_map S T.f⟩

/-- Taking sections on an open with prescribed closed support is left exact. -/
instance preservesFiniteLimits_supportedSubmoduleSectionsFunctor (W : Opens X) :
    PreservesFiniteLimits (supportedSubmoduleSectionsFunctor (R := R) S W) :=
  inferInstanceAs (PreservesFiniteLimits (supportedSubmoduleFunctor (R := R) S ⋙
    sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)))

variable [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))]

/-- On a sheaf in degree zero, the cohomology sheaves of bounded below derived supported
sections are the sheafifications of the supported Ext presheaves. -/
def rightDerivedFunctorPlusSupportedSubmoduleIso (n : ℕ) :
    DerivedCategory.Plus.singleFunctor _ 0 ⋙
      (supportedSubmoduleFunctor (R := R) S).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor _ n ≅ supportedModuleHSheafFunctor S n :=
  (supportedSubmoduleFunctor S).rightDerivedFunctorPlusHomologyIso n ≪≫
    rightDerivedSupportedSubmoduleIso S n

/-- The comparison factors through the classical derived functor computed by injective
resolutions. -/
lemma rightDerivedFunctorPlusSupportedSubmoduleIso_hom (n : ℕ) :
    (rightDerivedFunctorPlusSupportedSubmoduleIso (R := R) S n).hom =
      ((supportedSubmoduleFunctor S).rightDerivedFunctorPlusHomologyIso n).hom ≫
        (rightDerivedSupportedSubmoduleIso S n).hom :=
  (rfl)

/-- Flasque sheaves of modules are acyclic for the sheaf of sections with closed support. -/
theorem isRightAcyclic_supportedSubmoduleFunctor_of_isFlasque
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    [TopCat.Presheaf.IsFlasque F.obj] :
    (supportedSubmoduleFunctor S).IsRightAcyclic F := by
  refine (isRightAcyclic_iff _ _).2 fun n ↦ ?_
  exact (isZero_supportedModuleHSheaf_succ_of_isFlasque S F n).of_iso
    ((rightDerivedSupportedSubmoduleIso S (n + 1)).app F)

/-- On a bounded below complex of flasque module sheaves, taking supported sections
termwise computes the derived functor. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_supportedSubmoduleFunctor_of_isFlasque
    (K : CochainComplex.Plus (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))
    (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.obj.X n).obj) :
    IsIso ((supportedSubmoduleFunctor S).rightDerivedFunctorPlusUnit.app K) :=
  Functor.isIso_rightDerivedFunctorPlusUnit_app_of_isRightAcyclic _ K fun n ↦
    have := hK n
    isRightAcyclic_supportedSubmoduleFunctor_of_isFlasque S _

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- A flasque module sheaf is acyclic for sections on any open with prescribed closed
support. -/
theorem isRightAcyclic_supportedSubmoduleSectionsFunctor_of_isFlasque
    (W : Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    [TopCat.Presheaf.IsFlasque F.obj] :
    (supportedSubmoduleSectionsFunctor S W).IsRightAcyclic F := by
  refine (isRightAcyclic_iff _ _).2 fun n ↦ ?_
  exact (ModuleCat.isZero_iff_subsingleton.2
    (subsingleton_supportedModuleH_succ_of_isFlasque F S W n)).of_iso
      ((rightDerivedSupportedSubmoduleSectionsIso S W (n + 1)).app F)

/-- On a bounded below complex of flasque module sheaves, sections on an open with
closed support compute the corresponding derived sections termwise. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_supportedSubmoduleSectionsFunctor_of_isFlasque
    (W : Opens X)
    (K : CochainComplex.Plus (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))
    (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.obj.X n).obj) :
    IsIso ((supportedSubmoduleSectionsFunctor S W).rightDerivedFunctorPlusUnit.app K) :=
  Functor.isIso_rightDerivedFunctorPlusUnit_app_of_isRightAcyclic _ K fun n ↦
    have := hK n
    isRightAcyclic_supportedSubmoduleSectionsFunctor_of_isFlasque S W _

end

end CategoryTheory.Sheaf
