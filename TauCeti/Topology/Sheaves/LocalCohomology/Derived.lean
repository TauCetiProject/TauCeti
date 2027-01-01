/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.LocalCohomology.LongExactSequence
public import TauCeti.Topology.Sheaves.SupportedCohomology.Derived
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Acyclic

/-!
# Local cohomology as a derived functor

For a closed set `S`, derive the supported-section functor with values in presheaves.
Exactness of evaluation identifies the result on each open `W` with the derived functor of
`Γ_S(W, -)`. The comparison `CategoryTheory.Sheaf.rightDerivedSupportedSubmoduleSectionsIso`
then identifies this presheaf with `W ↦ Extⁿ(Q_S(W), -)`, including its restriction maps.

Exact sheafification gives the sheaf-valued comparison
`TopologicalSpace.Closeds.rightDerivedSupportedSubmoduleIso`. Thus the cohomology sheaves of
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

namespace TopologicalSpace.Closeds

open CategoryTheory.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R] (S : Closeds X)

noncomputable section

/-- Sheafifying the right derived presheaf of supported sections gives the right derived
functor of the sheaf of supported sections. -/
def rightDerivedSupportedSubmoduleSheafificationIso (n : ℕ) :
    (supportedSubmoduleFunctor (R := R) S ⋙ sheafToPresheaf _ _).rightDerived n ⋙
      presheafToSheaf _ _ ≅ (supportedSubmoduleFunctor S).rightDerived n :=
  rightDerivedCompIso _ _ (𝟭 _) (supportedSubmoduleFunctor S)
    (associator _ _ _ ≪≫ isoWhiskerLeft _ (sheafificationNatIso _ _).symm ≪≫
      rightUnitor _ ≪≫ (leftUnitor _).symm) n ≪≫ leftUnitor _

/-- The sheafification comparison derives the canonical identification of a sheaf with
its sheafification and removes the identity functor by the left unitor. -/
lemma rightDerivedSupportedSubmoduleSheafificationIso_hom (n : ℕ) :
    (rightDerivedSupportedSubmoduleSheafificationIso (R := R) S n).hom =
      (rightDerivedCompIso (supportedSubmoduleFunctor S ⋙ sheafToPresheaf _ _)
        (presheafToSheaf _ _) (𝟭 _) (supportedSubmoduleFunctor S)
        (associator _ _ _ ≪≫ isoWhiskerLeft _ (sheafificationNatIso _ _).symm ≪≫
          rightUnitor _ ≪≫ (leftUnitor _).symm) n).hom ≫ (leftUnitor _).hom :=
  (rfl)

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

end TopologicalSpace.Closeds
