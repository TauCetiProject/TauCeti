/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.LocalCohomology.Derived
public import TauCeti.Topology.Sheaves.SupportedCohomology.Composition
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Comp.Naturality

/-!
# Composing derived sections with nested supports

For closed sets `Z ⊆ S`, imposing support in `S` before imposing support in `Z` does not
change derived sections. We give the comparison both for sheaves and for sections over
an open, compatibly with shrinking the open. These isomorphisms allow the cohomology with
support in `Z` to be computed from the complex of local cohomology with support in `S`.

The underived comparison is `CategoryTheory.Sheaf.supportedSubmoduleFunctorCompIso`.
Grothendieck's composition criterion applies because the sheaf of sections of an injective
sheaf supported in `S` is flasque.

## References

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
-/

public section

open CategoryTheory Functor Limits Opposite TopologicalSpace

universe u

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R] {Z S : Closeds X}

noncomputable section

variable [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))]

/-- For nested closed supports, derived sections supported in `Z` are unchanged by
first taking derived sections supported in `S`, as sheaves. -/
def rightDerivedFunctorPlusSupportedSubmoduleCompIso (hZS : Z ≤ S) :
    (supportedSubmoduleFunctor (R := R) Z).rightDerivedFunctorPlus ≅
      (supportedSubmoduleFunctor S).rightDerivedFunctorPlus ⋙
        (supportedSubmoduleFunctor Z).rightDerivedFunctorPlus :=
  rightDerivedFunctorPlusCompIsoOfIso _ (supportedSubmoduleFunctorCompIso hZS)
    fun I _ ↦ Z.isRightAcyclic_supportedSubmoduleFunctor_of_isFlasque (I.supportedSubmoduleSheaf S)

/-- The comparison derives the inverse of the underived comparison and then applies
the canonical derived composition map. -/
lemma rightDerivedFunctorPlusSupportedSubmoduleCompIso_hom (hZS : Z ≤ S) :
    (rightDerivedFunctorPlusSupportedSubmoduleCompIso (R := R) hZS).hom =
      (supportedSubmoduleFunctorCompIso hZS).inv.rightDerivedFunctorPlus ≫
        (supportedSubmoduleFunctor S).rightDerivedFunctorPlusCompTrans
          (supportedSubmoduleFunctor Z) :=
  rightDerivedFunctorPlusCompIsoOfIso_hom _ _ _

instance (hZS : Z ≤ S) :
    NatTrans.CommShift (rightDerivedFunctorPlusSupportedSubmoduleCompIso (R := R) hZS).hom ℤ := by
  rw [rightDerivedFunctorPlusSupportedSubmoduleCompIso_hom]
  infer_instance

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- For nested closed supports, the bounded below derived functor of sections on `W`
supported in `Z` factors through the derived sheaf of sections supported in `S`. -/
def rightDerivedFunctorPlusSupportedSubmoduleSectionsCompIso (hZS : Z ≤ S) (W : Opens X) :
    (supportedSubmoduleSectionsFunctor (R := R) Z W).rightDerivedFunctorPlus ≅
      (supportedSubmoduleFunctor S).rightDerivedFunctorPlus ⋙
        (supportedSubmoduleSectionsFunctor Z W).rightDerivedFunctorPlus :=
  rightDerivedFunctorPlusCompIsoOfIso _ (supportedSubmoduleSectionsFunctorCompIso hZS W)
    fun I _ ↦ Z.isRightAcyclic_supportedSubmoduleSectionsFunctor_of_isFlasque W
      (I.supportedSubmoduleSheaf S)

/-- On an open the derived comparison is induced by the underived nested-support
isomorphism and the canonical derived composition map. -/
lemma rightDerivedFunctorPlusSupportedSubmoduleSectionsCompIso_hom (hZS : Z ≤ S) (W : Opens X) :
    (rightDerivedFunctorPlusSupportedSubmoduleSectionsCompIso (R := R) hZS W).hom =
      (supportedSubmoduleSectionsFunctorCompIso hZS W).inv.rightDerivedFunctorPlus ≫
        (supportedSubmoduleFunctor S).rightDerivedFunctorPlusCompTrans
          (supportedSubmoduleSectionsFunctor Z W) :=
  rightDerivedFunctorPlusCompIsoOfIso_hom _ _ _

instance (hZS : Z ≤ S) (W : Opens X) :
    NatTrans.CommShift
      (rightDerivedFunctorPlusSupportedSubmoduleSectionsCompIso (R := R) hZS W).hom ℤ := by
  rw [rightDerivedFunctorPlusSupportedSubmoduleSectionsCompIso_hom]
  infer_instance

/-- Deriving restriction on sections supported in `Z` commutes with factoring through
derived sections supported in `S`. -/
@[reassoc]
lemma rightDerivedFunctorPlusSupportedSubmoduleSectionsCompIso_hom_restrict (hZS : Z ≤ S)
    {W' W : Opens X} (i : W' ⟶ W) :
    (supportedSubmoduleSectionsRestrict (R := R) Z i).rightDerivedFunctorPlus ≫
        (rightDerivedFunctorPlusSupportedSubmoduleSectionsCompIso hZS W').hom =
      (rightDerivedFunctorPlusSupportedSubmoduleSectionsCompIso hZS W).hom ≫
        whiskerLeft (supportedSubmoduleFunctor S).rightDerivedFunctorPlus
          (supportedSubmoduleSectionsRestrict Z i).rightDerivedFunctorPlus :=
  rightDerivedFunctorPlusCompIsoOfIso_hom_naturality _ _ _ _ _ _ _
    (supportedSubmoduleSectionsFunctorCompIso_hom_restrict hZS i)

end

end CategoryTheory.Sheaf
