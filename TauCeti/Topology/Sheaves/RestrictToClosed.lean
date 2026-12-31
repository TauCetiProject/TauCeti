/-
Copyright (c) 2026 Han Jiadong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Han Jiadong
-/
module

public import TauCeti.Topology.Sheaves.ExtensionByZero

/-!
# Restriction of a sheaf to a closed subset

For a closed subset `Z` of a topological space `X` with open complement `U`, and a sheaf `F` on `X`
with values in a category with zero morphisms and finite colimits, this file forms the cokernel of
the counit `j_! j^* F ⟶ F` of the adjunction between extension by zero from `U` and restriction to
`U`. For values in an abelian category with left exact sheafification, the counit is a monomorphism,
so the two maps form a short exact sequence. When the category has all colimits, the cokernel agrees
with `F` on the stalks at points of `Z` and has zero stalks elsewhere.

## Main declarations

* `TopologicalSpace.Closeds.restrictToClosedFunctor`: the functor `F ↦ coker(j_! j^* F ⟶ F)`.
* `TopologicalSpace.Closeds.restrictToClosedπ`: the quotient map `F ⟶ coker(j_! j^* F ⟶ F)`.
* `TopologicalSpace.Closeds.isColimitRestrictToClosed`: the universal property of the cokernel.
* `TopologicalSpace.Closeds.shortExact_restrictToClosedFunctor`: the short exact sequence
  `0 ⟶ j_! j^* F ⟶ F ⟶ coker ⟶ 0`.
* `TopologicalSpace.Closeds.isZero_stalk_restrictToClosedFunctor_obj` and
  `TopologicalSpace.Closeds.isIso_stalkFunctor_map_restrictToClosedπ_app`: the stalks.

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 20.8.
* R. Hartshorne, *Algebraic Geometry*, Exercise II.1.19.

The definitions, the order of the results and the argument on stalks follow the earlier Tau Ceti
formalization for modules on a scheme: `AlgebraicGeometry.Scheme.Modules.restrictToClosedFunctor`
and `AlgebraicGeometry.Scheme.Modules.restrictToClosedShortComplex_shortExact` for the cokernel,
and `AlgebraicGeometry.Scheme.Modules.mono_extendByZeroAdjunction_counit_app` for the counit.
The proofs here are for sheaves on a topological space with general coefficients: the counit is a
monomorphism because it is one before sheafification, and its stalks at the points of `U` are
compared by restriction to `U`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace TopologicalSpace.Closeds

variable {X : TopCat.{u}} (Z : Closeds X)

section Cokernel

variable (A : Type*) [Category* A] [HasZeroMorphisms A] [HasFiniteColimits A]
  [HasWeakSheafify (Opens.grothendieckTopology X) A]

/-- Restriction of sheaves to the closed subset `Z`, as sheaves on the whole space: the cokernel
of the counit `j_! j^* F ⟶ F`, where `j` is the inclusion of the complement of `Z`. -/
noncomputable def restrictToClosedFunctor : X.Sheaf A ⥤ X.Sheaf A :=
  cokernel (Z.compl.extendByZeroAdjunction A).counit

/-- The quotient map from a sheaf to its restriction to the closed subset `Z`. -/
noncomputable def restrictToClosedπ : 𝟭 (X.Sheaf A) ⟶ Z.restrictToClosedFunctor A :=
  cokernel.π (Z.compl.extendByZeroAdjunction A).counit

/-- The quotient map from a sheaf to its restriction to `Z` is an epimorphism. -/
instance epi_restrictToClosedπ_app (F : X.Sheaf A) : Epi ((Z.restrictToClosedπ A).app F) := by
  have : Epi (Z.restrictToClosedπ A) :=
    inferInstanceAs (Epi (cokernel.π (Z.compl.extendByZeroAdjunction A).counit))
  exact (NatTrans.epi_iff_epi_app _).1 this F

/-- The quotient map to the restriction to `Z` is natural in the sheaf. -/
@[reassoc (attr := simp)]
theorem restrictToClosedπ_app_comp_map {F G : X.Sheaf A} (f : F ⟶ G) :
    (Z.restrictToClosedπ A).app F ≫ (Z.restrictToClosedFunctor A).map f =
      f ≫ (Z.restrictToClosedπ A).app G :=
  ((Z.restrictToClosedπ A).naturality f).symm

/-- The composite `j_! j^* F ⟶ F ⟶ Z.restrictToClosedFunctor A F` is zero. -/
@[reassoc (attr := simp)]
theorem extendByZeroAdjunction_counit_app_comp_restrictToClosedπ_app (F : X.Sheaf A) :
    (Z.compl.extendByZeroAdjunction A).counit.app F ≫ (Z.restrictToClosedπ A).app F = 0 :=
  NatTrans.congr_app (cokernel.condition (Z.compl.extendByZeroAdjunction A).counit) F

/-- `F ⟶ Z.restrictToClosedFunctor A F` is a cokernel of the counit `j_! j^* F ⟶ F`. -/
noncomputable def isColimitRestrictToClosed (F : X.Sheaf A) :
    IsColimit (CokernelCofork.ofπ _
      (Z.extendByZeroAdjunction_counit_app_comp_restrictToClosedπ_app A F)) :=
  CokernelCofork.mapIsColimit _ (cokernelIsCokernel (Z.compl.extendByZeroAdjunction A).counit)
    ((evaluation _ _).obj F)

/-- Factor a map vanishing on the extension by zero through the closed restriction. -/
noncomputable def restrictToClosedDesc {F G : X.Sheaf A} (f : F ⟶ G)
    (hf : (Z.compl.extendByZeroAdjunction A).counit.app F ≫ f = 0) :
    (Z.restrictToClosedFunctor A).obj F ⟶ G :=
  (CokernelCofork.IsColimit.desc' (Z.isColimitRestrictToClosed A F) f hf).val

/-- The factorization through the closed restriction recovers the original map. -/
@[reassoc (attr := simp)]
theorem restrictToClosedπ_app_comp_restrictToClosedDesc {F G : X.Sheaf A} (f : F ⟶ G)
    (hf : (Z.compl.extendByZeroAdjunction A).counit.app F ≫ f = 0) :
    (Z.restrictToClosedπ A).app F ≫ Z.restrictToClosedDesc A f hf = f :=
  (CokernelCofork.IsColimit.desc' (Z.isColimitRestrictToClosed A F) f hf).property

end Cokernel

/-- The short complex `0 ⟶ j_! j^* F ⟶ F ⟶ Z.restrictToClosedFunctor A F ⟶ 0` is short exact. -/
theorem shortExact_restrictToClosedFunctor (A : Type*) [Category* A] [Abelian A]
    [HasSheafify (Opens.grothendieckTopology X) A] (F : X.Sheaf A) :
    (ShortComplex.mk _ _
      (Z.extendByZeroAdjunction_counit_app_comp_restrictToClosedπ_app A F)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (Z.isColimitRestrictToClosed A F)

section Stalks

variable (A : Type*) [Category.{u} A] [HasZeroMorphisms A] [HasColimits A]
  [HasWeakSheafify (Opens.grothendieckTopology X) A]

/-- The stalks of the restriction to `Z` vanish outside `Z`. -/
theorem isZero_stalk_restrictToClosedFunctor_obj (F : X.Sheaf A) {x : X} (hx : x ∉ Z) :
    IsZero (((Z.restrictToClosedFunctor A).obj F).presheaf.stalk x) := by
  classical
  have : HasZeroObject A := hasZeroObject_of_hasInitial_object
  let G := TopCat.Sheaf.forget A X ⋙ TopCat.Presheaf.stalkFunctor A x
  have : G.IsLeftAdjoint := (stalkSkyscraperSheafAdjunction x).isLeftAdjoint
  have : IsIso (G.map ((Z.compl.extendByZeroAdjunction A).counit.app F)) :=
    Z.compl.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app F hx
  exact CokernelCofork.IsColimit.isZero_of_epi
    (CokernelCofork.mapIsColimit _ (Z.isColimitRestrictToClosed A F) G)

/-- At a point of `Z`, the quotient map to the restriction to `Z` is an isomorphism of stalks. -/
theorem isIso_stalkFunctor_map_restrictToClosedπ_app (F : X.Sheaf A) {x : X} (hx : x ∈ Z) :
    IsIso ((TopCat.Presheaf.stalkFunctor A x).map ((Z.restrictToClosedπ A).app F).hom) := by
  classical
  have : HasZeroObject A := hasZeroObject_of_hasInitial_object
  let G := TopCat.Sheaf.forget A X ⋙ TopCat.Presheaf.stalkFunctor A x
  have : G.IsLeftAdjoint := (stalkSkyscraperSheafAdjunction x).isLeftAdjoint
  have h : G.map ((Z.compl.extendByZeroAdjunction A).counit.app F) = 0 :=
    (Z.compl.isZero_stalk_extendByZero_obj (Z.compl.sheafRestrict.obj F)
      (not_not_intro hx)).eq_of_src _ _
  exact CokernelCofork.IsColimit.isIso_π _
    (CokernelCofork.mapIsColimit _ (Z.isColimitRestrictToClosed A F) G) h

end Stalks

end TopologicalSpace.Closeds
