/-
Copyright (c) 2026 Han Jiadong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Han Jiadong
-/
module

public import Mathlib.CategoryTheory.Abelian.Exact
public import TauCeti.Topology.Sheaves.ExtensionByZero

/-!
# Restriction of a sheaf to a closed subset

For a closed subset `Z` of a topological space `X` with open complement `U`, and a sheaf `F` with
values in an abelian category, this file forms the cokernel of the counit of the adjunction between
extension by zero from `U` and restriction to `U`. When the category is concrete and its forgetful
functor preserves limits and filtered colimits and reflects isomorphisms, the counit is a
monomorphism, so the two maps form a short exact sequence, and the cokernel agrees with `F` on the
stalks at points of `Z` and has zero stalks elsewhere.

## Main declarations

* `TopologicalSpace.Closeds.restrictToClosedFunctor`: the functor `F ↦ coker(j_! j^* F ⟶ F)`.
* `TopologicalSpace.Closeds.restrictToClosedπ`: the quotient map `F ⟶ coker(j_! j^* F ⟶ F)`.
* `TopologicalSpace.Opens.mono_extendByZeroAdjunction_counit_app`: the counit is a monomorphism.
* `TopologicalSpace.Closeds.isZero_stalk_restrictToClosed_obj` and
  `TopologicalSpace.Closeds.isIso_stalkFunctor_map_restrictToClosedπ_app`: the stalks.

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 20.8.
* R. Hartshorne, *Algebraic Geometry*, Exercise II.1.19.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u v

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} (U : Opens X) {A : Type v} [Category.{u} A] [HasColimits A]
  [((Opens.grothendieckTopology X).overPullback A U).IsRightAdjoint]
  {FA : A → A → Type*} {CA : A → Type u} [∀ a b, FunLike (FA a b) (CA a) (CA b)]
  [ConcreteCategory A FA] [PreservesFilteredColimits (forget A)]

/-- At a point of `U`, the counit of extension by zero induces an isomorphism of stalks. -/
theorem isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app
    [(forget A).ReflectsIsomorphisms] (F : X.Sheaf A) {x : X} (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor A x).map
      ((U.extendByZeroAdjunction A).counit.app F).hom) := by
  set c := (U.extendByZeroAdjunction A).counit.app F
  -- the restriction of the counit to `U` is inverse to the unit
  have : IsIso (U.sheafRestrict.map c) :=
    IsIso.of_isIso_fac_left ((U.extendByZeroAdjunction A).right_triangle_components F)
  have hW : ∀ W : Opens X, W ≤ U → Function.Bijective (c.hom.app (op W)) := by
    intro W hWU
    obtain ⟨V, rfl⟩ : ∃ V : Opens U, U.isOpenEmbedding.isOpenMap.functor.obj V = W :=
      ⟨(Opens.map U.inclusion').obj W, by
        ext y
        exact ⟨fun ⟨_, hz, h⟩ ↦ h ▸ hz, fun hy ↦ ⟨⟨y, hWU hy⟩, hy, rfl⟩⟩⟩
    have : IsIso (c.hom.app (op (U.isOpenEmbedding.isOpenMap.functor.obj V))) :=
      inferInstanceAs (IsIso ((U.sheafRestrict.map c).hom.app (op V)))
    exact ConcreteCategory.bijective_of_isIso _
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun s t h ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ s
    obtain ⟨W, hxW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply] at h
    obtain ⟨Y, hxY, iV, iW, h⟩ := F.presheaf.germ_eq x hxV hxW _ _ h
    let i : Y ⊓ U ⟶ Y := homOfLE inf_le_left
    have h' := (hW (Y ⊓ U) inf_le_right).1 (a₁ := ((U.extendByZero A).obj
        (U.sheafRestrict.obj F)).presheaf.map (i ≫ iV).op s)
      (a₂ := ((U.extendByZero A).obj (U.sheafRestrict.obj F)).presheaf.map (i ≫ iW).op t) (by
        refine (NatTrans.naturality_apply c.hom (i ≫ iV).op s).trans
          (Eq.trans ?_ (NatTrans.naturality_apply c.hom (i ≫ iW).op t).symm)
        simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
        exact congrArg _ h)
    have hxYU : x ∈ Y ⊓ U := ⟨hxY, hx⟩
    exact (TopCat.Presheaf.germ_res_apply _ (i ≫ iV) x hxYU s).symm.trans
      ((congrArg _ h').trans (TopCat.Presheaf.germ_res_apply _ (i ≫ iW) x hxYU t))
  · obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ s
    obtain ⟨t, ht⟩ := (hW (V ⊓ U) inf_le_right).2
      (F.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s)
    refine ⟨((U.extendByZero A).obj (U.sheafRestrict.obj F)).presheaf.germ (V ⊓ U) x ⟨hxV, hx⟩ t,
      ?_⟩
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x ⟨hxV, hx⟩ c.hom t).trans ?_
    exact (congrArg _ ht).trans
      (TopCat.Presheaf.germ_res_apply _ (homOfLE inf_le_left) x ⟨hxV, hx⟩ s)

/-- The counit `j_! j^* F ⟶ F` of extension by zero from an open subset is a monomorphism. -/
instance mono_extendByZeroAdjunction_counit_app [HasLimits A] [PreservesLimits (forget A)]
    [(forget A).ReflectsIsomorphisms] [HasZeroObject A] (F : X.Sheaf A) :
    Mono ((U.extendByZeroAdjunction A).counit.app F) := by
  rw [TopCat.Presheaf.mono_iff_stalk_mono]
  intro x
  by_cases hx : x ∈ U
  · have := U.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app F hx
    infer_instance
  · exact (U.isZero_stalk_extendByZero_obj (U.sheafRestrict.obj F) hx).mono _

end TopologicalSpace.Opens

namespace TopologicalSpace.Closeds

variable {X : TopCat.{u}} (Z : Closeds X) (A : Type v) [Category.{u} A] [Abelian A]
  [((Opens.grothendieckTopology X).overPullback A Z.compl).IsRightAdjoint]

/-- Restriction of sheaves to the closed subset `Z`, as sheaves on the whole space: the cokernel
of the counit `j_! j^* F ⟶ F`, where `j` is the inclusion of the complement of `Z`. -/
noncomputable def restrictToClosedFunctor [HasSheafify (Opens.grothendieckTopology X) A] :
    X.Sheaf A ⥤ X.Sheaf A :=
  cokernel (Z.compl.extendByZeroAdjunction A).counit

variable [HasSheafify (Opens.grothendieckTopology X) A]

/-- The quotient map from a sheaf to its restriction to the closed subset `Z`. -/
noncomputable def restrictToClosedπ : 𝟭 (X.Sheaf A) ⟶ Z.restrictToClosedFunctor A :=
  cokernel.π (Z.compl.extendByZeroAdjunction A).counit

instance epi_restrictToClosedπ_app (F : X.Sheaf A) : Epi ((Z.restrictToClosedπ A).app F) := by
  have : Epi (Z.restrictToClosedπ A) :=
    inferInstanceAs (Epi (cokernel.π (Z.compl.extendByZeroAdjunction A).counit))
  exact (NatTrans.epi_iff_epi_app _).1 this F

@[reassoc (attr := simp)]
theorem extendByZeroAdjunction_counit_app_restrictToClosedπ_app (F : X.Sheaf A) :
    (Z.compl.extendByZeroAdjunction A).counit.app F ≫ (Z.restrictToClosedπ A).app F = 0 :=
  NatTrans.congr_app (cokernel.condition (Z.compl.extendByZeroAdjunction A).counit) F

/-- `F ⟶ Z.restrictToClosedFunctor A F` is a cokernel of the counit `j_! j^* F ⟶ F`. -/
noncomputable def isColimitRestrictToClosed (F : X.Sheaf A) :
    IsColimit (CokernelCofork.ofπ _
      (Z.extendByZeroAdjunction_counit_app_restrictToClosedπ_app A F)) :=
  CokernelCofork.mapIsColimit _ (cokernelIsCokernel (Z.compl.extendByZeroAdjunction A).counit)
    ((evaluation _ _).obj F)

variable [HasColimits A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory A FA]
  [PreservesFilteredColimits (forget A)]

/-- The short complex `0 ⟶ j_! j^* F ⟶ F ⟶ Z.restrictToClosedFunctor A F ⟶ 0` is short exact. -/
theorem shortExact_restrictToClosedFunctor [HasLimits A] [PreservesLimits (forget A)]
    [(forget A).ReflectsIsomorphisms] (F : X.Sheaf A) :
    (ShortComplex.mk _ _
      (Z.extendByZeroAdjunction_counit_app_restrictToClosedπ_app A F)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (Z.isColimitRestrictToClosed A F)

/-- The stalks of the restriction to `Z` vanish outside `Z`. -/
theorem isZero_stalk_restrictToClosed_obj [(forget A).ReflectsIsomorphisms] (F : X.Sheaf A)
    {x : X} (hx : x ∉ Z) : IsZero (((Z.restrictToClosedFunctor A).obj F).presheaf.stalk x) := by
  classical
  let G := TopCat.Sheaf.forget A X ⋙ TopCat.Presheaf.stalkFunctor A x
  have : G.IsLeftAdjoint := (stalkSkyscraperSheafAdjunction x).isLeftAdjoint
  have : IsIso (G.map ((Z.compl.extendByZeroAdjunction A).counit.app F)) :=
    Z.compl.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app F hx
  have : Epi (G.map ((Z.compl.extendByZeroAdjunction A).counit.app F)) := IsIso.epi_of_iso _
  exact CokernelCofork.IsColimit.isZero_of_epi
    (CokernelCofork.mapIsColimit _ (Z.isColimitRestrictToClosed A F) G)

/-- At a point of `Z`, the quotient map to the restriction to `Z` is an isomorphism of stalks. -/
theorem isIso_stalkFunctor_map_restrictToClosedπ_app (F : X.Sheaf A) {x : X} (hx : x ∈ Z) :
    IsIso ((TopCat.Presheaf.stalkFunctor A x).map ((Z.restrictToClosedπ A).app F).hom) := by
  classical
  let G := TopCat.Sheaf.forget A X ⋙ TopCat.Presheaf.stalkFunctor A x
  have : G.IsLeftAdjoint := (stalkSkyscraperSheafAdjunction x).isLeftAdjoint
  have h : G.map ((Z.compl.extendByZeroAdjunction A).counit.app F) = 0 :=
    (Z.compl.isZero_stalk_extendByZero_obj (Z.compl.sheafRestrict.obj F)
      (not_not_intro hx)).eq_of_src _ _
  exact CokernelCofork.IsColimit.isIso_π _
    (CokernelCofork.mapIsColimit _ (Z.isColimitRestrictToClosed A F) G) h

end TopologicalSpace.Closeds
