/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Over.Extension
public import TauCeti.Topology.Sheaves.ExtensionByZero
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction

/-!
# Support and extension by zero

For abelian sheaves, the counit of extension by zero from an open subset is invertible
exactly when the stalks outside the open vanish
(`TopologicalSpace.Opens.isIso_extendByZeroAdjunction_counit_app_iff`).
For an object of the derived category, with exact extension and restriction, the criterion
applies to every homology sheaf
(`TopologicalSpace.Opens.isIso_mapDerivedCategory_extendByZeroAdjunction_counit_app_iff`).

## References

* P. Scholze, *Étale cohomology of diamonds*, Lemma 19.4, for the support hypothesis.
* Mathlib, `AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso`, for the comparison
  of stalks under restriction.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat.Presheaf DerivedCategory

universe u w₁ w₂

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} (U : Opens X)

/-- The extension-by-zero counit at an abelian sheaf is invertible exactly when its
stalks outside the open vanish. -/
lemma isIso_extendByZeroAdjunction_counit_app_iff (F : X.Sheaf AddCommGrpCat.{u}) :
    IsIso ((U.extendByZeroAdjunction _).counit.app F) ↔
      ∀ x : X, x ∉ U → IsZero (F.presheaf.stalk x) := by
  rw [isIso_iff_stalkFunctor_map_iso]
  constructor
  · intro h x hx
    let _ := h x
    exact (U.isZero_stalk_extendByZero_obj (U.sheafRestrict.obj F) hx).of_iso
      (asIso ((stalkFunctor _ x).map ((U.extendByZeroAdjunction _).counit.app F).hom)).symm
  · intro h x
    by_cases hx : x ∈ U
    · -- The counit becomes invertible on restriction, hence on stalks in the open.
      -- Keep the local argument here until the stalk lemma in #72145 is available.
      let y : U := ⟨x, hx⟩
      let h : Topology.IsOpenEmbedding (TopCat.ofHom (X := TopCat.of U) (Y := X)
          ⟨Subtype.val, continuous_subtypeVal⟩) := U.isOpenEmbedding
      have := Functor.initial_of_adjunction (h.adjunctionNhds (y : TopCat.of U))
      -- Restriction precomposes with the open embedding's functor on opens.
      -- On neighbourhoods the opposite of this functor is final.
      let e : U.sheafRestrict ⋙
          TopCat.Sheaf.forget AddCommGrpCat (TopCat.of U) ⋙
          stalkFunctor (X := TopCat.of U) _ y ≅
          TopCat.Sheaf.forget AddCommGrpCat X ⋙ stalkFunctor _ x :=
        (TopCat.Sheaf.forget AddCommGrpCat X ⋙
          (Functor.whiskeringLeft (OpenNhds x)ᵒᵖ (Opens X)ᵒᵖ AddCommGrpCat).obj
            (OpenNhds.inclusion x).op).isoWhiskerLeft
              (Functor.Final.colimIso (h.functorNhds (y : TopCat.of U)).op)
      let adj := U.extendByZeroAdjunction AddCommGrpCat.{u}
      have : IsIso (U.sheafRestrict.map (adj.counit.app F)) := by
        have hc : IsIso (adj.unit.app (U.sheafRestrict.obj F) ≫
            U.sheafRestrict.map (adj.counit.app F)) := by
          rw [adj.right_triangle_components]
          exact IsIso.id _
        exact IsIso.of_isIso_comp_left (adj.unit.app (U.sheafRestrict.obj F)) _
      exact (NatIso.isIso_map_iff e (adj.counit.app F)).mp
        (Functor.map_isIso (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of U) ⋙
          stalkFunctor (X := TopCat.of U) _ y) (U.sheafRestrict.map (adj.counit.app F)))
    · exact (U.isZero_stalk_extendByZero_obj (U.sheafRestrict.obj F) hx).isIso (h x hx) _

variable [HasDerivedCategory.{w₁} ((TopCat.of U).Sheaf AddCommGrpCat.{u})]
  [HasDerivedCategory.{w₂} (X.Sheaf AddCommGrpCat.{u})]
  [(U.extendByZero AddCommGrpCat.{u}).Additive]
  [PreservesFiniteLimits (U.extendByZero AddCommGrpCat.{u})]
  [PreservesFiniteColimits (U.extendByZero AddCommGrpCat.{u})]
  [(U.sheafRestrict (C := AddCommGrpCat.{u})).Additive]
  [PreservesFiniteLimits (U.sheafRestrict (C := AddCommGrpCat.{u}))]
  [PreservesFiniteColimits (U.sheafRestrict (C := AddCommGrpCat.{u}))]

/-- For exact extension by zero and restriction, the derived counit is invertible at
`K` exactly when every homology sheaf of `K` has zero stalks outside the open. -/
lemma isIso_mapDerivedCategory_extendByZeroAdjunction_counit_app_iff
    (K : DerivedCategory (X.Sheaf AddCommGrpCat.{u})) :
    IsIso ((U.extendByZeroAdjunction _).mapDerivedCategory.counit.app K) ↔
      ∀ (n : ℤ) (x : X), x ∉ U →
        IsZero (((homologyFunctor _ n).obj K).presheaf.stalk x) := by
  rw [Adjunction.isIso_mapDerivedCategory_counit_app_iff]
  exact forall_congr' fun n ↦ U.isIso_extendByZeroAdjunction_counit_app_iff _

end TopologicalSpace.Opens

