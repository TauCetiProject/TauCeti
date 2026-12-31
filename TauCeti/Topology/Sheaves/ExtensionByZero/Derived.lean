/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Over.Extension
public import TauCeti.Topology.Sheaves.ExtensionByZero
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction

/-!
# The derived counit of extension by zero

The extension by zero of the restriction of a complex recovers the complex in the derived
category exactly when its homology sheaves have zero stalks outside the open subset
(`TopologicalSpace.Opens.isIso_mapDerivedCategory_extendByZeroAdjunction_counit_app_iff`).
For the open complement of the special fibre in Scholze's *Étale cohomology of diamonds*,
Lemma 19.4, this turns the stalk hypothesis into a description by extension by zero.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace DerivedCategory

universe u w₁ w₂

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} (U : Opens X) {A : Type*} [Category.{u} A] [Abelian A]
  [HasLimits A] [HasColimits A]
  {FC : A → A → Type*} {CC : A → Type u} [∀ B D, FunLike (FC B D) (CC B) (CC D)]
  [instCC : ConcreteCategory.{u} A FC] [PreservesFilteredColimits (forget A)]
  [PreservesLimits (forget A)] [(forget A).ReflectsIsomorphisms]
  [HasSheafify (Opens.grothendieckTopology X) A]
  [HasSheafify (Opens.grothendieckTopology U) A]
  [HasDerivedCategory.{w₁} ((TopCat.of U).Sheaf A)]
  [HasDerivedCategory.{w₂} (X.Sheaf A)]

include instCC in
/-- The derived counit is invertible at `K` exactly when every homology sheaf of `K`
has zero stalks outside the open. -/
lemma isIso_mapDerivedCategory_extendByZeroAdjunction_counit_app_iff
    (K : DerivedCategory (X.Sheaf A)) :
    IsIso ((U.extendByZeroAdjunction _).mapDerivedCategory.counit.app K) ↔
      ∀ (n : ℤ) (x : X), x ∉ U →
        IsZero (((homologyFunctor _ n).obj K).presheaf.stalk x) := by
  rw [Adjunction.isIso_mapDerivedCategory_counit_app_iff]
  exact forall_congr' fun n ↦ U.isIso_extendByZeroAdjunction_counit_app_iff _

end TopologicalSpace.Opens
