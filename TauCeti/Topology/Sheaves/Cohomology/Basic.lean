/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.Topology.Sheaves.ClosedEmbedding
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Topology.Sheaves.Functors

/-!
# Cohomology of pushforward from a closed subspace

For a closed embedding `f : X ⟶ Y`, the cohomology of `f_* F` over an open `U`
of `Y` is naturally isomorphic to the cohomology of `F` over `f⁻¹(U)`.
The comparison uses Mathlib's `CategoryTheory.Adjunction.extEquiv` for the exact
inverse-image/direct-image adjunction, and identifies the first Ext argument by the
comparison `CategoryTheory.Functor.freeYonedaSheafToSheafPullback` of free abelian sheaves.
On classes it is inverse image followed by the counit `f⁻¹ f_* F ⟶ F`
(`TopCat.Hom.cohomologyPushforwardIso_hom_apply`).

## References

* R. Hartshorne, *Algebraic Geometry*, III, Lemma 2.10.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite _root_.Topology
open TauCeti.CategoryTheory

namespace TauCeti.Topology

universe u

noncomputable section

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- Inverse image takes the free abelian sheaf on `U` to the free abelian sheaf on `f⁻¹(U)`: the
inverse of the comparison `CategoryTheory.Functor.freeYonedaSheafToSheafPullback` for
`Opens.map f`. -/
def pullbackFreeYonedaIso (U : Opens Y) :
    (TopCat.Sheaf.pullback AddCommGrpCat f).obj
        ((freeYonedaSheafFunctor (Opens.grothendieckTopology Y)).obj U) ≅
      (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj ((Opens.map f).obj U) :=
  (asIso (((Opens.map f).freeYonedaSheafToSheafPullback (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X)).app U)).symm

/-- Cohomology over `U` of the direct image from a closed subspace is cohomology over
`f⁻¹(U)`, naturally in the coefficient sheaf. -/
def cohomologyPushforwardNatIso (hf : IsClosedEmbedding f) (n : ℕ) (U : Opens Y) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙
        _root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology Y) n ⋙
          (evaluation (Opens Y)ᵒᵖ AddCommGrpCat.{u}).obj (op U) ≅
      _root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ((Opens.map f).obj U)) := by
  haveI := preservesFiniteColimits_pushforward_of_isClosedEmbedding f hf
  rw [cohomologyPresheafFunctor_eq, cohomologyPresheafFunctor_eq]
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  exact NatIso.ofComponents (fun F ↦ (adj.extEquiv.{u, u} (n := n)).symm.toAddCommGrpIso)
      (by
        intro F G α
        ext x
        exact adj.extEquiv_symm_naturality_right₀.{u, u} x α) ≪≫
    (@Abelian.extFunctor (X.Sheaf AddCommGrpCat.{u}) _ _
      (IsGrothendieckAbelian.hasExt _) n).mapIso (pullbackFreeYonedaIso f U).symm.op

/-- The cohomology of a pushed-forward abelian sheaf along a closed embedding agrees
with the original cohomology over the inverse-image open. -/
def cohomologyPushforwardIso (hf : IsClosedEmbedding f)
    (F : X.Sheaf AddCommGrpCat.{u}) (n : ℕ) (U : Opens Y) :
    _root_.CategoryTheory.Sheaf.H'.{u}
        ((TopCat.Sheaf.pushforward AddCommGrpCat f).obj F) n U ≅
      _root_.CategoryTheory.Sheaf.H'.{u} F n ((Opens.map f).obj U) :=
  (cohomologyPushforwardNatIso f hf n U).app F

/-- The coefficientwise comparison is the component of the natural comparison. -/
@[simp]
lemma cohomologyPushforwardNatIso_app (hf : IsClosedEmbedding f)
    (F : X.Sheaf AddCommGrpCat.{u}) (n : ℕ) (U : Opens Y) :
    (cohomologyPushforwardNatIso f hf n U).app F =
      cohomologyPushforwardIso f hf F n U :=
  (rfl)

@[simp]
lemma cohomologyPushforwardNatIso_hom_app (hf : IsClosedEmbedding f)
    (F : X.Sheaf AddCommGrpCat.{u}) (n : ℕ) (U : Opens Y) :
    (cohomologyPushforwardNatIso f hf n U).hom.app F =
      (cohomologyPushforwardIso f hf F n U).hom :=
  (rfl)

/-- The cohomology comparison is inverse image of cohomology classes along `f`, followed by the map
induced by the counit `f⁻¹ f_* F ⟶ F`. -/
lemma _root_.TopCat.Hom.cohomologyPushforwardIso_hom_apply (hf : IsClosedEmbedding f)
    (F : X.Sheaf AddCommGrpCat.{u}) (n : ℕ) (U : Opens Y)
    (x : _root_.CategoryTheory.Sheaf.H'.{u}
      ((TopCat.Sheaf.pushforward AddCommGrpCat f).obj F) n U) :
    (cohomologyPushforwardIso f hf F n U).hom x =
      ((_root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor
          (Opens.grothendieckTopology X) n).map
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).counit.app F)).app
          (op ((Opens.map f).obj U))
        (_root_.CategoryTheory.Sheaf.H'.pullback
          ((Opens.map f).sheafPullback AddCommGrpCat.{u} (Opens.grothendieckTopology Y)
            (Opens.grothendieckTopology X))
          ((Opens.map f).freeYonedaSheafToSheafPullback _ _)
          ((TopCat.Sheaf.pushforward AddCommGrpCat f).obj F) n (𝟙 _) x) := by
  have := preservesFiniteColimits_pushforward_of_isClosedEmbedding f hf
  have : PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) :=
    TopCat.Hom.preservesFiniteLimits_sheafPullback f
  have : (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).Additive :=
    Functor.additive_of_preserves_binary_products _
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  let c := (Opens.map f).freeYonedaSheafToSheafPullback (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X)
  -- On `Ext`, the comparison is by definition `adj.extEquiv.symm`, precomposed with
  -- `ℤ[f⁻¹ U] ⟶ f⁻¹ ℤ[U]`.
  have h : F.H'AddEquivExt n _ ((cohomologyPushforwardIso f hf F n U).hom x) =
      (Abelian.Ext.mk₀ (c.app U)).comp (adj.extEquiv.symm
        (((TopCat.Sheaf.pushforward AddCommGrpCat f).obj F).H'AddEquivExt n U x))
          (zero_add n) := rfl
  rw [_root_.CategoryTheory.Sheaf.H'.pullback_apply, CategoryTheory.Functor.map_id,
    Category.id_comp]
  apply (F.H'AddEquivExt n _).injective
  refine (h.trans (congrArg (fun z ↦ (Abelian.Ext.mk₀ (c.app U)).comp z (zero_add n))
    (adj.extEquiv_symm_apply _))).trans (Eq.trans ?_
      (_root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor_map_app_apply _ _ _ _).symm)
  -- `Sheaf.H'AddEquivExt` is the identity, so both sides compose the same three `Ext` classes.
  exact (Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

/-- The cohomology comparison commutes with maps of coefficient sheaves. -/
@[reassoc]
lemma cohomologyPushforwardIso_naturality (hf : IsClosedEmbedding f)
    {F G : X.Sheaf AddCommGrpCat.{u}} (α : F ⟶ G) (n : ℕ) (U : Opens Y) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙
        _root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology Y) n ⋙
          (evaluation (Opens Y)ᵒᵖ AddCommGrpCat.{u}).obj (op U)).map α ≫
        (cohomologyPushforwardIso f hf G n U).hom =
      (cohomologyPushforwardIso f hf F n U).hom ≫
        (_root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
          (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ((Opens.map f).obj U))).map α :=
  (cohomologyPushforwardNatIso f hf n U).hom.naturality α

end

end TauCeti.Topology
