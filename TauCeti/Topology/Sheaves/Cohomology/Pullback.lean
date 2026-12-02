/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import TauCeti.Topology.Sheaves.Functors
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

/-!
# Inverse image on the cohomology of abelian sheaves over the top open

Let `f : X ⟶ Y` be a continuous map. The inverse image functor `f⁻¹` from abelian sheaves on `Y`
to abelian sheaves on `X` is exact, and it carries the constant sheaf `ℤ` on `Y` to the constant
sheaf `ℤ` on `X` (`CategoryTheory.Functor.sheafPullbackConstantSheafIso`, as `Opens.map f` is
final). Since `Hⁿ(Y, F)` is `Extⁿ(ℤ, F)` (Mathlib's `CategoryTheory.Sheaf.H`), the site-level
pullback `CategoryTheory.Sheaf.H.pullback` along `f⁻¹` and the inverse of this identification is
the canonical map `Hⁿ(Y, F) →+ Hⁿ(X, f⁻¹ F)`. Its naturality in `F`, its compatibility with the
connecting maps of short exact sequences and its description in degree zero by the unit
`F ⟶ f_* f⁻¹ F` are `CategoryTheory.Sheaf.H.pullback_naturality`,
`CategoryTheory.Sheaf.H.pullback_δ` and `CategoryTheory.Sheaf.H.equiv₀_pullback_sheafPullback`.

This file compares it with the pullback `CategoryTheory.Sheaf.H'.pullback` on the cohomology
over the top open, along the comparison `Functor.freeYonedaSheafToSheafPullback` of free sheaves.

## Main declarations

* `TopCat.Hom.cohomologyPresheafObjIsoH_hom_pullback`: under the terminal-open comparison
  `CategoryTheory.Sheaf.cohomologyPresheafObjIsoH`, pullback on the cohomology over the top open
  agrees with pullback on the cohomology of the whole space.

## References

* R. Hartshorne, *Algebraic Geometry*, Section III.1 (universal δ-functors) and Exercise III.8.1.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite Abelian

namespace TopCat.Hom

universe u

noncomputable section

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

private lemma freeYonedaSheafIsoConstant_inv_comp_pullback :
    (isTerminalTop.freeYonedaSheafIsoConstant
        (J := Opens.grothendieckTopology X)).inv ≫
      ((Opens.map f).freeYonedaSheafToSheafPullback
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).app ⊤ =
    ((Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv ≫
      ((Opens.map f).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).map
        (isTerminalTop.freeYonedaSheafIsoConstant
          (J := Opens.grothendieckTopology Y)).inv := by
  apply ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
    isTerminalTop).homEquiv _ _).injective
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
  refine (isTerminalTop.freeYonedaSheafSectionsEquiv_inv_comp
    (J := Opens.grothendieckTopology X) _ _).trans ?_
  refine (Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) (Opens.map f) ⊤).trans ?_
  have h := isTerminalTop.freeYonedaSheafSectionsEquiv_inv_comp
    (J := Opens.grothendieckTopology Y)
    ((TauCeti.CategoryTheory.freeYonedaSheafFunctor
      (Opens.grothendieckTopology Y)).obj ⊤) (𝟙 _)
  rw [Category.comp_id] at h
  have h' := (Opens.map f).constantSheafAdj_homEquiv_sheafPullbackConstantSheafIso_inv_comp_map
    (Opens.grothendieckTopology X) isTerminalTop isTerminalTop
    (isTerminalTop.freeYonedaSheafIsoConstant (J := Opens.grothendieckTopology Y)).inv
  -- Evaluation at one commutes with composing homomorphisms. The section functors and
  -- the free-sheaf comparison use different presentations of the preimage of the top open.
  exact (congrArg (fun s ↦
    (((Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).unit.app
        ((TauCeti.CategoryTheory.freeYonedaSheafFunctor
          (Opens.grothendieckTopology Y)).obj ⊤)).hom.app (op ⊤) s) h).symm.trans
    (congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv _) h').symm

/-- Pullback on cohomology over the top open agrees with pullback on cohomology of the
whole space (`CategoryTheory.Sheaf.H.pullback` along `f⁻¹` and the inverse of
`Functor.sheafPullbackConstantSheafIso`), under the terminal-object comparison. -/
lemma cohomologyPresheafObjIsoH_hom_pullback
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
    (n : ℕ) (x : CategoryTheory.Sheaf.H'.{u} F n ⊤) :
    ((((Opens.map f).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology X)).obj F).cohomologyPresheafObjIsoH n isTerminalTop).hom
      (CategoryTheory.Sheaf.H'.pullback
        ((Opens.map f).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))
        ((Opens.map f).freeYonedaSheafToSheafPullback
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)) F n
          (U := ⊤) (V := ⊤) (𝟙 (⊤ : Opens X)) x) =
      CategoryTheory.Sheaf.H.pullback
        ((Opens.map f).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))
        ((Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv F n
        ((F.cohomologyPresheafObjIsoH n isTerminalTop).hom x) := by
  -- Mathlib's cohomology carrier is a bundled abelian group. Use its Ext presentation
  -- so the extension-composition lemmas match without unfolding the group wrapper.
  change Ext ((TauCeti.CategoryTheory.freeYonedaSheafFunctor
    (Opens.grothendieckTopology Y)).obj ⊤) F n at x
  let pb := (Opens.map f).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let c := (Opens.map f).freeYonedaSheafToSheafPullback
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  -- Apply the computation equations as terms: the identity on the top open is also
  -- typed as a map to its preimage, and rewriting across those presentations fails.
  refine (CategoryTheory.Sheaf.cohomologyPresheafObjIsoH_hom_apply _ n isTerminalTop _).trans ?_
  refine (congrArg (fun y ↦ (Ext.mk₀ (isTerminalTop.freeYonedaSheafIsoConstant
    (J := Opens.grothendieckTopology X)).inv).comp y (zero_add n))
      (CategoryTheory.Sheaf.H'.pullback_apply pb c F n (𝟙 _) x)).trans ?_
  let d := ((Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
      (AddCommGrpCat.of (ULift.{u} ℤ))).inv
  refine Eq.trans ?_ (congrArg (CategoryTheory.Sheaf.H.pullback pb d F n)
    (CategoryTheory.Sheaf.cohomologyPresheafObjIsoH_hom_apply F n isTerminalTop x)).symm
  let eX := isTerminalTop.freeYonedaSheafIsoConstant (J := Opens.grothendieckTopology X)
  let eY := isTerminalTop.freeYonedaSheafIsoConstant (J := Opens.grothendieckTopology Y)
  let y := x.mapExactFunctor pb
  have hid : (TauCeti.CategoryTheory.freeYonedaSheafFunctor
      (Opens.grothendieckTopology X)).map (𝟙 ((Opens.map f).obj ⊤)) ≫ c.app ⊤ = c.app ⊤ := by
    exact (congrArg (· ≫ c.app ⊤)
      ((TauCeti.CategoryTheory.freeYonedaSheafFunctor
        (Opens.grothendieckTopology X)).map_id ((Opens.map f).obj ⊤))).trans
      (Category.id_comp _)
  have hs := (congrArg (eX.inv ≫ ·) hid).trans
    (f.freeYonedaSheafIsoConstant_inv_comp_pullback)
  refine (Ext.mk₀_comp_mk₀_assoc eX.inv _ y).trans ?_
  refine (congrArg (fun a ↦ (Ext.mk₀ a).comp y (zero_add n)) hs).trans ?_
  have hr := congrArg ((Ext.mk₀ d).comp · (zero_add n))
    (Ext.mapExactFunctor_comp pb (Ext.mk₀ eY.inv) x (zero_add n))
  have hm := congrArg (fun a ↦ (Ext.mk₀ d).comp (a.comp y (zero_add n)) (zero_add n))
    (Ext.mapExactFunctor_mk₀ pb eY.inv)
  exact (hr.trans (hm.trans (Ext.mk₀_comp_mk₀_assoc d (pb.map eY.inv) y))).symm.trans
    (CategoryTheory.Sheaf.H.pullback_apply pb d _).symm

end

end TopCat.Hom
