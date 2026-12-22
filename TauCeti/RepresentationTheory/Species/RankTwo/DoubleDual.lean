/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwo.Classes

/-!
# Representations of the mixed double dual

Evaluation identifies a left-finite arrow with the right dual of its left dual.
Tensoring this isomorphism with the source space transports representations without
changing either vertex space. This allows right-dual reflection to be used backwards
in the finite dualization argument of Dowbor, Ringel and Simson, *Hereditary artinian
rings of finite representation type*, Proposition 1, p. 233.
-/

public section

open CategoryTheory TauCeti.BalancedTensorProduct

universe u

namespace TauCeti.Species.Arrow

variable {M : Arrow.{u}} (h : M.FiniteLeft)

local notation "N" => M.leftDual.rightDual
local notation "hd" => M.leftDual.finiteLeft_rightDual_iff.mpr (M.finiteRight_leftDual_iff.mpr h)

attribute [local instance 100] BalancedTensorProduct.leftModule

private noncomputable def doubleDualTensorEquiv (X : FGModuleCat.{u} M.right) :
    (M.tensorFunctor h).obj X ≃ₗ[M.left] ((N).tensorFunctor hd).obj X := by
  let e := M.leftRightIso h
  letI : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
  letI : SMulCommClass M.left M.rightᵐᵒᵖ (N).carrier := (N).commute
  let t := BalancedTensorProduct.congr (A := M.right) e.map.toIntLinearEquiv
    (LinearEquiv.refl ℤ X) (fun b m ↦ by simpa [e] using e.map_right b m) (fun _ _ ↦ rfl)
  exact t.toAddEquiv.toLinearEquiv
    (congr_smul_left M.left _ _ _ _ (fun a m ↦ by simpa [e] using e.map_left a m))

/-- Evaluation induces a natural isomorphism on tensor functors. -/
noncomputable def doubleDualTensorIso :
    M.tensorFunctor h ≅ (N).tensorFunctor hd :=
  NatIso.ofComponents (fun X ↦ (doubleDualTensorEquiv h X).toFGModuleCatIso) (by
    intro X Y f
    let : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
    refine FGModuleCat.hom_ext (LinearMap.restrictScalars_injective ℤ ?_)
    refine BalancedTensorProduct.hom_ext fun m x ↦ ?_
    -- Unbundle the components of the natural transformation on a pure tensor.
    change doubleDualTensorEquiv h Y (((M.tensorFunctor h).map f).hom.hom (tmul ℤ M.right m x)) =
      (((N).tensorFunctor hd).map f).hom.hom (doubleDualTensorEquiv h X (tmul ℤ M.right m x))
    have ht (Z : FGModuleCat.{u} M.right) (z : Z) :
        doubleDualTensorEquiv h Z (tmul ℤ M.right m z) =
          tmul ℤ M.right ((M.leftRightIso h).map m) z :=
      congr_tmul _ _ _ _ m z
    rw [tensorFunctor_map_tmul, ht, ht, tensorFunctor_map_tmul])

/-- On a pure tensor the isomorphism evaluates the arrow component. -/
@[simp↓]
theorem doubleDualTensorIso_hom_tmul (X : FGModuleCat.{u} M.right) (m : M.carrier) (x : X) :
    letI : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
    ((doubleDualTensorIso h).hom.app X).hom.hom (tmul ℤ M.right m x) =
      tmul ℤ M.right ((M.leftRightIso h).map m) x := by
  let : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
  exact congr_tmul _ _ _ _ m x

/-- Replacing the arrow by the right dual of its left dual preserves the classes
of indecomposable representations. -/
noncomputable def doubleDualIndecomposableEquiv :
    M.IndecomposableClasses h ≃ (N).IndecomposableClasses hd := by
  let e := Comma.mapLeftIso (𝟭 _) (doubleDualTensorIso h)
  let P : ObjectProperty (Comma ((N).tensorFunctor hd) (𝟭 _)) := Indecomposable
  letI : P.IsClosedUnderIsomorphisms := ⟨fun i hi ↦ Indecomposable.of_iso hi i⟩
  exact (e.congrFullSubcategory (Q := P) (P := Indecomposable)
    (funext fun X ↦ propext (e.indecomposable_functor_obj_iff X))).skeletonIsoCat.objEquiv

end TauCeti.Species.Arrow
