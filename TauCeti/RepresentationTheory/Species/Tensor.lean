/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.RepresentationTheory.Species.BimoduleDual
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Pi

/-!
# Tensoring along a species arrow

An `(E,D)`-bimodule `M` sends a finite-dimensional left `D`-space `X` to the left
`E`-space `M ⊗[D] X`. A basis of `X` identifies the result with a finite product
of copies of `M`. Thus left finiteness of `M` suffices to define the functor on
finite-dimensional spaces. The balanced tensor product uses the underlying
abelian groups, so the endpoints need no common ground field. Evaluation identifies
this functor with tensoring along the mixed double dual of the arrow.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234.
-/

public section

namespace TauCeti.Species.Arrow

open CategoryTheory BalancedTensorProduct

universe u

variable (M : Arrow.{u})

attribute [local instance 100] BalancedTensorProduct.leftModule

private noncomputable def tensorEquivPi (X : FGModuleCat.{u} M.right) :
    BalancedTensorProduct ℤ M.right M.carrier X ≃ₗ[M.left]
      (Fin (Module.finrank M.right X) → M.carrier) := by
  -- Choose coordinates only to prove finiteness and compute dimension.
  let e := (Module.finBasis M.right X).equivFun
  let t := BalancedTensorProduct.congr (A := M.right) (LinearEquiv.refl ℤ M.carrier)
    (e.restrictScalars ℤ) (fun _ _ ↦ rfl) e.map_smul
  have ht (m : M.carrier) (x : X) : t (tmul ℤ M.right m x) = tmul ℤ M.right m (e x) :=
    congr_tmul _ _ _ _ m x
  refine (t ≪≫ₗ piRight ℤ M.right M.carrier _).toAddEquiv.toLinearEquiv ?_
  intro a z
  induction z using induction_on with
  | ht m x =>
    funext i
    simp [ht, smul_comm a]
  | ha z w hz hw => simp only [smul_add, map_add, hz, hw]

variable (h : M.FiniteLeft)

-- Let simplification identify the bundled carrier with the balanced tensor product.
/-- Tensor a finite-dimensional source space with the arrow bimodule, balancing
over the source division ring and acting on the left by the target division ring. -/
@[expose, instance_reducible]
def tensorFunctor : FGModuleCat.{u} M.right ⥤ FGModuleCat.{u} M.left where
  obj X := ⟨ModuleCat.of M.left (BalancedTensorProduct ℤ M.right M.carrier X), by
    have : Module.Finite M.left M.carrier := M.finiteLeft_def.mp h
    exact Module.Finite.equiv (M.tensorEquivPi X).symm⟩
  map f := ConcreteCategory.ofHom
    { (lTensor ℤ M.carrier f.hom.hom).toAddHom with
      map_smul' := by
        have he : lTensor ℤ M.carrier f.hom.hom =
            BalancedTensorProduct.map LinearMap.id (f.hom.hom.restrictScalars ℤ)
              (fun _ _ ↦ rfl) f.hom.hom.map_smul :=
          BalancedTensorProduct.hom_ext fun m x ↦ by
            rw [lTensor_tmul]
            symm
            apply map_tmul
        rw [he]
        exact map_smul_left M.left _ _ _ _ (fun _ _ ↦ rfl) }
  map_id _ := by
    refine FGModuleCat.hom_ext (LinearMap.restrictScalars_injective ℤ ?_)
    exact lTensor_id
  map_comp f g := by
    refine FGModuleCat.hom_ext (LinearMap.restrictScalars_injective ℤ ?_)
    exact lTensor_comp f.hom.hom g.hom.hom

/-- The tensor functor acts by tensoring the underlying linear map on the left. -/
@[simp]
theorem tensorFunctor_map_hom_apply {X Y : FGModuleCat.{u} M.right} (f : X ⟶ Y)
    (t : (M.tensorFunctor h).obj X) :
    ((M.tensorFunctor h).map f).hom.hom t = lTensor ℤ M.carrier f.hom.hom t :=
  rfl

/-- The tensor functor acts on the source-space factor of a pure tensor. -/
@[simp↓]
theorem tensorFunctor_map_tmul {X Y : FGModuleCat.{u} M.right} (f : X ⟶ Y)
    (m : M.carrier) (x : X) :
    ((M.tensorFunctor h).map f).hom.hom (tmul ℤ M.right m x) =
      tmul ℤ M.right m (f.hom.hom x) := by
  rw [tensorFunctor_map_hom_apply, lTensor_tmul]

/-- Tensoring along the arrow is additive on maps of source spaces. -/
instance : (M.tensorFunctor h).Additive where
  map_add {X Y f g} := by
    refine FGModuleCat.hom_ext (LinearMap.restrictScalars_injective ℤ ?_)
    -- After restricting scalars the bundled maps are precisely the two left tensor maps.
    change lTensor ℤ M.carrier (f.hom.hom + g.hom.hom) =
      lTensor ℤ M.carrier f.hom.hom + lTensor ℤ M.carrier g.hom.hom
    exact BalancedTensorProduct.hom_ext fun m x ↦ by simp [tmul_add]

/-- The target dimension is the left dimension of the arrow bimodule times
the source dimension. -/
@[simp]
theorem finrank_tensorFunctor_obj (X : FGModuleCat.{u} M.right) :
    Module.finrank M.left ((M.tensorFunctor h).obj X) =
      Module.finrank M.left M.carrier * Module.finrank M.right X := by
  have : Module.Finite M.left M.carrier := M.finiteLeft_def.mp h
  refine (M.tensorEquivPi X).finrank_eq.trans ?_
  simp [Module.finrank_pi_fintype, Nat.mul_comm]

variable {M}

local notation "N" => M.leftDual.rightDual
local notation "hd" => M.leftDual.finiteLeft_rightDual_iff.mpr (M.finiteRight_leftDual_iff.mpr h)

private noncomputable def leftRightTensorEquiv (X : FGModuleCat.{u} M.right) :
    (M.tensorFunctor h).obj X ≃ₗ[M.left] ((N).tensorFunctor hd).obj X := by
  let e := M.leftRightIso h
  letI : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
  letI : SMulCommClass M.left M.rightᵐᵒᵖ (N).carrier := (N).commute
  let t := BalancedTensorProduct.congr (A := M.right) e.map.toIntLinearEquiv
    (LinearEquiv.refl ℤ X) (fun b m ↦ by simpa [e] using e.map_right b m) (fun _ _ ↦ rfl)
  exact t.toAddEquiv.toLinearEquiv
    (congr_smul_left M.left _ _ _ _ (fun a m ↦ by simpa [e] using e.map_left a m))

private theorem leftRightTensorEquiv_apply (X : FGModuleCat.{u} M.right)
    (z : (M.tensorFunctor h).obj X) :
    letI : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
    leftRightTensorEquiv h X z =
      BalancedTensorProduct.congr (A := M.right) (M.leftRightIso h).map.toIntLinearEquiv
        (LinearEquiv.refl ℤ X) (fun b m ↦ by simpa using (M.leftRightIso h).map_right b m)
        (fun _ _ ↦ rfl) z := by
  rfl

/-- Evaluation induces a natural isomorphism on tensor functors. -/
noncomputable def leftRightTensorIso :
    M.tensorFunctor h ≅ (N).tensorFunctor hd :=
  NatIso.ofComponents (fun X ↦ (leftRightTensorEquiv h X).toFGModuleCatIso) (by
    intro X Y f
    let : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
    let ev : M.carrier →ₗ[M.rightᵐᵒᵖ] (N).carrier :=
      { (M.leftRightIso h).map.toAddMonoidHom with
        map_smul' := fun b m ↦ by simpa using (M.leftRightIso h).map_right b.unop m }
    refine FGModuleCat.hom_ext (LinearMap.restrictScalars_injective ℤ ?_)
    -- On abelian groups the evaluation component is right tensoring by the source space.
    have ht (Z : FGModuleCat.{u} M.right) (z : (M.tensorFunctor h).obj Z) :
        leftRightTensorEquiv h Z z = rTensor ℤ Z ev z := by
      rw [leftRightTensorEquiv_apply, rTensor_eq_map]
      exact BalancedTensorProduct.congr_apply _ _ _ _ z
    apply LinearMap.ext
    intro z
    -- After restricting scalars, composition in FGModuleCat acts pointwise:
    -- toFGModuleCatIso applies the linear equivalence and tensorFunctor.map applies lTensor.
    change leftRightTensorEquiv h Y (lTensor ℤ M.carrier f.hom.hom z) =
      lTensor ℤ (N).carrier f.hom.hom (leftRightTensorEquiv h X z)
    rw [ht, ht]
    exact LinearMap.congr_fun (rTensor_comp_lTensor_comm (k := ℤ) ev f.hom.hom) z)

/-- On a pure tensor the isomorphism evaluates the arrow component. -/
@[simp↓]
theorem leftRightTensorIso_hom_tmul (X : FGModuleCat.{u} M.right) (m : M.carrier) (x : X) :
    letI : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
    ((leftRightTensorIso h).hom.app X).hom.hom (tmul ℤ M.right m x) =
      tmul ℤ M.right ((M.leftRightIso h).map m) x := by
  let : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
  -- The component of NatIso.ofComponents acts by the underlying linear equivalence.
  change leftRightTensorEquiv h X (tmul ℤ M.right m x) = _
  rw [leftRightTensorEquiv_apply]
  exact congr_tmul _ _ _ _ m x

/-- Inverting the tensor isomorphism applies inverse evaluation to the arrow. -/
@[simp↓]
theorem leftRightTensorIso_inv_tmul (X : FGModuleCat.{u} M.right) (m : (N).carrier) (x : X) :
    letI : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
    ((leftRightTensorIso h).inv.app X).hom.hom (tmul ℤ M.right m x) =
      tmul ℤ M.right ((M.leftRightIso h).map.symm m) x := by
  let : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
  -- The inverse component acts by the inverse linear equivalence.
  change (leftRightTensorEquiv h X).symm (tmul ℤ M.right m x) = _
  apply (leftRightTensorEquiv h X).injective
  rw [LinearEquiv.apply_symm_apply]
  have he := leftRightTensorIso_hom_tmul h X ((M.leftRightIso h).map.symm m) x
  rw [AddEquiv.apply_symm_apply] at he
  exact he.symm

end TauCeti.Species.Arrow
