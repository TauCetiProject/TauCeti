/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Kernel
public import TauCeti.RepresentationTheory.Species.RightDualTranspose
public import TauCeti.RepresentationTheory.Species.Tensor.Basic

/-!
# The tensor adjunction for a species arrow

For an `(E,D)`-bimodule `M` finite on both sides, tensoring with its right dual
is left adjoint to tensoring with `M`. The inverse of the adjunction bijection
is the transpose used at a sink. The forward direction recovers a vector in
the tensor product from its contractions against all right-linear forms.

For a structure map `f : M ⊗ X ⟶ Y`, reflection transposes the categorical
kernel arrow across the tensor adjunction. Identifying the kernel with the
linear kernel recovers the explicit arrow and its action on morphisms.
Neither comparison requires `f` to be epic.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234, with left modules.
-/

public section

noncomputable section

namespace TauCeti.Species.Arrow

open CategoryTheory BalancedTensorProduct

universe u

variable (M : Arrow.{u})

attribute [local instance 100] BalancedTensorProduct.leftModule
attribute [local instance] instModuleMulOppositeLeftCarrierRightDual
  instSMulCommClassRightMulOppositeLeftCarrierRightDual

section Adjunction

variable (h : M.FiniteLeft) (hr : M.FiniteRight)

local notation "F" => M.tensorFunctor h
local notation "G" => M.rightDual.tensorFunctor (M.finiteLeft_rightDual_iff.mpr hr)

private def transposeEquiv (Z : FGModuleCat.{u} M.left) (X : FGModuleCat.{u} M.right) :
    (Z ⟶ (F).obj X) ≃ ((G).obj Z ⟶ X) := by
  letI : Module.Finite M.rightᵐᵒᵖ M.carrier := M.finiteRight_def.mp hr
  let e := rightDualTransposeEquiv ℤ M.left M.right M.carrier X Z
  let φ {R : Type u} [Ring R] {A B : FGModuleCat.{u} R} : (A ⟶ B) ≃ (A →ₗ[R] B) :=
    InducedCategory.homEquiv.trans ModuleCat.homEquiv
  exact (φ (A := Z) (B := (F).obj X)).trans
    (e.toEquiv.trans (φ (A := (G).obj Z) (B := X)).symm)

private theorem transposeEquiv_apply {Z : FGModuleCat.{u} M.left} {X : FGModuleCat.{u} M.right}
    (f : Z ⟶ (F).obj X) :
    (M.transposeEquiv h hr Z X f).hom.hom =
      rightDualTranspose ℤ M.left M.right M.carrier f.hom.hom := by
  have : Module.Finite M.rightᵐᵒᵖ M.carrier := M.finiteRight_def.mp hr
  -- Both hom equivalences only wrap or unwrap the underlying linear map.
  exact rightDualTransposeEquiv_apply ℤ M.left M.right M.carrier f.hom.hom

private theorem transposeEquiv_naturality_left {Z Z' : FGModuleCat.{u} M.left}
    {X : FGModuleCat.{u} M.right} (b : Z' ⟶ Z) (f : Z ⟶ (F).obj X) :
    M.transposeEquiv h hr Z' X (b ≫ f) = (G).map b ≫ M.transposeEquiv h hr Z X f := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
  rw [FGModuleCat.hom_hom_comp, M.transposeEquiv_apply, M.transposeEquiv_apply]
  -- Composition in FGModuleCat evaluates as function composition on underlying maps.
  exact rightDualTranspose_comm ℤ M.left M.right M.carrier
    (f := (b ≫ f).hom.hom) (g := f.hom.hom)
    LinearMap.id b.hom.hom (fun z ↦ by
      simp only [lTensor_id, FGModuleCat.hom_hom_comp, LinearMap.comp_apply, LinearMap.id_apply]) t

private theorem transposeEquiv_naturality_right {Z : FGModuleCat.{u} M.left}
    {X X' : FGModuleCat.{u} M.right} (f : Z ⟶ (F).obj X) (a : X ⟶ X') :
    M.transposeEquiv h hr Z X' (f ≫ (F).map a) = M.transposeEquiv h hr Z X f ≫ a := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
  rw [FGModuleCat.hom_hom_comp, M.transposeEquiv_apply, M.transposeEquiv_apply]
  have ht := rightDualTranspose_comm ℤ M.left M.right M.carrier (f := f.hom.hom)
    (g := (f ≫ (F).map a).hom.hom) a.hom.hom LinearMap.id (fun z ↦ by
      exact (M.tensorFunctor_map_hom_apply h a (f.hom.hom z)).symm) t
  rw [lTensor_id] at ht
  exact ht.symm

/-- Tensoring with the right dual is left adjoint to tensoring with the arrow. -/
def tensorAdjunction : G ⊣ F :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Z X ↦ (M.transposeEquiv h hr Z X).symm
      homEquiv_naturality_left_symm := M.transposeEquiv_naturality_left h hr
      homEquiv_naturality_right := by
        intro Z X X' f a
        apply (M.transposeEquiv h hr Z X').injective
        rw [M.transposeEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }

variable {Z : FGModuleCat.{u} M.left} {X : FGModuleCat.{u} M.right}

/-- Passing from a map into a tensor product to the reversed arrow is transposition. -/
theorem tensorAdjunction_homEquiv_symm (f : Z ⟶ (F).obj X) :
    (((M.tensorAdjunction h hr).homEquiv Z X).symm f).hom.hom =
      rightDualTranspose ℤ M.left M.right M.carrier f.hom.hom := by
  rw [tensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  -- Taking the inverse twice selects the forward map of transposeEquiv.
  exact M.transposeEquiv_apply h hr f

/-- On a pure tensor the reversed arrow contracts the image of the source vector. -/
@[simp↓]
theorem tensorAdjunction_homEquiv_symm_tmul (f : Z ⟶ (F).obj X)
    (p : M.rightDual.carrier) (z : Z) :
    (((M.tensorAdjunction h hr).homEquiv Z X).symm f).hom.hom (tmul ℤ M.left p z) =
      rightDualHom ℤ M.left M.right M.carrier X (f.hom.hom z) p := by
  rw [M.tensorAdjunction_homEquiv_symm, rightDualTranspose_tmul]

/-- Contractions determine the forward adjunction map without choosing a dual basis. -/
@[simp↓]
theorem rightDualHom_tensorAdjunction_homEquiv (g : (G).obj Z ⟶ X)
    (z : Z) (p : M.rightDual.carrier) :
    rightDualHom ℤ M.left M.right M.carrier X
        (((M.tensorAdjunction h hr).homEquiv Z X g).hom.hom z) p =
      g.hom.hom (tmul ℤ M.left p z) := by
  rw [← M.tensorAdjunction_homEquiv_symm_tmul h hr, Equiv.symm_apply_apply]

/-- The counit evaluates a form on the bimodule factor of the inner tensor. -/
@[simp↓]
theorem tensorAdjunction_counit_app_tmul_tmul (X : FGModuleCat.{u} M.right)
    (p : M.rightDual.carrier) (m : M.carrier) (x : X) :
    ((M.tensorAdjunction h hr).counit.app X).hom.hom
        (tmul ℤ M.left p (tmul ℤ M.right m x)) = p m • x := by
  rw [← Adjunction.homEquiv_symm_id, M.tensorAdjunction_homEquiv_symm_tmul]
  exact rightDualHom_tmul ℤ M.left M.right M.carrier X m x p

/-- The unit corresponds to the identity on the tensor product with the right dual. -/
@[simp↓]
theorem rightDualHom_tensorAdjunction_unit_app (Z : FGModuleCat.{u} M.left)
    (z : Z) (p : M.rightDual.carrier) :
    rightDualHom ℤ M.left M.right M.carrier ((G).obj Z)
        (((M.tensorAdjunction h hr).unit.app Z).hom.hom z) p = tmul ℤ M.left p z := by
  rw [← Adjunction.homEquiv_id, M.rightDualHom_tensorAdjunction_homEquiv]
  simp

end Adjunction

open Limits FGModuleCat

variable {h : M.FiniteLeft} (hr : M.FiniteRight)
  {X X' : FGModuleCat.{u} M.right} {Y Y' : FGModuleCat.{u} M.left}

variable (f : (M.tensorFunctor h).obj X ⟶ Y)

/-- Transposing the categorical kernel inclusion gives the explicit reversed
arrow after identifying the two kernels. -/
theorem tensorAdjunction_homEquiv_symm_kernel_ι_apply (t : BalancedTensorProduct ℤ M.left
    M.rightDual.carrier ↑(kernel f)) :
    (((M.tensorAdjunction h hr).homEquiv (kernel f) X).symm (kernel.ι f)).hom.hom t =
      M.sinkKernelArrow f.hom.hom
        (lTensor ℤ M.rightDual.carrier (kernelLinearEquiv f).toLinearMap t) := by
  induction t using induction_on with
  | ht p z =>
    rw [M.tensorAdjunction_homEquiv_symm_tmul, lTensor_tmul, M.sinkKernelArrow_tmul]
    simp
  | ha u v hu hv => simp only [map_add, hu, hv]

variable (g : (M.tensorFunctor h).obj X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
  (w : f ≫ b = (M.tensorFunctor h).map a ≫ g)

include w in
/-- Tensoring the source map of a morphism of representations sends the
first linear kernel into the second. -/
theorem map_lTensor_eq_zero_of_eq_zero (t : (M.tensorFunctor h).obj X)
    (ht : f.hom.hom t = 0) : g.hom.hom (lTensor ℤ M.carrier a.hom.hom t) = 0 := by
  have he : b.hom.hom (f.hom.hom t) = g.hom.hom (((M.tensorFunctor h).map a).hom.hom t) :=
    congrArg (fun k ↦ k.hom.hom t) w
  rw [M.tensorFunctor_map_hom_apply, ht, map_zero] at he
  exact he.symm

/-- On morphisms the categorical kernel map is the restriction of the tensor
of the source map, as in the explicit construction. -/
theorem kernelLinearEquiv_map_tensorFunctor (x : ↑(kernel f)) :
    kernelLinearEquiv g ((kernel.map f g ((M.tensorFunctor h).map a) b w).hom.hom x) =
      M.sinkKernelMap f.hom.hom g.hom.hom a.hom.hom
        (M.map_lTensor_eq_zero_of_eq_zero f g a b w) (kernelLinearEquiv f x) := by
  apply Subtype.ext
  rw [kernelLinearEquiv_map, M.coe_sinkKernelMap_apply, M.tensorFunctor_map_hom_apply]

end TauCeti.Species.Arrow
