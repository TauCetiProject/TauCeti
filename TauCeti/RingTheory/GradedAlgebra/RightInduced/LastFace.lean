/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Associator
public import TauCeti.RingTheory.GradedAlgebra.MultiplicationStrand
public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Basic

/-!
# Multiplying the last two letters of a right induced module

For a right module `W` over the degree-zero algebra, the last face reassociates
`(W ⊗ A₁) ⊗ A₁` and multiplies the two letters in order. Including the result in
`W ⊗ A` turns this multiplication into the right action of the final letter.
All tensors are balanced over the degree-zero algebra.

Adapted from KoszulInducedAdjacent and KoszulInducedStrands,
unpublished formalizations by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open MulOpposite BalancedTensorProduct
open scoped DegreeZeroRight

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]
    (W : Type w) [AddCommGroup W] [Module k W] [Module (G.piece 0)ᵐᵒᵖ W]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower BalancedTensorProduct.leftModule
  BalancedTensorProduct.leftIsScalarTower

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1

/-- Multiply the last two letters of a tensor with an arbitrary right coefficient module. -/
def lastFace : BalancedTensorProduct k S₀ (BalancedTensorProduct k S₀ W V) V →ₗ[k]
    BalancedTensorProduct k S₀ W (G.piece 2) :=
  (lTensor k W (G.firstLetterMulLeft 1)).comp BalancedTensorProduct.assoc.toLinearMap

/-- The last face factors through reassociation and tensoring strand multiplication by `W`. -/
theorem lastFace_eq_lTensor_comp_assoc :
    lastFace G W =
      (lTensor k W (G.firstLetterMulLeft 1)).comp BalancedTensorProduct.assoc.toLinearMap := (rfl)

/-- The two letters are multiplied in their original order. -/
@[simp] theorem lastFace_tmul (w : W) (a b : V) :
    lastFace G W (tmul k S₀ (tmul k S₀ w a) b) =
      tmul k S₀ w (G.firstLetterMul 1 (G.firstLetterTmul a b)) := by
  rw [lastFace_eq_lTensor_comp_assoc, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    assoc_tmul, lTensor_tmul, firstLetterMulLeft_apply]

/-- Inside the induced module, the last face acts by the final letter on the right. -/
@[simp] theorem inclusion_lastFace_tmul (z : BalancedTensorProduct k S₀ W V) (b : V) :
    inclusion G W 2 (lastFace G W (tmul k S₀ z b)) = op b.val • inclusion G W 1 z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w a =>
    rw [lastFace_tmul, inclusion_tmul, inclusion_tmul, smul_tmul_right]
    exact congrArg (tmul k S₀ w) (G.firstLetterMul_tmul a b)
  | ha x y hx hy => simp only [add_tmul, map_add, smul_add, hx, hy]

/-- The right action on the final letter descends to the product of the last pair. -/
theorem lastFace_op_smul (s : S₀ᵐᵒᵖ)
    (z : BalancedTensorProduct k S₀ (BalancedTensorProduct k S₀ W V) V) :
    lastFace G W (s • z) = s • lastFace G W z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w b =>
    apply inclusion_injective G W 2
    have hb : ((s • b : V) : A) = (b : A) * s.unop := G.coe_pieceRightModule_smul s.unop b
    rw [smul_tmul_right, inclusion_op_smul, inclusion_lastFace_tmul, inclusion_lastFace_tmul,
      hb, op_mul, mul_smul]
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Multiplication of the last pair commutes with changing the initial coefficient. -/
theorem lastFace_natural {U U' : Type*} [AddCommGroup U] [AddCommGroup U']
    [Module k U] [Module k U'] [Module S₀ᵐᵒᵖ U] [Module S₀ᵐᵒᵖ U']
    [LinearMap.CompatibleSMul U U' k S₀ᵐᵒᵖ] (a : U →ₗ[S₀ᵐᵒᵖ] U')
    (z : BalancedTensorProduct k S₀ (BalancedTensorProduct k S₀ U V) V) :
    lastFace G U' (rTensor k V (rTensorRight k V S₀ᵐᵒᵖ a) z) =
      rTensor k (G.piece 2) a (lastFace G U z) := by
  have he : (lastFace G U').comp (rTensor k V (rTensorRight k V S₀ᵐᵒᵖ a)) =
      (rTensor k (G.piece 2) a).comp (lastFace G U) := by
    apply BalancedTensorProduct.ext_threefold
    intro w b c
    simp only [LinearMap.comp_apply, rTensor_tmul, rTensorRight_apply, lastFace_tmul]
  exact LinearMap.congr_fun he z

end TauCeti.InternalGrading.RightInduced
