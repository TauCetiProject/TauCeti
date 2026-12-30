/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Associator
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Tower
public import TauCeti.RingTheory.GradedAlgebra.MultiplicationStrand
public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Kernel

/-!
# The last quadratic relation on right Koszul syzygies

Write `Wₙ` for the generators of the `n`th syzygy of the right augmentation module.
Splitting off a final letter embeds `Wₙ₊₁` in `Wₙ ⊗ A₁`, with tensors balanced over
`A₀`. Inside `Wₙ₊₁ ⊗ A₁`, the image of `Wₙ₊₂` is exactly the kernel of multiplying
the last two letters in their written order. This describes the new quadratic
constraint at each step of the tower.

Adapted from KoszulInducedKernel and KoszulInducedAdjacent,
an unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open MulOpposite GradedModuleCat BalancedTensorProduct
open scoped DegreeZeroRight

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower BalancedTensorProduct.leftModule
  BalancedTensorProduct.leftIsScalarTower

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1

section

variable (W : Type w) [AddCommGroup W] [Module k W] [Module (G.piece 0)ᵐᵒᵖ W]

private def multiplyLeft : G.firstLetterStrand 1 →ₗ[S₀] G.piece 2 where
  toFun := G.firstLetterMul 1
  map_add' := map_add _
  map_smul' b z := by
    induction z using BalancedTensorProduct.induction_on with
    | ht a c =>
      rw [smul_tmul_left]
      apply Subtype.ext
      simp only [G.firstLetterMul_tmul, G.coe_pieceLeftModule_smul, RingHom.id_apply, mul_assoc]
    | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Multiply the last two letters of a tensor with an arbitrary right coefficient module. -/
def lastFace : BalancedTensorProduct k S₀ (BalancedTensorProduct k S₀ W V) V →ₗ[k]
    BalancedTensorProduct k S₀ W (G.piece 2) :=
  (lTensor k W (multiplyLeft G)).comp BalancedTensorProduct.assoc.toLinearMap

/-- The two letters are multiplied in their original order. -/
@[simp] theorem lastFace_tmul (w : W) (a b : V) :
    lastFace G W (tmul k S₀ (tmul k S₀ w a) b) =
      tmul k S₀ w (G.firstLetterMul 1 (G.firstLetterTmul a b)) := by
  rw [lastFace, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, assoc_tmul, lTensor_tmul]
  rfl

private theorem inclusion_lastFace_tmul (z : BalancedTensorProduct k S₀ W V) (b : V) :
    inclusion G W 2 (lastFace G W (tmul k S₀ z b)) = op b.val • inclusion G W 1 z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w a =>
    rw [lastFace_tmul, inclusion_tmul, inclusion_tmul, smul_tmul_right]
    exact congrArg (tmul k S₀ w) (G.firstLetterMul_tmul a b)
  | ha x y hx hy => simp only [add_tmul, map_add, smul_add, hx, hy]

end

variable (h : G.IsRightKoszul) [IsSemisimpleRing (G.piece 0)] (n : ℕ)

local notation "T" => tower G h
local notation "W" => Stage.generators G (T n)

/-- Embed the next generators in the current generators tensored with a final letter. -/
def lastLetter : (T (n + 1)).generators G →ₗ[S₀ᵐᵒᵖ] BalancedTensorProduct k S₀ W V :=
  (strandAction G (T n).obj n 1).ker.subtype.comp
    (kernelStrandEquiv G (T n).obj n 1).symm.toLinearMap

/-- The last-letter map retains the underlying element of the induced module. -/
@[simp] theorem inclusion_lastLetter (w : (T (n + 1)).generators G) :
    inclusion G W 1 (lastLetter G h n w) = w.val.val :=
  inclusion_kernelStrandEquiv_symm G (T n).obj n 1 w

/-- Splitting off the last letter is injective. -/
theorem lastLetter_injective : Function.Injective (lastLetter G h n) :=
  Subtype.val_injective.comp (kernelStrandEquiv G (T n).obj n 1).symm.injective

/-- The image consists of precisely the tensors annihilated by the action. -/
theorem range_lastLetter :
    (lastLetter G h n).range = (strandAction G (T n).obj n 1).ker :=
  (LinearMap.range_comp_of_range_eq_top (strandAction G (T n).obj n 1).ker.subtype
    (LinearEquiv.range (kernelStrandEquiv G (T n).obj n 1).symm)).trans
      (Submodule.range_subtype _)

/-- After splitting off one letter, multiplication of the final pair computes the
action of the last letter on the preceding syzygy. -/
theorem lastFace_split (z : BalancedTensorProduct k S₀ ((T (n + 1)).generators G) V) :
    inclusion G W 2 (lastFace G W (rTensor k V (lastLetter G h n) z)) =
      (strandAction G (T (n + 1)).obj (n + 1 : ℕ) 1 z).val := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w b =>
    rw [rTensor_tmul, inclusion_lastFace_tmul, strandAction_tmul, inclusion_lastLetter]
    rfl
  | ha x y hx hy =>
    simp only [map_add, hx, hy]
    rfl

/-- The image of `Wₙ₊₂` in `Wₙ₊₁ ⊗ A₁` is the kernel of multiplying the last two
letters after splitting the last letter off `Wₙ₊₁`. -/
theorem range_lastLetter_eq_ker_lastFace :
    ((lastLetter G h (n + 1)).restrictScalars k).range =
      ((lastFace G W).comp (rTensor k V (lastLetter G h n))).ker := by
  rw [LinearMap.range_restrictScalars, range_lastLetter, ← LinearMap.ker_restrictScalars]
  ext z
  rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, LinearMap.mem_ker,
    LinearMap.comp_apply, ← map_eq_zero_iff _ (inclusion_injective G W 2), lastFace_split]
  exact Subtype.val_injective.eq_iff.symm

end TauCeti.InternalGrading.RightInduced
