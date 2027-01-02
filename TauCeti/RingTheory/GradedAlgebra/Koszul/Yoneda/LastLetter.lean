/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Tower
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Augmentation
public import TauCeti.RingTheory.GradedAlgebra.RightInduced.LastFace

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

open BalancedTensorProduct
open scoped DegreeZeroRight

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1

variable (h : G.IsRightKoszul) [IsSemisimpleRing (G.piece 0)] (n : ℕ)

local notation "T" => tower G h
local notation "W" => Stage.generators G (T n)

/-- Embed the next generators in the current generators tensored with a final letter. -/
def lastLetter : (T (n + 1)).generators G →ₗ[S₀ᵐᵒᵖ] BalancedTensorProduct k S₀ W V :=
  (strandAction G (T n).obj n 1).ker.subtype.comp
    (kernelStrandEquiv G (T n).obj n 1).symm.toLinearMap

/-- The last-letter coordinate is the tensor in the kernel of the homogeneous action. -/
theorem lastLetter_apply (w : (T (n + 1)).generators G) :
    lastLetter G h n w = ((kernelStrandEquiv G (T n).obj n 1).symm w).val := (rfl)

/-- The first syzygy on a letter splits into the regular unit and that letter. -/
@[simp] theorem lastLetter_oneGeneratorEquivLetter_symm (v : V) :
    lastLetter G h 0 ((oneGeneratorEquivLetter G h.piece_eq_bot_of_neg).symm v) =
      tmul k S₀ (gradeZeroEquivHeadPiece G h.piece_eq_bot_of_neg 1) v := by
  exact (lastLetter_apply G h 0 ((oneGeneratorEquivLetter G h.piece_eq_bot_of_neg).symm v)).trans
    (kernelStrandEquiv_symm_oneGeneratorEquivLetter_symm G h.piece_eq_bot_of_neg v)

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
  (LinearEquiv.range_comp (e := (kernelStrandEquiv G (T n).obj n 1).symm)
    (h := (strandAction G (T n).obj n 1).ker.subtype)).trans (Submodule.range_subtype _)

/-- After splitting off one letter, multiplication of the final pair computes the
action of the last letter on the preceding syzygy. -/
theorem lastFace_split (z : BalancedTensorProduct k S₀ ((T (n + 1)).generators G) V) :
    inclusion G W 2 (lastFace G W (rTensor k V (lastLetter G h n) z)) =
      (strandAction G (T (n + 1)).obj (n + 1 : ℕ) 1 z).val := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w b =>
    rw [rTensor_tmul, inclusion_lastFace_tmul, strandAction_tmul, inclusion_lastLetter]
    exact (Submodule.coe_smul (p := ((T n).cover G).hom.ker) (MulOpposite.op b.val) w.val).symm
  | ha x y hx hy =>
    simp only [map_add, hx, hy]
    exact (Submodule.coe_add (p := ((T n).cover G).hom.ker) _ _).symm

/-- The image of `Wₙ₊₂` in `Wₙ₊₁ ⊗ A₁` is the kernel of multiplying the last two
letters after splitting the last letter off `Wₙ₊₁`. -/
theorem range_lastLetter_eq_ker_lastFace_comp_rTensor_lastLetter :
    ((lastLetter G h (n + 1)).restrictScalars k).range =
      ((lastFace G W).comp (rTensor k V (lastLetter G h n))).ker := by
  rw [LinearMap.range_restrictScalars, range_lastLetter, ← LinearMap.ker_restrictScalars]
  ext z
  rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, LinearMap.mem_ker,
    LinearMap.comp_apply, ← map_eq_zero_iff _ (inclusion_injective G W 2), lastFace_split]
  exact (Submodule.coe_eq_zero (p := ((T n).cover G).hom.ker)).symm

end TauCeti.InternalGrading.RightInduced
