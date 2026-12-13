/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.PieceActions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit

/-!
# The multiplication strands of the right positive-ideal presentation

Multiplying the first letter of a word by its remaining letters gives a map from
the degree-one bimodule tensored over degree zero with each homogeneous component.
The strand in suffix degree zero identifies with the degree-one piece by the tensor unit.

This module is adapted from an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite

universe u v

variable {k : Type v} {A : Type u}

attribute [local instance] pieceLeftModule pieceRightModule pieceRightTower

variable [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

/-- The source of the multiplication strand with first factor in degree one. -/
abbrev firstLetterStrand (p : ℤ) :=
  BalancedTensorProduct k (G.piece 0) (G.piece 1) (G.piece p)

/-- A pure tensor in the strand represents its first letter and its suffix. -/
abbrev firstLetterTmul {p : ℤ} (x : G.piece 1) (y : G.piece p) : G.firstLetterStrand p :=
  BalancedTensorProduct.tmul k (G.piece 0) x y

private def firstLetterMulAux (p : ℤ) : G.firstLetterStrand p →ₗ[k] A :=
  BalancedTensorProduct.lift
    ((LinearMap.mul k A).compl₁₂ (G.piece 1).subtype (G.piece p).subtype)
    (fun s x y => mul_assoc x.val s.val y.val)

/-- Multiplication from the balanced first-letter strand to the next degree. -/
def firstLetterMul (p : ℤ) : G.firstLetterStrand p →ₗ[k] G.piece (p + 1) :=
  (G.firstLetterMulAux p).codRestrict _ fun z => by
    induction z using BalancedTensorProduct.induction_on with
    | ht x y =>
      have he : G.firstLetterMulAux p (G.firstLetterTmul x y) = x.val * y.val :=
        BalancedTensorProduct.lift_tmul _ _ x y
      rw [he]
      simpa only [add_comm 1 p] using SetLike.mul_mem_graded x.prop y.prop
    | ha x y hx hy => simpa only [map_add] using (G.piece (p + 1)).add_mem hx hy

/-- The value of strand multiplication records the order of the two factors. -/
@[simp] theorem firstLetterMul_tmul {p : ℤ} (x : G.piece 1) (y : G.piece p) :
    ((G.firstLetterMul p (G.firstLetterTmul x y) : G.piece (p + 1)) : A) = x.val * y.val := by
  simp only [firstLetterMul, LinearMap.codRestrict_apply]
  exact BalancedTensorProduct.lift_tmul ..

/-- Strand multiplication at suffix degree zero is injective. -/
theorem firstLetterMul_zero_injective : Function.Injective (G.firstLetterMul 0) := by
  let e := BalancedTensorProduct.rid k (G.piece 0) (G.piece 1)
  have he : G.firstLetterMul 0 = e.toLinearMap := by
    apply BalancedTensorProduct.hom_ext
    intro x y
    apply Subtype.ext
    exact (G.firstLetterMul_tmul x y).trans
      (congrArg Subtype.val (BalancedTensorProduct.rid_tmul k (G.piece 0) (G.piece 1) x y)).symm
  rw [he]
  exact e.injective

end TauCeti.InternalGrading
