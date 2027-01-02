/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.PieceActions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
import Mathlib.LinearAlgebra.TensorProduct.Submodule

/-!
# Multiplication strands of an internally graded algebra

Multiplication of homogeneous pieces is balanced over degree zero and preserves the two
outer actions. Multiplying the first letter of a word by its remaining letters gives a map from
the degree-one bimodule tensored over degree zero with each homogeneous component.
The image of strand `p` in the algebra is the product `G.piece 1 * G.piece p`. The quadratic
cover uses this description in length two. The strand in suffix degree zero identifies with
the degree-one piece by the tensor unit.
The left degree-zero linearity of multiplication allows a right module to be
tensored onto the front of a strand.

This module is adapted from an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite

universe u v

variable {k : Type v} {A : Type u}

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm
attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule

variable [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

/-- Multiplication of homogeneous pieces, balanced over degree zero. -/
def pieceMulBalanced (p q : ℤ) :
    BalancedTensorProduct k (G.piece 0) (G.piece p) (G.piece q) →ₗ[k] G.piece (p + q) :=
  BalancedTensorProduct.lift (DirectSum.gMulLHom k (fun i => G.piece i) (i := p) (j := q))
    (fun s x y => Subtype.ext (by simp [DirectSum.gMulLHom, mul_assoc]))

/-- Balanced multiplication agrees with graded multiplication on pure tensors. -/
@[simp] theorem pieceMulBalanced_tmul {p q : ℤ} (x : G.piece p) (y : G.piece q) :
    G.pieceMulBalanced p q (BalancedTensorProduct.tmul k (G.piece 0) x y) =
      DirectSum.gMulLHom k (fun i => G.piece i) (i := p) (j := q) x y := by
  rw [pieceMulBalanced, BalancedTensorProduct.lift_tmul]

/-- Multiplication is equivariant for the outer left action of degree zero. -/
theorem pieceMulBalanced_smul_left (p q : ℤ) (s : G.piece 0)
    (z : BalancedTensorProduct k (G.piece 0) (G.piece p) (G.piece q)) :
    G.pieceMulBalanced p q (s • z) = s • G.pieceMulBalanced p q z := by
  unfold pieceMulBalanced
  exact BalancedTensorProduct.lift_smul_left (G.piece 0) _ _
    (fun t x y => Subtype.ext (by simp [DirectSum.gMulLHom, mul_assoc])) s z

/-- Multiplication is equivariant for the outer right action of degree zero. -/
theorem pieceMulBalanced_smul_right (p q : ℤ) (s : G.piece 0)
    (z : BalancedTensorProduct k (G.piece 0) (G.piece p) (G.piece q)) :
    G.pieceMulBalanced p q (op s • z) = op s • G.pieceMulBalanced p q z := by
  unfold pieceMulBalanced
  exact BalancedTensorProduct.lift_smul_right (G.piece 0)ᵐᵒᵖ _ _
    (MulOpposite.rec' fun t x y => Subtype.ext (by simp [DirectSum.gMulLHom, mul_assoc])) (op s) z

/-- The source of the multiplication strand with first factor in degree one. -/
abbrev firstLetterStrand (p : ℤ) :=
  BalancedTensorProduct k (G.piece 0) (G.piece 1) (G.piece p)

/-- A pure tensor in the strand represents its first letter and its suffix. -/
abbrev firstLetterTmul {p : ℤ} (x : G.piece 1) (y : G.piece p) : G.firstLetterStrand p :=
  BalancedTensorProduct.tmul k (G.piece 0) x y

/-- Multiplication from the balanced first-letter strand to the next degree. -/
def firstLetterMul (p : ℤ) : G.firstLetterStrand p →ₗ[k] G.piece (p + 1) :=
  (LinearEquiv.ofEq _ _ (congrArg G.piece (add_comm 1 p))).toLinearMap.comp
    (G.pieceMulBalanced 1 p)

/-- The value of strand multiplication records the order of the two factors. -/
@[simp] theorem firstLetterMul_tmul {p : ℤ} (x : G.piece 1) (y : G.piece p) :
    ((G.firstLetterMul p (G.firstLetterTmul x y) : G.piece (p + 1)) : A) = x.val * y.val := by
  unfold firstLetterTmul
  simp [firstLetterMul, DirectSum.gMulLHom]

/-- Strand multiplication as a map of left modules over the degree-zero algebra. -/
def firstLetterMulLeft (p : ℤ) : G.firstLetterStrand p →ₗ[G.piece 0] G.piece (p + 1) where
  toFun := G.firstLetterMul p
  map_add' := map_add _
  map_smul' b z := by
    apply Subtype.ext
    simp [firstLetterMul, pieceMulBalanced_smul_left]

/-- Forgetting degree-zero linearity recovers multiplication on the underlying strand. -/
@[simp] theorem firstLetterMulLeft_apply (p : ℤ) (z : G.firstLetterStrand p) :
    G.firstLetterMulLeft p z = G.firstLetterMul p z := (rfl)


/-- The image in the algebra of multiplication on a balanced strand is the product
of its two homogeneous components. -/
theorem range_subtype_comp_firstLetterMul (p : ℤ) :
    LinearMap.range ((G.piece (p + 1)).subtype.comp (G.firstLetterMul p)) =
      G.piece 1 * G.piece p := by
  rw [← LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (BalancedTensorProduct.mkQ_surjective k (G.piece 0)
      (M := G.piece 1) (N := G.piece p))), ← Submodule.mulMap_range]
  congr 1
  apply TensorProduct.ext'
  intro x y
  simp

/-- Every balanced product belongs to the product of the two homogeneous components. -/
theorem firstLetterMul_mem_mul {p : ℤ} (z : G.firstLetterStrand p) :
    (G.firstLetterMul p z).val ∈ G.piece 1 * G.piece p := by
  rw [← G.range_subtype_comp_firstLetterMul]
  exact ⟨z, LinearMap.comp_apply _ _ _⟩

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
