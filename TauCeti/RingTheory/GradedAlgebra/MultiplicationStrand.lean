/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted from the unpublished KoszulNativeOppositePair and KoszulLeftNativeDual
by The Tau Ceti contributors. -/

module

public import TauCeti.RingTheory.GradedAlgebra.PieceActions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Submodule

/-!
# Multiplication strands of an internally graded algebra

Multiplying the first letter of a word by its remaining letters gives a map from
the degree-one bimodule tensored over degree zero with each homogeneous component.
The image of strand `p` in the algebra is the product `G.piece 1 * G.piece p`. The quadratic
cover uses this description in length two. The strand in suffix degree zero identifies with
the degree-one piece by the tensor unit.
The left degree-zero linearity of multiplication allows a right module to be
tensored onto the front of a strand.

Reversing the two letters gives `firstLetterStrandOppositeEquiv`, which identifies the
length-two strand with that of the opposite grading. Multiplication after reversal gives
the opposite of the original product, so reversal identifies the two spaces of quadratic
relations.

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

-- Simplify before the result degree p + 1 reduces at a concrete p.
/-- The value of strand multiplication records the order of the two factors. -/
@[simp↓] theorem firstLetterMul_tmul {p : ℤ} (x : G.piece 1) (y : G.piece p) :
    ((G.firstLetterMul p (G.firstLetterTmul x y) : G.piece (p + 1)) : A) = x.val * y.val := by
  simp only [firstLetterMul, LinearMap.codRestrict_apply]
  exact BalancedTensorProduct.lift_tmul ..

section Left

attribute [local instance] degreeZeroModule pieceLeftTower pieceActionsComm
attribute [local instance 100] BalancedTensorProduct.leftModule

/-- Strand multiplication as a map of left modules over the degree-zero algebra. -/
def firstLetterMulLeft (p : ℤ) : G.firstLetterStrand p →ₗ[G.piece 0] G.piece (p + 1) where
  toFun := G.firstLetterMul p
  map_add' := map_add _
  map_smul' b z := by
    apply Subtype.ext
    simp only [firstLetterMul, LinearMap.codRestrict_apply, firstLetterMulAux, RingHom.id_apply]
    exact BalancedTensorProduct.lift_smul_left (G.piece 0) _ _
      (fun s a c ↦ mul_assoc s.val a.val c.val) b z

/-- Forgetting degree-zero linearity recovers multiplication on the underlying strand. -/
@[simp] theorem firstLetterMulLeft_apply (p : ℤ) (z : G.firstLetterStrand p) :
    G.firstLetterMulLeft p z = G.firstLetterMul p z := (rfl)

end Left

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

open BalancedTensorProduct

attribute [local instance] pieceLeftTower pieceActionsComm

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1

local notation "C" => congrAlong G.opGradeZeroRingEquiv.toEquiv (G.oppositePieceEquiv 1)
  (G.oppositePieceEquiv 1) (G.oppositePieceEquiv_op_smul 1) (G.oppositePieceEquiv_smul 1)

/-- Reverse the two letters into the balanced tensor square of the opposite degree-one
bimodule over the opposite degree-zero ring. Then `C` transports the base ring via
`G.opGradeZeroRingEquiv` and both factors via `G.oppositePieceEquiv 1` to obtain the
length-two strand of the opposite grading. -/
def firstLetterStrandOppositeEquiv : G.firstLetterStrand 1 ≃ₗ[k] G.opposite.firstLetterStrand 1 :=
  (OppositeBimodule.tensorEquiv k S₀ V V).trans C

/-- On any sum of words, reversal first lands in the balanced tensor square of
`OppositeBimodule k S₀ V` over `S₀ᵐᵒᵖ`. The map `C` applies `G.opGradeZeroRingEquiv` to
the base and `G.oppositePieceEquiv 1` to each factor. -/
theorem firstLetterStrandOppositeEquiv_apply (z : G.firstLetterStrand 1) :
    G.firstLetterStrandOppositeEquiv z = C (OppositeBimodule.tensorEquiv k S₀ V V z) := by
  rw [firstLetterStrandOppositeEquiv, LinearEquiv.trans_apply]

/-- On a pure tensor the reversal interchanges the two letters. -/
@[simp] theorem firstLetterStrandOppositeEquiv_tmul (x y : V) :
    G.firstLetterStrandOppositeEquiv (G.firstLetterTmul x y) =
      G.opposite.firstLetterTmul (G.oppositePieceEquiv 1 (OppositeBimodule.of k S₀ V y))
        (G.oppositePieceEquiv 1 (OppositeBimodule.of k S₀ V x)) := by
  simp only [firstLetterStrandOppositeEquiv, LinearEquiv.trans_apply, firstLetterTmul,
    OppositeBimodule.tensorEquiv_tmul, congrAlong_tmul]

/-- Inverse reversal sends a pair of opposite letters to their inverse images in reverse order. -/
@[simp] theorem firstLetterStrandOppositeEquiv_symm_tmul (x y : G.opposite.piece 1) :
    G.firstLetterStrandOppositeEquiv.symm (G.opposite.firstLetterTmul x y) =
      G.firstLetterTmul (OppositeBimodule.carrierAddEquiv k S₀ V ((G.oppositePieceEquiv 1).symm y))
        (OppositeBimodule.carrierAddEquiv k S₀ V ((G.oppositePieceEquiv 1).symm x)) := by
  apply G.firstLetterStrandOppositeEquiv.injective
  rw [LinearEquiv.apply_symm_apply, firstLetterStrandOppositeEquiv_tmul,
    OppositeBimodule.of_carrierAddEquiv, OppositeBimodule.of_carrierAddEquiv,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

-- Match the reversed strand before reducing its result degree 1 + 1 to 2.
/-- Reversal intertwines the two degree-two multiplication maps. -/
@[simp↓] theorem firstLetterMul_firstLetterStrandOppositeEquiv (z : G.firstLetterStrand 1) :
    (G.opposite.firstLetterMul 1 (G.firstLetterStrandOppositeEquiv z)).val =
      op (G.firstLetterMul 1 z).val := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    rw [firstLetterStrandOppositeEquiv_tmul, firstLetterMul_tmul, firstLetterMul_tmul]
    simp only [coe_oppositePieceEquiv, OppositeBimodule.carrierAddEquiv_of, op_mul]
  | ha x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy, op_add]

end TauCeti.InternalGrading
