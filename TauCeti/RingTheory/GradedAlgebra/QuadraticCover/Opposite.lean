/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Adapted from the unpublished KoszulNativeOppositePair and KoszulLeftNativeDual
by The Tau Ceti contributors. -/

module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Opposite
public import TauCeti.RingTheory.GradedAlgebra.QuadraticCover.Basic

/-!
# Quadratic relations of the opposite algebra

For the ordinary opposite, reversing a tensor of degree-one letters identifies the kernel
of multiplication with the relation space of the opposite grading. The final statement
compares that space with `RelativeQuadraticAlgebra.oppositeRelations` over the opposite
degree-zero ring. This supplies the relation comparison for switching module conventions.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite BalancedTensorProduct RelativeQuadraticAlgebra

universe u v

variable {k : Type v} {A : Type u}

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm

section Letters

variable [Semiring k] [AddCommMonoid A] [Module k A] (G : InternalGrading k A ℤ)

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1
local notation "O" => OppositeBimodule k S₀

/-- Identify the opposite bimodule of letters with degree one of the opposite grading. -/
def oppositeLetter : O V ≃ₗ[k] G.opposite.piece 1 :=
  (OppositeBimodule.of k S₀ V).symm.trans (G.isHomogeneous_op.pieceEquiv 1)

/-- The letter comparison takes the opposite of the underlying algebra element. -/
@[simp] theorem coe_oppositeLetter (x : O V) :
    (G.oppositeLetter x).val = op (OppositeBimodule.carrierAddEquiv k S₀ V x).val := by
  simp only [oppositeLetter, LinearEquiv.trans_apply, LinearMap.IsHomogeneous.coe_pieceEquiv_apply,
    OppositeBimodule.of_symm_apply, coe_opLinearEquiv]

end Letters

section Actions

variable [CommSemiring k] [Semiring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1
local notation "O" => OppositeBimodule k S₀

/-- Compatibility with the left action of the opposite base. -/
theorem oppositeLetter_smul (s : S₀ᵐᵒᵖ) (x : O V) :
    G.oppositeLetter (s • x) = G.opGradeZeroRingEquiv s • G.oppositeLetter x := by
  obtain ⟨a, rfl⟩ := op_surjective s
  apply Subtype.ext
  simp only [coe_oppositeLetter, OppositeBimodule.carrierAddEquiv_op_smul,
    coe_pieceRightModule_smul, coe_pieceLeftModule_smul, opGradeZeroRingEquiv_apply,
    unop_op, op_mul]

/-- Compatibility with the right action of the opposite base. -/
theorem oppositeLetter_op_smul (s : S₀ᵐᵒᵖ) (x : O V) :
    G.oppositeLetter (op s • x) = op (G.opGradeZeroRingEquiv s) • G.oppositeLetter x := by
  apply Subtype.ext
  simp only [coe_oppositeLetter, OppositeBimodule.carrierAddEquiv_opOp_smul,
    coe_pieceRightModule_smul, coe_pieceLeftModule_smul, opGradeZeroRingEquiv_apply,
    unop_op, op_mul]

end Actions

variable [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1
local notation "O" => OppositeBimodule k S₀

local notation "C" => congrAlong G.opGradeZeroRingEquiv.toEquiv G.oppositeLetter
  G.oppositeLetter G.oppositeLetter_op_smul G.oppositeLetter_smul

/-- Reversal followed by transport from the opposite base to the base of the opposite. -/
def oppositePair : G.firstLetterStrand 1 ≃ₗ[k] G.opposite.firstLetterStrand 1 :=
  (OppositeBimodule.tensorEquiv k S₀ V V).trans C

/-- On a pure tensor the reversal interchanges the two letters. -/
@[simp] theorem oppositePair_tmul (x y : V) :
    G.oppositePair (G.firstLetterTmul x y) =
      G.opposite.firstLetterTmul (G.oppositeLetter (OppositeBimodule.of k S₀ V y))
        (G.oppositeLetter (OppositeBimodule.of k S₀ V x)) := by
  simp only [oppositePair, LinearEquiv.trans_apply, firstLetterTmul,
    OppositeBimodule.tensorEquiv_tmul, congrAlong_tmul]

/-- Reversal intertwines the two degree-two multiplication maps. -/
theorem firstLetterMul_oppositePair (z : G.firstLetterStrand 1) :
    (G.opposite.firstLetterMul 1 (G.oppositePair z)).val = op (G.firstLetterMul 1 z).val := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    rw [oppositePair_tmul, firstLetterMul_tmul, firstLetterMul_tmul]
    simp only [coe_oppositeLetter, OppositeBimodule.carrierAddEquiv_of, op_mul]
  | ha x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy, op_add]

/-- Reversal identifies the relation kernels on arbitrary sums of words. -/
theorem oppositePair_mem_degreeTwoRelations_iff (z : G.firstLetterStrand 1) :
    G.oppositePair z ∈ G.opposite.degreeTwoRelations ↔ z ∈ G.degreeTwoRelations := by
  rw [mem_degreeTwoRelations_iff, mem_degreeTwoRelations_iff,
    ← Submodule.coe_eq_zero, firstLetterMul_oppositePair]
  simp

/-- The quadratic relations of the opposite grading are the transported opposite relations. -/
theorem mem_degreeTwoRelations_opposite_iff (z : BalancedTensorProduct k S₀ᵐᵒᵖ (O V) (O V)) :
    C z ∈ G.opposite.degreeTwoRelations ↔ z ∈ oppositeRelations G.degreeTwoRelations := by
  obtain ⟨r, rfl⟩ := (OppositeBimodule.tensorEquiv k S₀ V V).surjective z
  rw [tensorEquiv_mem_oppositeRelations_iff]
  exact G.oppositePair_mem_degreeTwoRelations_iff r

end TauCeti.InternalGrading
