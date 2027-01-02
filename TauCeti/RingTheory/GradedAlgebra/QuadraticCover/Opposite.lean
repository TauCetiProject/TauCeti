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

variable [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1
local notation "O" => OppositeBimodule k S₀

local notation "C" => congrAlong G.opGradeZeroRingEquiv.toEquiv (G.oppositePieceEquiv 1)
  (G.oppositePieceEquiv 1) (G.oppositePieceEquiv_op_smul 1) (G.oppositePieceEquiv_smul 1)

/-- Reversal identifies the relation kernels on arbitrary sums of words. -/
@[simp↓] theorem firstLetterStrandOppositeEquiv_mem_degreeTwoRelations_iff
    (z : G.firstLetterStrand 1) :
    G.firstLetterStrandOppositeEquiv z ∈ G.opposite.degreeTwoRelations ↔
      z ∈ G.degreeTwoRelations := by
  rw [mem_degreeTwoRelations_iff, mem_degreeTwoRelations_iff,
    ← Submodule.coe_eq_zero, firstLetterMul_firstLetterStrandOppositeEquiv]
  simp

/-- The opposite relations lie in the balanced tensor square of the opposite degree-one
bimodule over the opposite degree-zero ring. The map `C` transports the base ring via
`G.opGradeZeroRingEquiv` and both factors via `G.oppositePieceEquiv 1`. It identifies these
relations with the quadratic relations of the opposite grading. -/
@[simp↓] theorem congrAlong_mem_opposite_degreeTwoRelations_iff
    (z : BalancedTensorProduct k S₀ᵐᵒᵖ (O V) (O V)) :
    C z ∈ G.opposite.degreeTwoRelations ↔ z ∈ oppositeRelations G.degreeTwoRelations := by
  obtain ⟨r, rfl⟩ := (OppositeBimodule.tensorEquiv k S₀ V V).surjective z
  rw [tensorEquiv_mem_oppositeRelations_iff, ← firstLetterStrandOppositeEquiv_apply,
    firstLetterStrandOppositeEquiv_mem_degreeTwoRelations_iff]

end TauCeti.InternalGrading
