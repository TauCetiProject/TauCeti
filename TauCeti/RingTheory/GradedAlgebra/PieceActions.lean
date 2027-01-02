/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted from the unpublished KoszulNativeOppositePair and KoszulLeftNativeDual
by The Tau Ceti contributors. -/

module

public import Mathlib.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Module.GradedModule.Opposite
public import TauCeti.Algebra.Module.Opposite
public import TauCeti.RingTheory.GradedAlgebra.Internal

/-!
# Multiplication actions on homogeneous pieces

Left and right multiplication by degree-zero elements preserves every homogeneous piece.
The two actions commute and are compatible with the ground semiring action. The instances in
this file can be enabled locally when treating a homogeneous piece as a bimodule or the ambient
algebra as a graded module under multiplication.

In each degree, `oppositePieceEquiv` identifies the opposite bimodule of the homogeneous
piece with the piece of the same degree in the opposite grading. It transports both the
left and right degree-zero actions along `opGradeZeroRingEquiv`.

These actions support a presentation adapted from an earlier unpublished formalization by
The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite

universe u v

variable {k : Type v} {A : Type u}

section DegreeZero

variable [CommSemiring k] [Semiring A] [Algebra k A]
    {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    (G : InternalGrading k A ι) [SetLike.GradedMonoid G.piece]

attribute [local instance] gradedAlgebra

/-- The ground action agrees with the regular left action on the degree-zero algebra. -/
local instance gradeZeroLeftTower : IsScalarTower k (G.piece 0) (G.piece 0) :=
  inferInstanceAs (IsScalarTower k (SetLike.GradeZero.subalgebra G.piece)
    (SetLike.GradeZero.subalgebra G.piece))

/-- The ground action agrees with the regular right action on the degree-zero algebra. -/
local instance gradeZeroRightTower : IsScalarTower k (G.piece 0)ᵐᵒᵖ (G.piece 0) :=
  inferInstanceAs (IsScalarTower k (SetLike.GradeZero.subalgebra G.piece)ᵐᵒᵖ
    (SetLike.GradeZero.subalgebra G.piece))

/-- The degree-zero semiring acts on each piece by multiplication on the left. -/
local instance pieceLeftModule (p : ι) : Module (G.piece 0) (G.piece p) := by
  letI : Module (G.piece 0) A :=
    Module.compHom A (SetLike.GradeZero.subalgebra G.piece).val.toRingHom
  letI : SMul (G.piece 0) (G.piece p) :=
    ⟨fun s x => ⟨s.val * x.val, by simpa using SetLike.mul_mem_graded s.prop x.prop⟩⟩
  exact Function.Injective.module (G.piece 0) (G.piece p).subtype.toAddMonoidHom
    Subtype.val_injective (fun _ _ => rfl)

/-- Coercion to the ambient algebra identifies the left degree-zero action with multiplication. -/
@[simp] theorem coe_pieceLeftModule_smul {p : ι} (s : G.piece 0) (x : G.piece p) :
    ((s • x : G.piece p) : A) = (s : A) * x := rfl

/-- The opposite degree-zero semiring acts on each piece by multiplication on the right. -/
local instance pieceRightModule (p : ι) : Module (G.piece 0)ᵐᵒᵖ (G.piece p) := by
  letI : Module (G.piece 0)ᵐᵒᵖ A :=
    Module.compHom A (SetLike.GradeZero.subalgebra G.piece).val.toRingHom.op
  letI : SMul (G.piece 0)ᵐᵒᵖ (G.piece p) :=
    ⟨fun s x => ⟨x.val * s.unop.val, by simpa using SetLike.mul_mem_graded x.prop s.unop.prop⟩⟩
  exact Function.Injective.module (G.piece 0)ᵐᵒᵖ (G.piece p).subtype.toAddMonoidHom
    Subtype.val_injective (fun _ _ => rfl)

/-- Coercion to the ambient algebra identifies the right degree-zero action with multiplication. -/
@[simp] theorem coe_pieceRightModule_smul {p : ι} (s : G.piece 0) (x : G.piece p) :
    ((op s • x : G.piece p) : A) = (x : A) * s := rfl

/-- The left action on each piece extends the ground semiring scalar action. -/
local instance pieceLeftTower (p : ι) : IsScalarTower k (G.piece 0) (G.piece p) where
  smul_assoc a b x := Subtype.ext (smul_mul_assoc a b.val x.val)

/-- The right action on each piece extends the ground semiring scalar action. -/
local instance pieceRightTower (p : ι) : IsScalarTower k (G.piece 0)ᵐᵒᵖ (G.piece p) where
  smul_assoc a b x := Subtype.ext (mul_smul_comm a x.val b.unop.val)

/-- Associativity makes the two degree-zero actions on each piece commute. -/
local instance pieceActionsComm (p : ι) : SMulCommClass (G.piece 0) (G.piece 0)ᵐᵒᵖ (G.piece p) where
  smul_comm a b x := Subtype.ext (mul_assoc a.val x.val b.unop.val).symm

end DegreeZero

section AmbientAlgebra

variable [Semiring k] [Semiring A] [Module k A]

section

variable {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    (G : InternalGrading k A ι) [SetLike.GradedMonoid G.piece]

/-- The degree-zero semiring acts on the ambient algebra by left multiplication. -/
local instance degreeZeroModule : Module (G.piece 0) A :=
  inferInstanceAs (Module (SetLike.GradeZero.subsemiring G.piece) A)

/-- Left multiplication by degree-zero elements commutes with right multiplication. -/
local instance degreeZeroActionsComm : SMulCommClass (G.piece 0) Aᵐᵒᵖ A :=
  inferInstanceAs (SMulCommClass (SetLike.GradeZero.subsemiring G.piece) Aᵐᵒᵖ A)

end

attribute [local instance] degreeZeroModule

/-- Left multiplication by the trivially graded degree-zero semiring preserves each piece. -/
local instance degreeZeroGradedSMul (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece] :
    SetLike.GradedSMul (trivialGrading k (G.piece 0)) G.piece where
  smul_mem {i j s a} hs ha := by
    rcases (mem_trivialGrading_iff k (G.piece 0)).1 hs with rfl | rfl
    · -- The restricted action multiplies by the scalar's ambient value.
      change s.val * a ∈ G.piece (0 + j)
      exact SetLike.mul_mem_graded s.prop ha
    · -- Zero in the degree-zero subtype has ambient value zero at any scalar degree.
      change (0 : A) * a ∈ _
      simp

end AmbientAlgebra

/-- Right multiplication by homogeneous elements respects the grading of the ambient algebra. -/
local instance oppositeGradedSMul [Semiring k] [AddCommMonoid A] [Module k A] [Mul A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMul G.piece] :
    SetLike.GradedSMul G.opposite.piece G.piece := by
  simpa only [ofDecomposition_piece_eq] using instGradedSMulOppositeSelf G.piece

section Letters

variable [Semiring k] [AddCommMonoid A] [Module k A] (G : InternalGrading k A ℤ)

variable (p : ℤ)

local notation "S₀" => G.piece 0
local notation "V" => G.piece p
local notation "O" => OppositeBimodule k S₀

/-- Identify each opposite bimodule with the corresponding piece of the opposite grading. -/
def oppositePieceEquiv : O V ≃ₗ[k] G.opposite.piece p :=
  (OppositeBimodule.of k S₀ V).symm.trans (G.isHomogeneous_op.pieceEquiv p)

/-- The component comparison takes the opposite of the underlying algebra element. -/
@[simp] theorem coe_oppositePieceEquiv (x : O V) :
    (G.oppositePieceEquiv p x).val = op (OppositeBimodule.carrierAddEquiv k S₀ V x).val := by
  simp only [oppositePieceEquiv, LinearEquiv.trans_apply,
    LinearMap.IsHomogeneous.coe_pieceEquiv_apply, OppositeBimodule.of_symm_apply, coe_opLinearEquiv]

/-- The inverse comparison forgets the opposite on the underlying algebra element. -/
@[simp] theorem coe_oppositePieceEquiv_symm (x : G.opposite.piece p) :
    (OppositeBimodule.carrierAddEquiv k S₀ V ((G.oppositePieceEquiv p).symm x)).val =
      x.val.unop := by
  rw [← unop_op (OppositeBimodule.carrierAddEquiv k S₀ V _).val,
    ← coe_oppositePieceEquiv, LinearEquiv.apply_symm_apply]

end Letters

section Actions

attribute [local instance] pieceLeftModule pieceRightModule

variable [CommSemiring k] [Semiring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

variable (p : ℤ)

local notation "S₀" => G.piece 0
local notation "V" => G.piece p
local notation "O" => OppositeBimodule k S₀

/-- Compatibility with the left action of the opposite base. -/
@[simp] theorem oppositePieceEquiv_smul (s : S₀ᵐᵒᵖ) (x : O V) :
    G.oppositePieceEquiv p (s • x) = G.opGradeZeroRingEquiv s • G.oppositePieceEquiv p x := by
  obtain ⟨a, rfl⟩ := op_surjective s
  apply Subtype.ext
  simp only [coe_oppositePieceEquiv, OppositeBimodule.carrierAddEquiv_op_smul,
    coe_pieceRightModule_smul, coe_pieceLeftModule_smul, opGradeZeroRingEquiv_apply,
    unop_op, op_mul]

/-- Compatibility with the right action of the opposite base. -/
@[simp] theorem oppositePieceEquiv_op_smul (s : S₀ᵐᵒᵖ) (x : O V) :
    G.oppositePieceEquiv p (op s • x) =
      op (G.opGradeZeroRingEquiv s) • G.oppositePieceEquiv p x := by
  apply Subtype.ext
  simp only [coe_oppositePieceEquiv, OppositeBimodule.carrierAddEquiv_opOp_smul,
    coe_pieceRightModule_smul, coe_pieceLeftModule_smul, opGradeZeroRingEquiv_apply,
    unop_op, op_mul]

end Actions

end TauCeti.InternalGrading
