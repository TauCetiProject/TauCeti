/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Degree-zero actions on homogeneous pieces

Left and right multiplication by degree-zero elements preserves every homogeneous piece.
The two actions commute and are compatible with the ground semiring action. The instances in
this file can be enabled locally when treating a homogeneous piece as a bimodule.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite

universe u v

variable {k : Type v} {A : Type u}

variable [CommSemiring k] [Semiring A] [Algebra k A]
    {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    (G : InternalGrading k A ι) [SetLike.GradedMonoid G.piece]

/-- The degree-zero semiring acts on each piece by multiplication on the left. -/
local instance pieceLeftModule (p : ι) : Module (G.piece 0) (G.piece p) := by
  letI : Module (G.piece 0) A :=
    Module.compHom A (SetLike.GradeZero.subalgebra G.piece).val.toRingHom
  letI : SMul (G.piece 0) (G.piece p) :=
    ⟨fun s x => ⟨s.val * x.val, by simpa using SetLike.mul_mem_graded s.prop x.prop⟩⟩
  exact Function.Injective.module (G.piece 0) (G.piece p).subtype.toAddMonoidHom
    Subtype.val_injective (fun _ _ => rfl)

/-- The opposite degree-zero semiring acts on each piece by multiplication on the right. -/
local instance pieceRightModule (p : ι) : Module (G.piece 0)ᵐᵒᵖ (G.piece p) := by
  letI : Module (G.piece 0)ᵐᵒᵖ A :=
    Module.compHom A (SetLike.GradeZero.subalgebra G.piece).val.toRingHom.op
  letI : SMul (G.piece 0)ᵐᵒᵖ (G.piece p) :=
    ⟨fun s x => ⟨x.val * s.unop.val, by simpa using SetLike.mul_mem_graded x.prop s.unop.prop⟩⟩
  exact Function.Injective.module (G.piece 0)ᵐᵒᵖ (G.piece p).subtype.toAddMonoidHom
    Subtype.val_injective (fun _ _ => rfl)

/-- The left action on each piece extends the ground semiring scalar action. -/
local instance pieceLeftTower (p : ι) : IsScalarTower k (G.piece 0) (G.piece p) where
  smul_assoc a b x := Subtype.ext (smul_mul_assoc a b.val x.val)

/-- The right action on each piece extends the ground semiring scalar action. -/
local instance pieceRightTower (p : ι) : IsScalarTower k (G.piece 0)ᵐᵒᵖ (G.piece p) where
  smul_assoc a b x := Subtype.ext (mul_smul_comm a x.val b.unop.val)

/-- Associativity makes the two degree-zero actions on each piece commute. -/
local instance pieceActionsComm (p : ι) : SMulCommClass (G.piece 0) (G.piece 0)ᵐᵒᵖ (G.piece p) where
  smul_comm a b x := Subtype.ext (mul_assoc a.val x.val b.unop.val).symm

end TauCeti.InternalGrading
