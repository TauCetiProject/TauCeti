/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit

/-!
# The multiplication strands of the right augmentation presentation

Multiplying the first letter of a word by its remaining letters gives a map from
the degree-one bimodule tensored over degree zero with each homogeneous component.
The strand in suffix degree zero identifies with the degree-one piece by the tensor unit.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite

universe u v

variable {k : Type v} {A : Type u}

section PieceActions

variable [CommSemiring k] [Semiring A] [Algebra k A]
    {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    (G : InternalGrading k A ι) [SetLike.GradedMonoid G.piece]

/-- The degree-zero ring acts on each piece by multiplication on the left. -/
local instance pieceLeftModule (p : ι) : Module (G.piece 0) (G.piece p) := by
  letI : Module (G.piece 0) A :=
    Module.compHom A (SetLike.GradeZero.subalgebra G.piece).val.toRingHom
  letI : SMul (G.piece 0) (G.piece p) :=
    ⟨fun s x => ⟨s.val * x.val, by simpa using SetLike.mul_mem_graded s.prop x.prop⟩⟩
  exact Function.Injective.module (G.piece 0) (G.piece p).subtype.toAddMonoidHom
    Subtype.val_injective (fun _ _ => rfl)

/-- The opposite degree-zero ring acts on each piece by multiplication on the right. -/
local instance pieceRightModule (p : ι) : Module (G.piece 0)ᵐᵒᵖ (G.piece p) := by
  letI : Module (G.piece 0)ᵐᵒᵖ A :=
    Module.compHom A (SetLike.GradeZero.subalgebra G.piece).val.toRingHom.op
  letI : SMul (G.piece 0)ᵐᵒᵖ (G.piece p) :=
    ⟨fun s x => ⟨x.val * s.unop.val, by simpa using SetLike.mul_mem_graded x.prop s.unop.prop⟩⟩
  exact Function.Injective.module (G.piece 0)ᵐᵒᵖ (G.piece p).subtype.toAddMonoidHom
    Subtype.val_injective (fun _ _ => rfl)

/-- The left action on each piece extends the ground-ring scalar action. -/
local instance pieceLeftTower (p : ι) : IsScalarTower k (G.piece 0) (G.piece p) where
  smul_assoc a b x := Subtype.ext (smul_mul_assoc a b.val x.val)

/-- The right action on each piece extends the ground-ring scalar action. -/
local instance pieceRightTower (p : ι) : IsScalarTower k (G.piece 0)ᵐᵒᵖ (G.piece p) where
  smul_assoc a b x := Subtype.ext (mul_smul_comm a x.val b.unop.val)

/-- Associativity makes the two degree-zero actions on each piece commute. -/
local instance pieceActionsComm (p : ι) : SMulCommClass (G.piece 0) (G.piece 0)ᵐᵒᵖ (G.piece p) where
  smul_comm a b x := Subtype.ext (mul_assoc a.val x.val b.unop.val).symm

end PieceActions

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

/-- At suffix degree zero, strand multiplication is the balanced tensor unit equivalence. -/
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
