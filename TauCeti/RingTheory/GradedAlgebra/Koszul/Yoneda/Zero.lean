/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Basic
import TauCeti.RingTheory.GradedAlgebra.Internal

/-!
# Degree zero of the relative Yoneda algebra

For a nonnegative grading with degree-zero algebra `S`, the endomorphisms of the right
augmentation module form `S` under composition, and those of the left augmentation module
form its opposite. The identifications intertwine degree-zero Yoneda multiplication:
`x * y` acts by first applying the class of `y`, then the class of `x`.

Adapted from the unpublished AugmentationEnd by The Tau Ceti contributors.
For the comparison in positive degrees see Beilinson, Ginzburg and Soergel,
*Koszul duality patterns in representation theory*, Theorem 2.10.1.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

universe w uk uA

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]

namespace InternalGrading

attribute [local instance] gradedAlgebra

variable (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]
  (hneg : ∀ p < 0, G.piece p = ⊥)

/-- Endomorphisms of the right augmentation module form the degree-zero ring itself. -/
def rightAugmentationEndEquiv : G.piece 0 ≃+* End G.rightAugmentationModule :=
  ((RingEquiv.opOp _).trans G.opGradeZeroRingEquiv.op).trans
    (G.opposite.leftAugmentationEndEquiv (G.opposite_piece_eq_bot_of_neg hneg))

/-- The right-module endomorphism labelled by `a` sends the class of `b` to that of `a * b`. -/
@[simp↓] theorem rightAugmentationEndEquiv_apply (a b : G.piece 0) :
    (G.rightAugmentationEndEquiv hneg a).asHom.hom
      (gradeZeroEquivGradedPositiveMulQuotientOne (G.opposite_piece_eq_bot_of_neg hneg)
        (G.opGradeZeroRingEquiv (MulOpposite.op b))) =
      gradeZeroEquivGradedPositiveMulQuotientOne (G.opposite_piece_eq_bot_of_neg hneg)
        (G.opGradeZeroRingEquiv (MulOpposite.op (a * b))) := by
  rw [MulOpposite.op_mul, map_mul]
  exact G.opposite.leftAugmentationEndEquiv_apply _ _ _

/-- The additive identification of the degree-zero ring with self-Ext in degree zero on
the right augmentation module. -/
def rightAugmentationExtZero [HasExt.{w} (GradedModuleCat.{uA} G.opposite.piece)] :
    G.piece 0 ≃+ Ext.{w} G.rightAugmentationModule G.rightAugmentationModule 0 :=
  (G.rightAugmentationEndEquiv hneg).toAddEquiv.trans (End.addEquiv.trans Ext.addEquiv₀.symm)

/-- The degree-zero class is represented by the corresponding endomorphism. -/
theorem rightAugmentationExtZero_apply [HasExt.{w} (GradedModuleCat.{uA} G.opposite.piece)]
    (a : G.piece 0) : G.rightAugmentationExtZero hneg a =
      Ext.mk₀ (G.rightAugmentationEndEquiv hneg a).asHom := (rfl)

/-- The unit of the degree-zero ring represents the identity class in self-Ext. -/
@[simp] theorem rightAugmentationExtZero_one [HasExt.{w} (GradedModuleCat.{uA} G.opposite.piece)] :
    G.rightAugmentationExtZero hneg 1 = Ext.mk₀ (𝟙 G.rightAugmentationModule) := by
  simp only [rightAugmentationExtZero_apply, map_one, End.one_asHom]

/-- Composition in degree-zero self-Ext multiplies the coefficients in the order `a * b`
when the class of `b` is followed by the class of `a`. -/
theorem rightAugmentationExtZero_mul [HasExt.{w} (GradedModuleCat.{uA} G.opposite.piece)]
    (a b : G.piece 0) :
    G.rightAugmentationExtZero hneg (a * b) =
      (G.rightAugmentationExtZero hneg b).comp (G.rightAugmentationExtZero hneg a) rfl := by
  rw [rightAugmentationExtZero_apply, map_mul, rightAugmentationExtZero_apply,
    rightAugmentationExtZero_apply]
  exact (Ext.mk₀_comp_mk₀ _ _).symm

end InternalGrading

end TauCeti
