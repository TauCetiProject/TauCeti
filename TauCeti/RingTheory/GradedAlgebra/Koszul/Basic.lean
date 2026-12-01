/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.MinimalResolution
public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.DegreeZero
public import TauCeti.Algebra.Module.GradedModule.Opposite
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Koszulity of an internally graded algebra using right modules

We realize the right augmentation module as the regular head of the ordinary opposite algebra.
Over a nonnegative grading with semisimple degree zero, its graded self-Ext detects Koszulity.
The target shift `shiftObj p` places the regular head in degree `p`. The minimal resolution used
in the converse exists by the semisimple graded projective cover theorem.

## References

* A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation theory*,
  Definition 1.1.2 and Proposition 2.1.3.
-/

public section

namespace TauCeti.InternalGrading

open CategoryTheory CategoryTheory.Abelian

universe w uk uA

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
  (G : InternalGrading k A ℤ) [GradedAlgebra G.piece]

/-- The degree-zero ring of the ordinary opposite is the opposite of the degree-zero ring. -/
def opGradeZeroRingEquiv : (G.piece 0)ᵐᵒᵖ ≃+* G.opposite.piece 0 where
  toFun x := ⟨MulOpposite.op (x.unop : A), (G.op_mem_opposite_piece_iff _ _).2 x.unop.prop⟩
  invFun x := MulOpposite.op ⟨x.val.unop, (G.mem_opposite_piece_iff _ _).1 x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The right augmentation module, modeled by the head of the regular left module over
the ordinary opposite. Its underlying degree-zero module is the regular module. -/
noncomputable abbrev rightAugmentationModule (_hneg : ∀ p < 0, G.piece p = ⊥) :
    GradedModuleCat.{uA} G.opposite.piece :=
  gradedPositiveMulQuotient G.opposite.piece (SetLike.one_mem_graded G.opposite.piece)

/-- The grading is nonnegative and the right augmentation module has a graded projective
resolution whose term in homological degree `n` is generated in internal degree `n`. -/
@[expose] def IsRightKoszul : Prop :=
  ∃ hneg : ∀ p < 0, G.piece p = ⊥,
    ∃ r : GradedProjectiveResolution.{uk, uA, uA, uA} G.opposite.piece
      (G.rightAugmentationModule hneg).grading, r.IsLinear

variable (hneg : ∀ p < 0, G.piece p = ⊥)

include hneg

omit [GradedAlgebra G.piece] in
private theorem opposite_nonnegative (p : ℤ) (hp : p < 0) : G.opposite.piece p = ⊥ := by
  simp [hneg p hp]

/-- The right regular head is concentrated in internal degree zero. -/
theorem rightAugmentationModule_piece_eq_bot {p : ℤ} (hp : p ≠ 0) :
    (G.rightAugmentationModule hneg).grading.piece p = ⊥ :=
  gradedPositiveMulQuotient_piece_eq_bot (G.opposite_nonnegative hneg) IsIdempotentElem.one
    (SetLike.one_mem_graded G.opposite.piece) hp

/-- Over a nonnegatively graded algebra with semisimple degree zero, right Koszulity is
equivalent to the diagonal vanishing of the bigraded self-Ext of the right augmentation module.
The target has internal degree `p` and the Ext degree is `n`. -/
theorem isRightKoszul_iff_subsingleton_ext [IsSemisimpleRing (G.piece 0)]
    [HasExt.{w} (GradedModuleCat.{uA} G.opposite.piece)] :
    G.IsRightKoszul ↔ ∀ (n : ℕ) (p : ℤ), (n : ℤ) ≠ p →
      Subsingleton (Ext.{w} (G.rightAugmentationModule hneg)
        ((G.rightAugmentationModule hneg).shiftObj p) n) := by
  let := G.opGradeZeroRingEquiv.isSemisimpleRing
  constructor
  · rintro ⟨_, r, hr⟩ n p hnp
    exact hr.subsingleton_ext_shiftObj_of_ne (fun _ => G.rightAugmentationModule_piece_eq_bot hneg)
      n p hnp
  · intro hExt
    obtain ⟨r, hr, hb⟩ := GradedProjectiveResolution.exists_isMinimal
      (G.opposite_nonnegative hneg) (G.rightAugmentationModule hneg) 0
      (fun _ hp => G.rightAugmentationModule_piece_eq_bot hneg hp.ne)
    exact ⟨hneg, r, (hr.isLinear_iff_subsingleton_ext_gradedPositiveMulQuotient
      (G.opposite_nonnegative hneg) (fun _ => 0) hb).2 hExt⟩

end TauCeti.InternalGrading
