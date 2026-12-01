/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.DualNumber.Grading
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Generators

/-!
# A non-Koszul grading on the dual numbers

The dual numbers with their infinitesimal generator in internal degree two
are not right Koszul: their augmentation ideal is nonzero but has no degree-one generators.
Over a field, the right augmentation module therefore has a nonzero off-diagonal graded self-Ext.
-/

public section

namespace TauCeti

variable (k : Type*) [CommRing k] [Nontrivial k]

/-- Use the existing degree-two grading in the right Koszulity example. -/
noncomputable local instance : GradedAlgebra (dualNumberIntegerInternalGrading k).piece :=
  dualNumberIntegerGradedAlgebra k

/-- The grading of the dual numbers with the infinitesimal generator in degree two
is not right Koszul. -/
theorem dualNumberIntegerInternalGrading_not_isRightKoszul :
    ¬ (dualNumberIntegerInternalGrading k).IsRightKoszul := by
  let G := dualNumberIntegerInternalGrading k
  intro hk
  have hone : G.piece 1 = ⊥ :=
    by simpa [G] using dualNumberIntegerGrade_eq_bot k (d := 1) (by decide) (by decide)
  have hspan := hk.gradedPositiveMulIdeal_one_eq_span G
  have hh : G.opposite.piece 1 = ⊥ := (G.opposite_piece_eq_bot_iff 1).2 hone
  have hm : MulOpposite.op (DualNumber.eps : DualNumber k) ∈ G.opposite.piece 2 :=
    (G.op_mem_opposite_piece_iff _ _).2 (by simpa [G] using eps_mem_dualNumberIntegerGrade_two k)
  have hx := mul_mem_gradedPositiveMulIdeal G.opposite.piece
    (e := 1) (by decide : (0 : ℤ) < 2) hm
  rw [hspan, hh] at hx
  apply DualNumber.eps_ne_zero (R := k)
  have hz : MulOpposite.op (DualNumber.eps : DualNumber k) = 0 := by simpa using hx
  exact congrArg MulOpposite.unop hz

section Field

open CategoryTheory CategoryTheory.Abelian

universe u v

variable (F : Type u) [Field F]
  [HasExt.{v} (GradedModuleCat.{u} (dualNumberIntegerInternalGrading F).opposite.piece)]

/-- With the generator in degree two, the right augmentation module over the dual numbers
has a nonzero off-diagonal graded self-extension in some bidegree. -/
theorem dualNumberIntegerInternalGrading_exists_offDiagonalExt :
    let S := (dualNumberIntegerInternalGrading F).rightAugmentationModule
    ∃ (n : ℕ) (p : ℤ), (n : ℤ) ≠ p ∧ ¬ Subsingleton (Ext S (S.shiftObj p) n) := by
  let G := dualNumberIntegerInternalGrading F
  let : IsSemisimpleRing (G.piece 0) :=
    (dualNumberIntegerGradeZeroRingEquiv F).symm.isSemisimpleRing
  dsimp only
  by_contra! h
  exact dualNumberIntegerInternalGrading_not_isRightKoszul F
    ((G.isRightKoszul_iff_subsingleton_ext
      (dualNumberIntegerInternalGrading_piece_eq_bot_of_neg F)).2 h)

end Field

end TauCeti
