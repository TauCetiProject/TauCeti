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
are not Koszul: their augmentation ideal is nonzero but has no degree-one generators.
This example uses the existing zigzag grading, not the grading that
places the infinitesimal generator in degree one.
-/

public section

namespace TauCeti

variable (k : Type*) [CommRing k] [Nontrivial k]

/-- Use the existing degree-two grading in the right Koszulity example. -/
noncomputable local instance : GradedAlgebra (dualNumberIntegerInternalGrading k).piece :=
  by rw [dualNumberIntegerInternalGrading_piece]; exact dualNumberIntegerGradedAlgebra k

/-- The grading of the dual numbers with the infinitesimal generator in degree two
is not right Koszul. -/
theorem dualNumberIntegerInternalGrading_not_isRightKoszul :
    ¬ (dualNumberIntegerInternalGrading k).IsRightKoszul := by
  let G := dualNumberIntegerInternalGrading k
  intro hk
  have hneg : ∀ p < 0, G.piece p = ⊥ :=
    fun _ hp => by simpa [G] using dualNumberIntegerGrade_eq_bot_of_neg k hp
  have hone : G.piece 1 = ⊥ :=
    by simpa [G] using dualNumberIntegerGrade_eq_bot k (d := 1) (by decide) (by decide)
  have hspan := hk.augmentationIdeal_eq_span G hneg
  have hh : G.opposite.piece 1 = ⊥ := by simp [hone]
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

private noncomputable def dualNumberIntegerGradeZeroRingEquiv :
    (dualNumberIntegerInternalGrading F).piece 0 ≃+* F :=
  RingEquiv.ofBijective
    ({
      toFun := fun x => x.val.fst
      map_one' := TrivSqZeroExt.fst_one
      map_mul' := fun x y => TrivSqZeroExt.fst_mul x.val y.val
      map_zero' := TrivSqZeroExt.fst_zero
      map_add' := fun x y => TrivSqZeroExt.fst_add x.val y.val } :
        (dualNumberIntegerInternalGrading F).piece 0 →+* F)
    (by
      have hpiece : (dualNumberIntegerInternalGrading F).piece 0 = dualNumberGrade F 0 := by
        rw [dualNumberIntegerInternalGrading_piece, ← Nat.cast_zero, dualNumberIntegerGrade_ofNat]
      constructor
      · intro x y hxy
        have hx := (mem_dualNumberGrade_zero F).1
          (show x.val ∈ dualNumberGrade F 0 by rw [← hpiece]; exact x.prop)
        have hy := (mem_dualNumberGrade_zero F).1
          (show y.val ∈ dualNumberGrade F 0 by rw [← hpiece]; exact y.prop)
        exact Subtype.ext (TrivSqZeroExt.ext hxy (hx.trans hy.symm))
      · intro x
        exact ⟨⟨TrivSqZeroExt.inl x, by
          rw [hpiece]
          exact inl_mem_dualNumberGrade_zero F x⟩, rfl⟩)

/-- With the generator in degree two, the right augmentation module over the dual numbers
has a nonzero off-diagonal graded self-extension in some bidegree. -/
theorem dualNumberIntegerInternalGrading_exists_offDiagonalExt :
    ∃ (n : ℕ) (p : ℤ), (n : ℤ) ≠ p ∧
      ¬ Subsingleton (Ext (dualNumberIntegerInternalGrading F).rightAugmentationModule
        ((dualNumberIntegerInternalGrading F).rightAugmentationModule.shiftObj p) n) := by
  let G := dualNumberIntegerInternalGrading F
  let : IsSemisimpleRing (G.piece 0) :=
    (dualNumberIntegerGradeZeroRingEquiv F).symm.isSemisimpleRing
  have hneg : ∀ p < 0, G.piece p = ⊥ :=
    fun _ hp => by simpa [G] using dualNumberIntegerGrade_eq_bot_of_neg F hp
  by_contra! h
  exact dualNumberIntegerInternalGrading_not_isRightKoszul F
    ((G.isRightKoszul_iff_subsingleton_ext hneg).2 h)

end Field

end TauCeti
