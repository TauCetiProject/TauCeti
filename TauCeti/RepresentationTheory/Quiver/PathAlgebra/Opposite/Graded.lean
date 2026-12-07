/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars
public import TauCeti.Algebra.Module.GradedModule.Opposite
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Opposite.Quiver

/-!
# Graded right modules over a directed path algebra

The opposite-quiver path isomorphism respects the original integer length grading.
Restriction gives an equivalence to the graded modules over the ordinary opposite
of the original path algebra.
-/

public noncomputable section

namespace TauCeti.PathAlgebra

open CategoryTheory _root_.Quiver MulOpposite TauCeti.Quiver

universe w u v m

variable (k : Type w) (Q : Type u) [Quiver.{v} Q] [Finite Q]

attribute [local instance] integerGradedAlgebra
local notation "G₀" => InternalGrading.ofDecomposition (integerGrade k Q)
local notation "pEquiv" => oppositeQuiverAlgEquiv k Q

section Grading

variable [CommSemiring k]

private theorem oppositeQuiverAlgEquiv_map_grade (n : ℕ) :
    (grade k Qᵒᵖ n).map (pEquiv).toLinearMap =
      (grade k Q n).map (opLinearEquiv k).toLinearMap := by
  rw [grade_eq_span_range, grade_eq_span_range, Submodule.map_span, Submodule.map_span,
    ← Set.range_comp, ← Set.range_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨⟨oppositePaths p.val, (oppositePaths_length p.val).trans p.prop⟩, ?_⟩
    exact (oppositeQuiverAlgEquiv_ofPath k Q p.val).symm
  · rintro ⟨p, rfl⟩
    refine ⟨⟨oppositePaths.symm p.val, (oppositePaths_symm_length p.val).trans p.prop⟩, ?_⟩
    simp only [Function.comp_apply, AlgEquiv.toLinearMap_apply, coe_opLinearEquiv_toLinearMap,
      oppositeQuiverAlgEquiv_ofPath, Equiv.apply_symm_apply]

/-- Reversal between opposite quivers identifies the integer path-length gradings. -/
theorem oppositeQuiverAlgEquiv_mem (j : ℤ) (x : pathAlgebra k Qᵒᵖ) :
    pEquiv x ∈ (G₀).opposite.piece j ↔ x ∈ integerGrade k Qᵒᵖ j := by
  have hmap : (integerGrade k Qᵒᵖ j).map (pEquiv).toLinearMap =
      (integerGrade k Q j).map (opLinearEquiv k).toLinearMap := by
    rcases lt_or_ge j 0 with hj | hj
    · simp only [integerGrade_eq_bot_of_neg k Q hj, integerGrade_eq_bot_of_neg k Qᵒᵖ hj,
        Submodule.map_bot]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    simpa only [integerGrade_ofNat] using oppositeQuiverAlgEquiv_map_grade k Q n
  rw [InternalGrading.opposite_piece, InternalGrading.ofDecomposition_piece, ← hmap,
    Submodule.mem_map_equiv]
  simp only [AlgEquiv.coe_symm_toLinearEquiv, AlgEquiv.symm_apply_apply]

end Grading

variable [CommRing k]

/-- Interpret graded left modules over the opposite quiver as graded right modules over the
original path algebra. -/
def gradedRightPathEquivalence : GradedModuleCat.{m} (integerGrade k Qᵒᵖ) ≌
    GradedModuleCat.{m} (G₀).opposite.piece :=
  (GradedModuleCat.restrictScalarsEquivalenceOfAlgEquiv (pEquiv)
    (fun {j x} => oppositeQuiverAlgEquiv_mem k Q j x)).symm

/-- Transport to graded right modules is restriction along the inverse path-algebra isomorphism. -/
@[simp]
theorem gradedRightPathEquivalence_functor :
    (gradedRightPathEquivalence k Q).functor =
      GradedModuleCat.restrictScalars.{m} (pEquiv).symm.toAlgHom
        (GradedModuleCat.symm_map_mem_of_algEquiv
          (fun {j x} => oppositeQuiverAlgEquiv_mem k Q j x)) :=
  GradedModuleCat.restrictScalarsEquivalenceOfAlgEquiv_inverse (pEquiv)
    (fun {j x} => oppositeQuiverAlgEquiv_mem k Q j x)

/-- Transport from the opposite quiver is additive. -/
instance gradedRightPathEquivalence_additive :
    (gradedRightPathEquivalence.{w, u, v, m} k Q).functor.Additive := by
  rw [gradedRightPathEquivalence_functor]
  infer_instance

/-- Transport from the opposite quiver commutes naturally with the positive unit internal shift. -/
def gradedRightPathShiftIso :
    (GradedModuleCat.shift (integerGrade k Qᵒᵖ)).functor ⋙
        (gradedRightPathEquivalence.{w, u, v, m} k Q).functor ≅
      (gradedRightPathEquivalence k Q).functor ⋙
        (GradedModuleCat.shift (G₀).opposite.piece).functor :=
  let h := gradedRightPathEquivalence_functor.{w, u, v, m} k Q
  eqToIso (congrArg ((GradedModuleCat.shift (integerGrade k Qᵒᵖ)).functor ⋙ ·) h) ≪≫
    GradedModuleCat.restrictScalarsShiftIso (pEquiv).symm.toAlgHom
      (GradedModuleCat.symm_map_mem_of_algEquiv
        (fun {j x} => oppositeQuiverAlgEquiv_mem k Q j x)) ≪≫
    eqToIso (congrArg (· ⋙ (GradedModuleCat.shift (G₀).opposite.piece).functor) h.symm)

/-- Transport from the opposite quiver commutes with the positive unit internal shift. -/
abbrev gradedRightPathShift (M : GradedModuleCat.{m} (integerGrade k Qᵒᵖ)) :
    (gradedRightPathEquivalence k Q).functor.obj (M.shiftObj 1) ≅
      ((gradedRightPathEquivalence k Q).functor.obj M).shiftObj 1 :=
  (gradedRightPathShiftIso k Q).app M

/-- Shifting an opposite-quiver module and then transporting gives the same graded module as
transporting and then shifting. -/
theorem gradedRightPathEquivalence_obj_shiftObj (M : GradedModuleCat.{m} (integerGrade k Qᵒᵖ)) :
    (gradedRightPathEquivalence k Q).functor.obj (M.shiftObj 1) =
      ((gradedRightPathEquivalence k Q).functor.obj M).shiftObj 1 := by
  simpa only [gradedRightPathEquivalence_functor, Functor.comp_obj,
    GradedModuleCat.shift_functor_obj]
    using GradedModuleCat.restrictScalars_shift_obj (pEquiv).symm.toAlgHom
      (GradedModuleCat.symm_map_mem_of_algEquiv
        (fun {j x} => oppositeQuiverAlgEquiv_mem k Q j x)) M

/-- The shift comparison is the identity under the equality of the shifted modules. -/
@[simp]
theorem gradedRightPathShiftIso_hom_app (M : GradedModuleCat.{m} (integerGrade k Qᵒᵖ)) :
    (gradedRightPathShiftIso k Q).hom.app M =
      eqToHom (gradedRightPathEquivalence_obj_shiftObj k Q M) := by
  simp only [gradedRightPathShiftIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
    GradedModuleCat.restrictScalarsShiftIso_hom_app, eqToHom_trans]
  -- The shift functor computes to `shiftObj 1`, so the transports use proofs of the same equality.
  exact congrArg eqToHom (Subsingleton.elim _ _)

/-- The inverse shift comparison is the identity under the reverse equality of shifted modules. -/
@[simp]
theorem gradedRightPathShiftIso_inv_app (M : GradedModuleCat.{m} (integerGrade k Qᵒᵖ)) :
    (gradedRightPathShiftIso k Q).inv.app M =
      eqToHom (gradedRightPathEquivalence_obj_shiftObj k Q M).symm := by
  exact (Iso.inv_eq_inv ((gradedRightPathShiftIso k Q).app M)
    (eqToIso (gradedRightPathEquivalence_obj_shiftObj k Q M))).2
      (gradedRightPathShiftIso_hom_app k Q M)

end TauCeti.PathAlgebra
