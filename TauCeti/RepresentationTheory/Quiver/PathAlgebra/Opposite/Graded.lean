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

open CategoryTheory _root_.Quiver MulOpposite

universe w u v m

variable (k : Type w) (Q : Type u) [Quiver.{v} Q] [Finite Q]
attribute [local instance] finiteOppositeVertices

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
    change pEquiv (ofPath (oppositePaths.symm p.val)) = op (ofPath p.val)
    rw [oppositeQuiverAlgEquiv_ofPath, Equiv.apply_symm_apply]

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
@[expose] def gradedRightPathEquivalence : GradedModuleCat.{m} (integerGrade k Qᵒᵖ) ≌
    GradedModuleCat.{m} (G₀).opposite.piece :=
  (GradedModuleCat.restrictScalarsEquivalenceOfAlgEquiv (oppositeQuiverAlgEquiv k Q)
    (fun {j x} => oppositeQuiverAlgEquiv_mem k Q j x)).symm

/-- Transport from the opposite quiver commutes with the positive unit internal shift. -/
def gradedRightPathShift (M : GradedModuleCat.{m} (integerGrade k Qᵒᵖ)) :
    (gradedRightPathEquivalence k Q).functor.obj (M.shiftObj 1) ≅
      ((gradedRightPathEquivalence k Q).functor.obj M).shiftObj 1 := by
  let he := fun {i : ℤ} {a : pathAlgebra k Qᵒᵖ} => oppositeQuiverAlgEquiv_mem k Q i a
  have hf : (gradedRightPathEquivalence k Q).functor =
      GradedModuleCat.restrictScalars.{m} (pEquiv).symm.toAlgHom
        (GradedModuleCat.symm_map_mem_of_algEquiv
          (fun {i a} => oppositeQuiverAlgEquiv_mem k Q i a)) :=
    GradedModuleCat.restrictScalarsEquivalenceOfAlgEquiv_inverse (pEquiv) @he
  rw [hf]
  exact (GradedModuleCat.restrictScalarsShiftIso _ _).app M

end TauCeti.PathAlgebra
