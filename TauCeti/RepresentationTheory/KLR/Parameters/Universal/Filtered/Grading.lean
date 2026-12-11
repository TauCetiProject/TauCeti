/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Filtered.Basic
public import TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Filtered.Grading

/-!
# Degrees of the universal filtered parameters

The leading parameters lie in degree zero; their inverses then lie in degree zero by
`Units.val_inv_mem_graded`. Retained lower parameters belong to the graded piece indexed by
twice their missing symmetrizer weight. Coefficients above the filtered bound vanish and
belong to every graded piece.

These memberships are the coefficient-side input for making the quadratic relations
homogeneous; the matching identity on the dot side, for monomials at or below the filtered
bound, is `TauCeti.KLR.natCast_coefficientDegree_add_dotDegrees_eq_two_mul_crossingDegree`
in `TauCeti.RepresentationTheory.KLR.Parameters.Grading`.
The coefficient grading is constructed independently in the coefficient layer.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I : Type*} {A : SymmetrizableDatum I}

namespace Parameters

/-- The leading parameters of the universal filtered family have degree zero. -/
theorem universalFiltered_t_mem_grading (i j : I) (h : i ≠ j) :
    ((universalFiltered A).t i j h : FilteredCoefficients A) ∈
      FilteredCoefficients.grading A 0 := by
  rw [universalFiltered_t]
  exact FilteredCoefficients.unit_mem_grading A _

/-- Retained lower parameters belong to the graded piece indexed by twice their missing
symmetrizer weight. Parameters above the filtered bound vanish and belong to every graded
piece, including the one specified here. -/
theorem universalFiltered_s_mem_grading (i j : I) (h : i ≠ j)
    (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)) :
    (universalFiltered A).s i j h p q ∈
      FilteredCoefficients.grading A (coefficientDegree A i j p q) := by
  classical
  rw [universalFiltered_s]
  split_ifs with hw
  · convert FilteredCoefficients.lowerVar_mem_grading A _ using 2
    simp only [LowerIndex.coefficientDegree_lowerIndex, Fin.val_cast]
  · exact Submodule.zero_mem _

end Parameters

end TauCeti.KLR
