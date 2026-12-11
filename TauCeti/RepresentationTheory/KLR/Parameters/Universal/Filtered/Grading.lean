/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Filtered.Basic
public import TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Filtered.Grading
public import TauCeti.RepresentationTheory.KLR.CrossingDegree
import Mathlib.Tactic.LinearCombination

/-!
# Degrees of the universal filtered parameters

The leading parameters and their inverses lie in degree zero. Each lower parameter has twice
its missing symmetrizer weight as degree, making the quadratic relations homogeneous:
`Parameters.natCast_coefficientDegree_add_dotDegree` adds the dot degrees of a filtered
monomial to its coefficient degree and obtains twice the crossing degree.
The coefficient grading is constructed independently in the coefficient layer.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I : Type*} {A : SymmetrizableDatum I}

namespace Parameters

/-- Below the filtered weight bound, the coefficient degree and the doubled weights of the dots
together give the degree of the quadratic relation, twice the crossing degree. -/
theorem natCast_coefficientDegree_add_dotDegree {i j : I} (h : i ≠ j) {p q : ℕ}
    (hw : A.symmetrizer i * p + A.symmetrizer j * q ≤ A.symmetrizer i * edgeDegree A i j) :
    (coefficientDegree A i j p q : ℤ) + p * (2 * A.symmetrizer i) + q * (2 * A.symmetrizer j) =
      2 * A.crossingDegree i j := by
  rw [coefficientDegree_def, A.crossingDegree_eq_neg_symmetrizer_mul_cartan]
  have he := natCast_edgeDegree A h
  push_cast [hw]
  linear_combination 2 * (A.symmetrizer i : ℤ) * he

/-- The leading parameters of the universal filtered family have degree zero. -/
theorem universalFiltered_t_mem_grading (i j : I) (h : i ≠ j) :
    ((universalFiltered A).t i j h : FilteredCoefficients A) ∈
      FilteredCoefficients.grading A 0 := by
  rw [universalFiltered_t]
  exact FilteredCoefficients.unit_mem_grading A _

/-- Inverses of the leading parameters of the universal filtered family have degree zero. -/
theorem universalFiltered_t_inv_mem_grading (i j : I) (h : i ≠ j) :
    (↑(((universalFiltered A).t i j h)⁻¹) : FilteredCoefficients A) ∈
      FilteredCoefficients.grading A 0 := by
  rw [universalFiltered_t]
  exact FilteredCoefficients.unit_inv_mem_grading A _

/-- The lower parameters have precisely the degrees required to make every term of the
quadratic relation polynomial have its Cartan degree: twice their missing symmetrizer weight.
Parameters above the filtered bound are zero, so the formula also holds there. -/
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
