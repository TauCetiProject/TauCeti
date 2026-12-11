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

The leading parameters and their inverses lie in degree zero. Each lower parameter has twice
its missing symmetrizer weight as degree, making the quadratic relations homogeneous.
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

/-- Inverses of the leading parameters of the universal filtered family have degree zero. -/
theorem universalFiltered_t_inv_mem_grading (i j : I) (h : i ≠ j) :
    (↑(((universalFiltered A).t i j h)⁻¹) : FilteredCoefficients A) ∈
      FilteredCoefficients.grading A 0 := by
  rw [universalFiltered_t]
  exact FilteredCoefficients.unit_inv_mem_grading A _

/-- The lower parameters have precisely the degrees required to make every term of the
quadratic relation polynomial have its Cartan degree. Parameters above the filtered bound
are zero, so the formula also holds there. -/
theorem universalFiltered_s_mem_grading (i j : I) (h : i ≠ j)
    (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)) :
    (universalFiltered A).s i j h p q ∈ FilteredCoefficients.grading A
      (2 * ((A.symmetrizer i * edgeDegree A i j : ℕ) : ℤ) -
        2 * ((A.symmetrizer i * (p : ℕ) + A.symmetrizer j * (q : ℕ) : ℕ) : ℤ)) := by
  classical
  rw [universalFiltered_s]
  split_ifs with hw
  · convert FilteredCoefficients.lowerVar_mem_grading A _ using 1
    simp only [LowerIndex.coefficientDegree_lowerIndex, Fin.val_cast, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_sub hw]
    ring_nf
  · exact Submodule.zero_mem _

end Parameters

end TauCeti.KLR
