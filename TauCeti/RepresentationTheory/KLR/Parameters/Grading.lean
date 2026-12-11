/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Basic
public import TauCeti.RepresentationTheory.KLR.CrossingDegree
import Mathlib.Tactic.LinearCombination

/-!
# Degrees of quiver Hecke parameter monomials

At or below the filtered weight bound, the coefficient degree and dot degrees add to
the degree of the quadratic relation. This identity applies to any parameter family.
-/

public section

namespace TauCeti.KLR.Parameters

variable {I : Type*} {A : SymmetrizableDatum I}

/-- At or below the filtered weight bound, the coefficient degree and the doubled dot
weights together give the degree of the quadratic relation, twice the crossing degree. -/
theorem natCast_coefficientDegree_add_dotDegrees_eq_two_mul_crossingDegree
    {i j : I} (h : i ≠ j) {p q : ℕ}
    (hw : A.symmetrizer i * p + A.symmetrizer j * q ≤ A.symmetrizer i * edgeDegree A i j) :
    (coefficientDegree A i j p q : ℤ) +
        p * (2 * A.symmetrizer i) + q * (2 * A.symmetrizer j) =
      2 * A.crossingDegree i j := by
  rw [coefficientDegree_def, A.crossingDegree_eq_neg_symmetrizer_mul_cartan]
  have he := natCast_edgeDegree A h
  push_cast [hw]
  linear_combination 2 * (A.symmetrizer i : ℤ) * he

end TauCeti.KLR.Parameters
