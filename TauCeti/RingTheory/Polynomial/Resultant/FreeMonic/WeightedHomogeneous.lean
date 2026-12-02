/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.Polynomial.Resultant.WeightedHomogeneous

/-!
# Weighted homogeneity of the universal monic discriminant

The discriminant of `Polynomial.freeMonic R m` is weighted homogeneous of weight `m * (m - 1)`
when the variable `X i` (the coefficient of `X ^ i`) is assigned weight `m - i`.

## Main results

* `Polynomial.isWeightedHomogeneous_discr_freeMonic`: the discriminant of
  `Polynomial.freeMonic R m` is weighted homogeneous of weight `m * (m - 1)` when `X i` has weight
  `m - i`.
-/

public section

namespace Polynomial

/-- The discriminant of `Polynomial.freeMonic R m` is weighted homogeneous of weight `m * (m - 1)`
when the variable `X i` (the coefficient in degree `i`) is given weight `m - i`. -/
theorem isWeightedHomogeneous_discr_freeMonic (R : Type*) [CommRing R] (m : ℕ) :
    (freeMonic R m).discr.IsWeightedHomogeneous (fun i : Fin m ↦ m - (i : ℕ)) (m * (m - 1)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (freeMonic R m).discr 0]
    exact MvPolynomial.isWeightedHomogeneous_zero R _ _
  let w : Fin m → ℕ := fun i ↦ m - (i : ℕ)
  have h := isWeightedHomogeneous_discr (w := w) (p := freeMonic R m) fun i ↦ by
    rw [natDegree_freeMonic, coeff_freeMonic]
    split_ifs with hi him
    · exact MvPolynomial.isWeightedHomogeneous_X R w ⟨i, hi⟩
    · rw [him, Nat.sub_self]; exact MvPolynomial.isWeightedHomogeneous_one R w
    · exact MvPolynomial.isWeightedHomogeneous_zero R w (m - i)
  rw [natDegree_freeMonic] at h
  exact h

end Polynomial
