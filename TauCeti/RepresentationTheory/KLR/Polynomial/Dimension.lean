/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Grading
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Dimension

/-!
# Graded dimensions of coloured polynomial summands

The polynomial summand indexed by a colour sequence `c` gives its variable at position `a`
degree `2d_(c a)` and is raised by `polynomialShift A c`. Its integer-degree pieces are finite
free over every commutative coefficient ring, with a lower bound on their nonzero degrees.
Over a nonzero ring its Laurent-series graded dimension is
`q ^ (polynomialShift A c) * ∏ a, (1 - q ^ (2d_(c a)))⁻¹`.

This computes the polynomial contribution to the graded dimensions of crossing normal forms.
It includes empty position types and does not require homogeneous crossing parameters.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3, for the polynomial summands of the polynomial representation.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
-/

public section

namespace TauCeti.KLR

variable {I σ k : Type*} [LinearOrder I] [LinearOrder σ] [Fintype σ] [CommRing k]

private theorem polynomialGrade_eq_natCast_weight
    (A : SymmetrizableDatum I) (c : σ → I) :
    polynomialGrade (k := k) A c = fun d : ℤ ↦
      MvPolynomial.weightedHomogeneousSubmodule k
        (fun a ↦ ((2 * A.symmetrizer (c a) : ℕ) : ℤ)) (d - polynomialShift A c) := by
  simpa only [Function.comp_def, Equiv.subRight_apply, Nat.cast_mul, Nat.cast_ofNat] using
    polynomialGrade_eq_comp_subRight (k := k) A c

omit [LinearOrder I] [LinearOrder σ] [Fintype σ] in
private theorem two_mul_symmetrizer_pos (A : SymmetrizableDatum I) (c : σ → I) :
    ∀ a, 0 < 2 * A.symmetrizer (c a) := by
  intro a
  have := A.symmetrizer_pos (c a)
  omega

/-- The polynomial summand of a colour sequence has finite free pieces and a lower degree
bound over every commutative coefficient ring. -/
theorem hasLaurentSeriesSupport_polynomialGrade
    (A : SymmetrizableDatum I) (c : σ → I) :
    HasLaurentSeriesSupport k (fun d ↦ polynomialGrade (k := k) A c d) := by
  rw [polynomialGrade_eq_natCast_weight A c]
  exact (hasLaurentSeriesSupport_weightedHomogeneousSubmodule_natCast (R := k)
      (fun a ↦ 2 * A.symmetrizer (c a)) (two_mul_symmetrizer_pos A c)).reindex_sub
    (polynomialShift A c)

/-- The polynomial summand of a colour sequence has geometric-series dimension with the
specified summand shift, independently of the chosen support certificate. -/
theorem gradedDimensionSeries_polynomialGrade_eq_single_mul_prod_inverse [Nontrivial k]
    (A : SymmetrizableDatum I) (c : σ → I)
    (h : HasLaurentSeriesSupport k (fun d ↦ polynomialGrade (k := k) A c d)) :
    gradedDimensionSeries k _ h = HahnSeries.single (polynomialShift A c) 1 *
      ∏ a, Ring.inverse (1 - HahnSeries.single (2 * A.symmetrizer (c a) : ℤ) (1 : ℤ)) := by
  -- Revert the certificate so rewriting also transports its dependent series argument.
  revert h
  rw [polynomialGrade_eq_natCast_weight A c]
  intro h
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    gradedDimensionSeries_weightedHomogeneousSubmodule_eq_single_mul_prod_inverse
      (fun a ↦ 2 * A.symmetrizer (c a)) (two_mul_symmetrizer_pos A c) (polynomialShift A c) h

end TauCeti.KLR
