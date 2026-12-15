/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.Polynomial.Resultant.Bezout.Basic
import TauCeti.Algebra.Polynomial.HermiteMatrix
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Polynomial.DegreeLT
import TauCeti.RingTheory.Polynomial.DegreeLT.MulMod

/-!
# The rank of the Bézout matrix

Let `f, g` be polynomials over a field `K` with `deg g ≤ deg f = n`. The Bézout matrix of `f` and
`g` at size `n` has rank `n - deg gcd(f, g)`: its corank is the degree of the gcd. Along the
Euclidean algorithm the rank drops by the degree gap of each step: the rank for `f, g` is
`deg f - deg g` plus the rank for `g, -(f % g)` at size `deg g`.

## Main results

* `Polynomial.rank_bezout`: if `deg g ≤ deg f`, the Bézout matrix of `f, g` at size `deg f` has
  rank `deg f - deg gcd(f, g)`.
* `Polynomial.rank_bezout_eq_add_rank_bezout_neg_mod`: the Euclidean step, if `g ≠ 0` and
  `deg g ≤ deg f`, the rank for `f, g` at size `deg f` is `deg f - deg g` plus the rank for
  `g, -(f % g)` at size `deg g`.

## Implementation notes

Column `j` of the Bézout matrix holds the coefficients of `divX^[j + 1] f * g % f`
(`Polynomial.bezout_apply_eq_coeff_mul_mod`), so the Bézout matrix is the matrix of the
multiplication by `g` modulo `f` (`Polynomial.mulMod`) on the polynomials of degree less than
`n`, in the basis of monomials, times the Horner matrix of `f`, whose column `j` holds the
coefficients of `divX^[j + 1] f` and whose determinant is `± lc(f)ⁿ ≠ 0`
(`Polynomial.det_hornerMatrix_ne_zero`). The range of the multiplication by `g` modulo `f` has
dimension `n - deg gcd(f, g)` (`Polynomial.finrank_range_mulMod`). The Euclidean step follows from
the rank formula, because `gcd(g, -(f % g)) = gcd(f, g)`.

The Horner-matrix factorization is the technique of `Polynomial.bezout_derivative_mul_mod_eq`
and `Polynomial.rank_bezout_derivative_mul_mod` (`TauCeti.Algebra.Polynomial.HermiteMatrix`),
which factor the Bézout matrix of `f` and `f′ g % f` through the Horner matrix of `f` in the same
way.

Basu–Pollack–Roy prove the Euclidean step first, by a congruence that makes the Bézout matrix
block diagonal, and derive the rank formula by induction along the Euclidean algorithm. The
congruence also carries the signature, which the rank argument here does not see.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer
  (2006), §9.1.2, Theorem 9.4 (p. 327) and Lemma 9.7 (p. 328).
-/

public section

namespace Polynomial

variable {K : Type*} [Field K]

section MulMod

variable {f : K[X]} (hf : f ≠ 0) (g : K[X])

/-- For `deg g ≤ deg f`, the Bézout matrix of `f, g` at size `deg f` is the matrix of the
multiplication by `g` modulo `f`, in the basis of monomials, times the Horner matrix of `f`. -/
private theorem bezout_eq_toMatrix_mulMod_mul_hornerMatrix (hg : g.natDegree ≤ f.natDegree) :
    bezout f g f.natDegree =
      LinearMap.toMatrix (degreeLT.basis K _) (degreeLT.basis K _) (mulMod hf g) *
        hornerMatrix f := by
  ext i j
  -- Column `j` of the Horner matrix holds the coordinates of `divX^[j + 1] f`.
  have hq : divX^[j + 1] f ∈ degreeLT K f.natDegree :=
    (mem_degreeLT_natDegree_iff hf).2 (degree_lt_degree
      ((natDegree_iterate_divX_le _ f).trans_lt (by omega)))
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (degreeLT.basis K _) (degreeLT.basis K _)
    (mulMod hf g) ⟨_, hq⟩) i
  simp only [Matrix.mulVec, dotProduct, degreeLT.basis_repr, mulMod_apply_coe] at h
  rw [bezout_apply_eq_coeff_mul_mod hg, ← h, Matrix.mul_apply]
  simp only [hornerMatrix_apply_eq_coeff_iterate_divX]

end MulMod

/-- **The rank of the Bézout matrix** (Basu–Pollack–Roy, Theorem 9.4, p. 327, for
`deg g < deg f`). If `deg g ≤ deg f`, the Bézout matrix of `f, g` at size `deg f` has rank
`deg f - deg gcd(f, g)`. -/
theorem rank_bezout [DecidableEq K] {f g : K[X]} (hg : g.natDegree ≤ f.natDegree) :
    (bezout f g f.natDegree).rank = f.natDegree - (gcd f g).natDegree := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [bezout_eq_toMatrix_mulMod_mul_hornerMatrix hf g hg,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (det_hornerMatrix_ne_zero f).isUnit,
    LinearMap.rank_toMatrix, finrank_range_mulMod]

/-- **The Euclidean step for the rank of the Bézout matrix** (Basu–Pollack–Roy, Lemma 9.7,
p. 328). If `g ≠ 0` and `deg g ≤ deg f`, the rank of the Bézout matrix of `f, g` at size `deg f`
is `deg f - deg g` plus the rank of the Bézout matrix of `g, -(f % g)` at size `deg g`. -/
theorem rank_bezout_eq_add_rank_bezout_neg_mod {f g : K[X]} (hg0 : g ≠ 0)
    (hg : g.natDegree ≤ f.natDegree) :
    (bezout f g f.natDegree).rank =
      (f.natDegree - g.natDegree) + (bezout g (-(f % g)) g.natDegree).rank := by
  classical
  have hr : (-(f % g)).natDegree ≤ g.natDegree := by
    rw [natDegree_neg]
    exact natDegree_le_natDegree (degree_mod_lt f hg0).le
  -- `gcd(g, -(f % g)) = gcd(g, f % g) = gcd(f, g)`, since `f % g = f - g (f / g)`.
  have hgcd : gcd g (-(f % g)) = gcd f g := by
    rw [gcd_neg, gcd_comm f g]
    symm
    apply gcd_eq_of_dvd_sub_right
    rw [EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  have hd : (gcd f g).natDegree ≤ g.natDegree := natDegree_le_of_dvd (gcd_dvd_right f g) hg0
  rw [rank_bezout hg, rank_bezout hr, hgcd]
  omega

end Polynomial
