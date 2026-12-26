/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Sturm.CauchyIndex.Basic
public import TauCeti.LinearAlgebra.Matrix.Signature
public import TauCeti.RingTheory.Polynomial.Resultant.Bezout.Basic
import TauCeti.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Polynomial.Sturm.CauchyIndex.Sequence
import TauCeti.LinearAlgebra.Matrix.Hankel.Signature
import TauCeti.RingTheory.Polynomial.Resultant.Bezout.Congruence

/-!
# The signature of the Bézout matrix

Let `f, g` be polynomials over an ordered field `K` with `deg g ≤ deg f`. Along the Euclidean
algorithm the signature of the Bézout matrix of `f` and `g` changes by the sign of the product of
the leading coefficients at each step where the degrees have opposite parities. The Cauchy index
of `g / f` on the whole line satisfies the same recurrence over a real closed field, so there the
signature of the Bézout matrix is the Cauchy index. For `g` the remainder of `f′ q` modulo `f`
this signature is the Tarski query of `q` at the roots of `f`, and for `g = f′` it is the number
of distinct roots of `f`.

The signature of a matrix is `Matrix.signature`, the difference of the two indices of inertia of
its quadratic form (`Matrix.signature_def`).

## Main results

* `Polynomial.signature_bezout_eq_add`: the Euclidean step for the signature.
* `Polynomial.signature_bezout_eq_cauchyIndex`: over a real closed field, if `deg g ≤ deg f`, the
  signature of the Bézout matrix of `f, g` at size `deg f` is the Cauchy index of `g / f`.
* `Polynomial.signature_bezout_derivative_mul_mod`: Tarski queries as signatures of Bézout
  matrices.
* `Polynomial.signature_bezout_derivative`: the number of distinct roots of `f` is the signature
  of the Bézout matrix of `f` and `f′`.

## Implementation notes

The Euclidean step is read off the block diagonalization
`Polynomial.bezout_mul_add_eq_sylvester_mul_mul_transpose`: the second block is the Hankel matrix
of the coefficients of the quotient `f / g`, whose signature is
`Polynomial.signature_hankelMatrix_coeff_succ`.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer
  (2006), §9.1.2, Theorem 9.4 (p. 327), Lemmas 9.5 and 9.7 (pp. 327–328), Corollaries 9.8 and 9.9
  (p. 329).
-/

public section

open SignType

namespace Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The Euclidean step for the signature of the Bézout matrix** (Basu–Pollack–Roy, Lemma 9.7,
p. 328). If `deg g ≤ deg f`, the signature of the Bézout matrix of `f, g` at size `deg f` is that
of the Bézout matrix of `g, -(f % g)` at size `deg g`, plus `sign (lc f) * sign (lc g)` when
`deg f + deg g` is odd. For `g = 0` both sides are `0`. -/
theorem signature_bezout_eq_add {f g : K[X]} (hfg : g.natDegree ≤ f.natDegree) :
    (bezout f g f.natDegree).signature =
      (if Odd (f.natDegree + g.natDegree) then
          (sign f.leadingCoeff : ℤ) * sign g.leadingCoeff else 0) +
        (bezout g (-(f % g)) g.natDegree).signature := by
  rcases eq_or_ne f 0 with rfl | hf
  · have hg : g.natDegree = 0 := by simpa using hfg
    have : IsEmpty (Fin g.natDegree) := by rw [hg]; infer_instance
    rw [bezout_zero_left, Matrix.signature_zero, Matrix.signature_of_isEmpty]
    simp
  rcases eq_or_ne g 0 with rfl | hg
  · rw [bezout_zero_right, bezout_zero_left, Matrix.signature_zero, Matrix.signature_zero]
    simp
  have hdeg : f.natDegree = g.natDegree + (f / g).natDegree := by
    rw [natDegree_div f hg]
    omega
  have hlc : f.leadingCoeff = (f / g).leadingCoeff * g.leadingCoeff := by
    rw [leadingCoeff_div (degree_le_of_natDegree_le hfg |>.trans_eq (degree_eq_natDegree hf).symm),
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.2 hg)]
  have hr : (f % g).natDegree ≤ g.natDegree := natDegree_le_natDegree (degree_mod_lt f hg).le
  have hdet : IsUnit (sylvester g 1 g.natDegree (f / g).natDegree).det := by
    rw [← resultant, resultant_one_right]
    exact (pow_ne_zero _ (leadingCoeff_ne_zero.2 hg)).isUnit
  have hsign : (sign g.leadingCoeff : ℤ) * sign g.leadingCoeff = 1 := by
    rw [← SignType.coe_mul, ← sign_mul, sign_pos (mul_self_pos.2 (leadingCoeff_ne_zero.2 hg)),
      SignType.coe_one]
  have hodd (m d : ℕ) : Odd (m + d + m) ↔ ¬Even d := by
    rw [Nat.odd_iff, Nat.even_iff]
    omega
  have hblock : (bezout f g f.natDegree).signature =
      (bezout g (-(f % g)) g.natDegree).signature +
        if Even (f / g).natDegree then 0 else (sign (f / g).leadingCoeff : ℤ) := by
    have h := bezout_mul_add_eq_sylvester_mul_mul_transpose (q := f / g) le_rfl le_rfl hr
    rw [EuclideanDomain.div_add_mod'] at h
    rw [hdeg, h, Matrix.signature_congr hdet, Matrix.signature_submatrix_equiv_self,
      Matrix.signature_fromBlocks_zero, signature_hankelMatrix_coeff_succ, bezout_neg_right,
      ← bezout_comm]
  rw [hblock, add_comm, hlc, hdeg, sign_mul, SignType.coe_mul, mul_assoc, hsign, mul_one]
  congr 1
  simp only [hodd, ite_not]

/-- **The signature of the Bézout matrix is a Cauchy index** (Basu–Pollack–Roy, Theorem 9.4,
p. 327, for `deg g < deg f`). Over a real closed field, if `deg g ≤ deg f`, the signature of the
Bézout matrix of `f, g` at size `deg f` is the Cauchy index of `g / f` on the whole line. -/
theorem signature_bezout_eq_cauchyIndex [IsRealClosed K] {f g : K[X]}
    (hg : g.natDegree ≤ f.natDegree) :
    (bezout f g f.natDegree).signature = cauchyIndex f g Set.univ := by
  induction hn : g.natDegree using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    rcases eq_or_ne f 0 with rfl | hf
    · rw [bezout_zero_left, Matrix.signature_zero, cauchyIndex_zero_left]
    rcases eq_or_ne g 0 with rfl | hg0
    · rw [bezout_zero_right, Matrix.signature_zero, cauchyIndex_zero_right]
    rw [signature_bezout_eq_add hg, cauchyIndex_univ_eq_add_cauchyIndex_neg_mod hf hg0]
    congr 1
    rcases Nat.eq_zero_or_pos g.natDegree with h0 | h0
    · -- A constant `g` has no roots, and the Bézout matrix at size `deg g` is empty.
      have : IsEmpty (Fin g.natDegree) := by rw [h0]; infer_instance
      rw [Matrix.signature_of_isEmpty, eq_C_of_natDegree_eq_zero h0, cauchyIndex_C]
    · have hr : (-(f % g)).natDegree < g.natDegree := by
        rw [natDegree_neg]
        exact natDegree_mod_lt f h0.ne'
      exact ih _ (hn ▸ hr) hr.le rfl

/-- **Tarski queries as signatures** (Basu–Pollack–Roy, Corollary 9.8, p. 329). Over a real closed
field, the signature of the Bézout matrix of `f` and `f′ q % f` at size `deg f` is the Tarski
query of `q` at the roots of `f`: the number of distinct roots of `f` where `q` is positive minus
the number where `q` is negative. For `f = 0` both sides are `0`. -/
theorem signature_bezout_derivative_mul_mod [IsRealClosed K] (f q : K[X]) :
    (bezout f (derivative f * q % f) f.natDegree).signature = tarskiQuery f q := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [bezout_zero_left, Matrix.signature_zero, tarskiQuery_zero_left]
  rw [signature_bezout_eq_cauchyIndex (natDegree_le_natDegree (degree_mod_lt _ hf).le),
    cauchyIndex_mod, cauchyIndex_derivative_mul_univ]

/-- **The number of real roots as a signature** (Basu–Pollack–Roy, Corollary 9.9, p. 329). Over a
real closed field, the signature of the Bézout matrix of `f` and `f′` at size `deg f` is the
number of distinct roots of `f`. For `f = 0`, where `Polynomial.roots` is empty, both sides are
`0`. -/
theorem signature_bezout_derivative [IsRealClosed K] (f : K[X]) :
    (bezout f (derivative f) f.natDegree).signature = f.roots.toFinset.card := by
  classical
  rw [signature_bezout_eq_cauchyIndex (natDegree_derivative_le f |>.trans (Nat.sub_le _ _)),
    cauchyIndex_derivative]
  simp

end Polynomial
