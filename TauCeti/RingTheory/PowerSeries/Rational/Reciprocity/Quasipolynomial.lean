/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Quasipolynomial.Basic
public import TauCeti.RingTheory.PowerSeries.Rational.Reciprocity
import TauCeti.Algebra.Polynomial.Quasipolynomial.ForwardDiff
import TauCeti.RingTheory.PowerSeries.PolynomialSequence

/-!
# Reciprocity for quasipolynomials as an identity of rational functions

Let `q : ℤ → R` be a quasipolynomial over a commutative ring. Then `F = ∑_{n ≥ 0} q(n) Xⁿ` and
`G = ∑_{n ≥ 1} q(-n) Xⁿ` are rational power series. Over a field, `G(X) = -F(1 / X)` as rational
functions. So the values of `q` at the negative integers can be read off from the rational function
whose expansion at `0` has the values at the natural numbers as coefficients. For example,
`q(n) = n + 1` has `F = 1 / (1 - X) ^ 2`, and `-F(1 / X) = -X ^ 2 / (1 - X) ^ 2` is the generating
function of the values `q(-n) = -(n - 1)` for `n ≥ 1`.

One use is Ehrhart–Macdonald reciprocity (Stanley, Theorem 4.6.9): there `F` is the Ehrhart series
of a rational polytope, and `-F(1 / X)` is, up to sign, the series that counts the lattice points in
the relative interiors of its dilates.

The identity with denominators cleared, over every ring and with a bound on the degree of the
constituents, is `TauCeti.negSeries_quasipolynomial`.

## Main results

* `TauCeti.IsQuasipolynomial.isRational_mk_natCast`: the series `F` is rational.
* `TauCeti.IsQuasipolynomial.isRational_negSeries`: the series `G` is rational.
* `TauCeti.IsQuasipolynomial.ratFunc_negSeries`: the reciprocity `G(X) = -F(1 / X)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, Propositions 4.2.3 and 4.4.1.
* M. Beck and R. Sanyal, *Combinatorial Reciprocity Theorems*, American Mathematical Society, 2018,
  Theorem 4.1.6, p. 111.
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the proof of
  `TauCeti.IsQuasipolynomial.ratFunc_negSeries`, which applies reciprocity to the recurrence of
  `(1 - X ^ N) ^ k`, follows a step in the proof of
  `posLevelCount_eq_neg_one_pow_mul_of_isQuasipolynomialInt` in
  `EnumerativeCombinatorics/Polyhedral/EhrhartReciprocity.lean`, there over `ℚ`. The recurrence is
  `satisfiesRecurrenceInt_one_sub_X_pow_pow_of_isQuasipolynomialDegLE` in
  `EnumerativeCombinatorics/RationalSeries/Quasipolynomial.lean`.
-/

public section

open Equiv PowerSeries

namespace TauCeti

/-- The generating function `∑_{n ≥ 0} q(n) Xⁿ` of the values of a quasipolynomial `q` at the
natural numbers is a rational power series, over every commutative ring. -/
theorem IsQuasipolynomial.isRational_mk_natCast {R : Type*} [CommRing R] {q : ℤ → R}
    (hq : IsQuasipolynomial q) : IsRational (mk fun n : ℕ ↦ q n) := by
  obtain ⟨N, hN, k, hk⟩ := hq.exists_fwdDiff_iter_eq_zero
  exact isRational_mk_of_fwdDiff_iter_eq_zero hN <| funext fun n ↦ by
    rw [fwdDiff_iter_comp_natCast, hk, Pi.zero_apply, Pi.zero_apply]

/-- The generating function `∑_{n ≥ 1} q(-n) Xⁿ` of the values of a quasipolynomial `q` at the
negative integers is a rational power series, over every commutative ring. -/
theorem IsQuasipolynomial.isRational_negSeries {R : Type*} [CommRing R] {q : ℤ → R}
    (hq : IsQuasipolynomial q) : IsRational (negSeries q) := by
  obtain ⟨N, hN, k, hk⟩ := hq.exists_fwdDiff_iter_eq_zero
  exact isRational_negSeries_of_fwdDiff_iter_eq_zero hN hk

/-- **Reciprocity for quasipolynomials**. Let `q` be a quasipolynomial over a field. If `F` is the
rational function with expansion `∑_{n ≥ 0} q(n) Xⁿ` at `0`, then `-F(1 / X)` is the rational
function with expansion `∑_{n ≥ 1} q(-n) Xⁿ` at `0`. The substitution `X ↦ 1 / X` is the
automorphism `TauCeti.RatFunc.branchPointAut` of `K(X)` for the exchange of `0` and `∞`. -/
theorem IsQuasipolynomial.ratFunc_negSeries {K : Type*} [Field K] {q : ℤ → K}
    (hq : IsQuasipolynomial q) :
    hq.isRational_negSeries.ratFunc =
      -RatFunc.branchPointAut K (swap 0 2) hq.isRational_mk_natCast.ratFunc := by
  obtain ⟨N, hN, k, hk⟩ := hq.exists_fwdDiff_iter_eq_zero
  have hQ : (1 - Polynomial.X ^ N : Polynomial K) ^ k ≠ 0 := fun h ↦ by
    simpa [hN] using congrArg (Polynomial.eval 0) h
  exact TauCeti.ratFunc_negSeries (Polynomial.natDegree_one_sub_X_pow_pow_le N k) hQ fun n ↦ by
    rw [sum_coeff_one_sub_X_pow_pow_mul_eq_fwdDiff_iter_int, hk, Pi.zero_apply]

end TauCeti
