/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Radical
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# An order bound for rational approximations to the formal exponential

Suppose `Q(0) ≠ 0` and `Xⁿ⁺¹` divides `P - exp · Q`. Then `Xⁿ` divides
`W = P Q' - P' Q + P Q`, whose degree is `deg P + deg Q`. At any root of `P` or `Q` of
multiplicity `μ`, the multiplicity of `W` is at least `μ - 1`. Comparing degrees bounds `n`
by the sum of the degrees of the radicals.

The Wronskian and `divRadical` argument adapts Mathlib's proof of `Polynomial.abc` in
`Mathlib/NumberTheory/FLT/MasonStothers.lean`.

## Main results

* `Polynomial.X_pow_dvd_wronskian_add_mul_of_X_pow_succ_dvd`: the order condition for `P` and `Q`
  as a divisibility of the polynomial `P Q' - P' Q + P Q`.
* `Polynomial.le_natDegree_radical_add_natDegree_radical_of_X_pow_succ_dvd`: the order bound, with
  the degree of each radical counting distinct zeros in an algebraic closure of the coefficient
  field.
-/

public section

open UniqueFactorizationMonoid

namespace Polynomial

/-- If `Xⁿ⁺¹` divides the formal power series `P - exp · Q`, then `Xⁿ` divides the polynomial
`P Q' - P' Q + P Q`. -/
theorem X_pow_dvd_wronskian_add_mul_of_X_pow_succ_dvd {A : Type*} [CommRing A] [Algebra ℚ A]
    {P Q : A[X]} {n : ℕ}
    (h : PowerSeries.X ^ (n + 1) ∣ (P : PowerSeries A) - PowerSeries.exp A * (Q : PowerSeries A)) :
    X ^ n ∣ wronskian P Q + P * Q := by
  set F : PowerSeries A := (P : PowerSeries A) - PowerSeries.exp A * (Q : PowerSeries A) with hF
  have hF' : PowerSeries.X ^ n ∣ PowerSeries.derivative F :=
    PowerSeries.X_pow_dvd_iff.2 fun i hi ↦ by
      rw [PowerSeries.coeff_derivative, PowerSeries.X_pow_dvd_iff.1 h (i + 1) (by omega), zero_mul]
  -- `P Q' - P' Q + P Q = F Q' + (F - F') Q` for `F = P - exp · Q`.
  have key : ((wronskian P Q + P * Q : A[X]) : PowerSeries A) =
      F * (derivative Q : A[X]) + (F - PowerSeries.derivative F) * Q := by
    simp only [hF, wronskian, map_sub, Derivation.leibniz, PowerSeries.derivative_exp,
      PowerSeries.derivative_coe, smul_eq_mul]
    push_cast
    ring
  have hF0 : PowerSeries.X ^ n ∣ F := (pow_dvd_pow _ n.le_succ).trans h
  have hW := key ▸ (hF0.mul_right ((derivative Q : A[X]) : PowerSeries A)).add
    ((hF0.sub hF').mul_right (Q : PowerSeries A))
  refine X_pow_dvd_iff.2 fun i hi ↦ ?_
  rw [← coeff_coe]
  exact PowerSeries.X_pow_dvd_iff.1 hW i hi

/-- **The order bound, formally.** Let `P` and `Q` be polynomials over a field that is a
`ℚ`-algebra, with `Q(0) ≠ 0`. If `Xⁿ⁺¹` divides the formal power series `P - exp · Q`, then `n` is
at most the sum of the degrees of the radicals of `P` and `Q`. -/
theorem le_natDegree_radical_add_natDegree_radical_of_X_pow_succ_dvd {K : Type*} [Field K]
    [Algebra ℚ K] [DecidableEq K] {P Q : K[X]} {n : ℕ} (hQ : Q.eval 0 ≠ 0)
    (h : PowerSeries.X ^ (n + 1) ∣ (P : PowerSeries K) - PowerSeries.exp K * (Q : PowerSeries K)) :
    n ≤ (radical P).natDegree + (radical Q).natDegree := by
  have hP : P.eval 0 = Q.eval 0 := by
    have h0 := PowerSeries.X_pow_dvd_iff.1 h 0 n.succ_pos
    simpa [sub_eq_zero, coeff_zero_eq_eval_zero] using h0
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  have hP0 : P ≠ 0 := by rintro rfl; simp [← hP] at hQ
  -- `W = P Q' - P' Q + P Q` has degree `deg P + deg Q`.
  have hdeg : (wronskian P Q + P * Q).degree = (P * Q).degree :=
    degree_add_eq_right_of_degree_lt (by simpa using degree_wronskian_lt_add hP0 hQ0)
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP0 hQ0
  have hW0 : wronskian P Q + P * Q ≠ 0 := fun h0 ↦ hPQ (by simpa [h0] using hdeg.symm)
  -- `W` is divisible by `Xⁿ` and by the repeated parts of `P` and `Q`, which are prime to `X`.
  have hD : EuclideanDomain.divRadical P * EuclideanDomain.divRadical Q ∣
      wronskian P Q + P * Q := by
    have hPd := EuclideanDomain.divRadical_dvd_self P
    have hQd := EuclideanDomain.divRadical_dvd_self Q
    rw [wronskian]
    exact ((mul_dvd_mul hPd (divRadical_dvd_derivative Q)).sub
      (mul_dvd_mul (divRadical_dvd_derivative P) hQd)).add (mul_dvd_mul hPd hQd)
  have hcop : IsCoprime (X ^ n)
      (EuclideanDomain.divRadical P * EuclideanDomain.divRadical Q) := by
    refine IsCoprime.pow_left (irreducible_X.coprime_iff_not_dvd.2 fun hX ↦ ?_)
    have := hX.trans (mul_dvd_mul (EuclideanDomain.divRadical_dvd_self P)
      (EuclideanDomain.divRadical_dvd_self Q))
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_mul, hP] at this
    exact mul_ne_zero hQ hQ this
  have hle := natDegree_le_of_dvd
    (hcop.mul_dvd (X_pow_dvd_wronskian_add_mul_of_X_pow_succ_dvd h) hD) hW0
  rw [natDegree_eq_of_degree_eq hdeg, natDegree_mul hP0 hQ0,
    natDegree_mul (pow_ne_zero _ X_ne_zero) (mul_ne_zero (EuclideanDomain.divRadical_ne_zero hP0)
      (EuclideanDomain.divRadical_ne_zero hQ0)), natDegree_X_pow,
    natDegree_mul (EuclideanDomain.divRadical_ne_zero hP0)
      (EuclideanDomain.divRadical_ne_zero hQ0)] at hle
  have hsplit {R : K[X]} (hR : R ≠ 0) :
      R.natDegree = (radical R).natDegree + (EuclideanDomain.divRadical R).natDegree := by
    rw [← natDegree_mul radical_ne_zero (EuclideanDomain.divRadical_ne_zero hR),
      EuclideanDomain.radical_mul_divRadical]
  have := hsplit hP0
  have := hsplit hQ0
  omega

end Polynomial
