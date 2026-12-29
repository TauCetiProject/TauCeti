/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer
public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The formal generating function of the Gegenbauer polynomials

Over a commutative `ℚ`-algebra we use `PowerSeries.binomialPow` to define the generating
series. The differential equation
`(1 - 2tX + X²) F' = 2λ (t - X) F` of `F = (1 - 2tX + X²)^{-λ}` is the three-term recurrence of the
Gegenbauer polynomials. If `2t = w + w'` with `w w' = 1`, then
`1 - 2tX + X² = (1 - wX) (1 - w'X)`, and `F` is the product of two binomial series.

## Main results

* `PowerSeries.mul_derivative_binomialPow_one_sub_C_mul_X_add_X_sq`: the differential equation of
  the formal binomial powers of `1 - 2aX + X²`.
* `Polynomial.mk_eval_gegenbauer`: the generating function as a formal power series.
* `Polynomial.eval_gegenbauer_eq_sum_antidiagonal`: Gegenbauer polynomials as a convolution of
  binomial coefficients.

## References

* NIST *Digital Library of Mathematical Functions*, formulas 18.5.11 and 18.12.4.

The comparison of the recurrence with the differential equation of the generating series is also
the method of B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/OrthogonalPolynomials/GegenbauerSeries.lean` (`gegenbauerSeries_ode`,
`coeff_gegenbauerSeries_recurrence`), for ultraspherical polynomials over `ℂ`.

The factorization of the generating series into two binomial series generalizes, from the exponent
`-1/2` to `-λ`, an argument for the Legendre polynomials (now in
`TauCeti/Analysis/SpecialFunctions/Legendre/GeneratingFunction.lean` as the case `λ = 1/2`), adapted
from B. Braams, `lean-DLMF`, file `DLMF/Legendre/GeneratingPolynomials.lean`.
-/

public section

open Finset

/-- **The differential equation of the formal binomial powers of `1 - 2aX + X²`**:
`F = (1 - 2aX + X²)^r` satisfies `(1 - 2aX + X²) F' = 2r (X - a) F`. -/
theorem PowerSeries.mul_derivative_binomialPow_one_sub_C_mul_X_add_X_sq {R A : Type*} [CommRing R]
    [BinomialRing R] [CommRing A] [Algebra R A] (a : A) (r : R) :
    (1 - C (2 * a) * X + X ^ 2) *
        derivative ((1 - C (2 * a) * X + X ^ 2 : PowerSeries A).binomialPow r) =
      (2 * r) • ((X - C a) * (1 - C (2 * a) * X + X ^ 2 : PowerSeries A).binomialPow r) := by
  have hQ' : derivative (1 - C (2 * a) * X + X ^ 2 : PowerSeries A) = 2 * (X - C a) := by
    simp [two_mul]
    ring
  rw [mul_derivative_binomialPow (by simp), hQ', mul_comm 2 r, mul_smul, ofNat_smul_eq_nsmul,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring_nf

namespace Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]

/-- **Formal generating function of the Gegenbauer polynomials**: in `R⟦X⟧`,
`∑_n C_n^{(λ)}(x) Xⁿ = (1 - 2xX + X²)^{-λ}`, where the right side is a formal binomial power. -/
theorem mk_eval_gegenbauer (lam x : R) :
    PowerSeries.mk (fun n ↦ (gegenbauer lam n).eval x) =
      (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2).binomialPow (-lam) := by
  set Q : PowerSeries R := 1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2 with hQdef
  have hQ : PowerSeries.constantCoeff Q = 1 := by simp [Q]
  set F := Q.binomialPow (-lam)
  -- The differential equation of `F`, with the powers of `X` on the left.
  have hode : PowerSeries.derivative F -
        PowerSeries.C (2 * x) * (PowerSeries.X * PowerSeries.derivative F) +
          PowerSeries.X * (PowerSeries.X * PowerSeries.derivative F) =
      PowerSeries.C (2 * lam * x) * F - PowerSeries.C (2 * lam) * (PowerSeries.X * F) := by
    have h : Q * PowerSeries.derivative F =
        (2 * -lam) • ((PowerSeries.X - PowerSeries.C x) * F) :=
      PowerSeries.mul_derivative_binomialPow_one_sub_C_mul_X_add_X_sq x (-lam)
    rw [PowerSeries.smul_eq_C_mul] at h
    simp only [map_mul, map_neg, map_ofNat] at h hQdef ⊢
    linear_combination h - PowerSeries.derivative F * hQdef
  ext n
  rw [PowerSeries.coeff_mk]
  induction n using Nat.twoStepInduction with
  | zero => simp [F, hQ]
  | one =>
    have hQ1 : PowerSeries.coeff 1 Q = -(2 * x) := by simp [Q, PowerSeries.coeff_X_pow]
    rw [PowerSeries.coeff_one_binomialPow hQ, hQ1, gegenbauer_one, eval_mul, eval_C, eval_X,
      smul_eq_mul]
    ring
  | more n ih₀ ih₁ =>
    have h := congrArg (eval x) (gegenbauer_add_two lam n)
    simp only [eval_mul, eval_sub, eval_C, eval_X, ih₀, ih₁] at h
    have hn : IsUnit ((n : R) + 2) := by
      simpa using TauCeti.isUnit_natCast_add_of_ne_zero ℚ (A := R) n two_ne_zero
    refine hn.mul_left_cancel ?_
    have hc := congrArg (PowerSeries.coeff (n + 1)) hode
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative] at hc
    rw [PowerSeries.coeff_X_mul_derivative] at hc
    push_cast at h hc ⊢
    linear_combination h - hc

/-- **Gegenbauer polynomials as a convolution of binomial coefficients** (DLMF 18.5.11): if
`w + w' = 2x` and `w w' = 1`, then `C_n^{(λ)}(x) = ∑_{j+k=n} (λ)_j (λ)_k / (j! k!) wʲ w'ᵏ`. Here
`Ring.multichoose λ j = (λ)_j / j!`. -/
theorem eval_gegenbauer_eq_sum_antidiagonal (lam : R) {x w w' : R} (hx : w + w' = 2 * x)
    (hw : w * w' = 1) (n : ℕ) :
    (gegenbauer lam n).eval x =
      ∑ ij ∈ antidiagonal n,
        (Ring.multichoose lam ij.1 * w ^ ij.1) * (Ring.multichoose lam ij.2 * w' ^ ij.2) := by
  have hQ : 1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2 =
      (1 - PowerSeries.C w * PowerSeries.X) * (1 - PowerSeries.C w' * PowerSeries.X) := by
    have hC : PowerSeries.C w * PowerSeries.C w' = (1 : PowerSeries R) := by
      rw [← map_mul, hw, map_one]
    rw [← hx, map_add]
    linear_combination -PowerSeries.X ^ 2 * hC
  have h := congrArg (PowerSeries.coeff n) (mk_eval_gegenbauer lam x)
  rw [hQ, PowerSeries.binomialPow_mul (by simp) (by simp), PowerSeries.coeff_mk,
    PowerSeries.coeff_mul] at h
  simpa only [PowerSeries.coeff_binomialPow_one_sub_C_mul_X_neg, smul_eq_mul] using h

end Polynomial
