/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.Algebra.Polynomial.ExpDerivFactor
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Derivatives of exponential polynomials

Over a commutative `ℚ`-algebra `A`, the exponential polynomial `Q (X) exp (ψ X)`, for a polynomial
`Q` and `ψ ∈ A`, is the formal power series `Q * rescale ψ (exp A)`. Its formal derivative is
`(Q′ + ψ Q) exp (ψ X)`, so its `m`-th formal derivative is `((D + ψ) ^ m Q) (X) exp (ψ X)`, with
`(D + ψ) ^ m` the operator `Polynomial.expDerivFactor ψ m`. This is what makes the derivatives of
the auxiliary functions of Baker's method again exponential polynomials with the same frequencies,
whose polynomial parts are computed by `Polynomial.expDerivFactor`.

The identity only uses that `exp (ψ X)` satisfies `f′ = ψ f`, and it is proved in that form, for
any power series `f` over a commutative semiring.

## Main results

* `PowerSeries.derivative_rescale_exp`: `d/dX exp (ψ X) = ψ exp (ψ X)`.
* `PowerSeries.iterate_derivative_coe_mul_of_derivative_eq_C_mul`: if `f′ = c f`, then the `m`-th
  derivative of `Q f` is `((D + c) ^ m Q) f`.
* `PowerSeries.factorial_mul_coeff_coe_mul_of_derivative_eq_C_mul`: if `f′ = c f`, then
  `s! * coeff s (Q f)` equals `(Polynomial.expDerivFactor c s Q).eval 0 * constantCoeff f`.
* `PowerSeries.sum_range_coeff_mul_factorial_mul_coeff_coe_mul_of_derivative_eq_C_mul`: if
  `f′ = c f`, pairing the coefficients of `P` with `s! * coeff s (Q f)` yields
  `(∑ d ≤ natDegree Q, Q.coeff d * (derivative^[d] P).eval c) * constantCoeff f`.
* `PowerSeries.iterate_derivative_coe_mul_rescale_exp`: the `m`-th derivative of
  `Q (X) exp (ψ X)` is `((D + ψ) ^ m Q) (X) exp (ψ X)`.
* `PowerSeries.factorial_mul_coeff_coe_mul_rescale_exp`: `s! * coeff s (Q * exp (ψ X))` equals
  `(Polynomial.expDerivFactor ψ s Q).eval 0`.
* `PowerSeries.sum_range_coeff_mul_factorial_mul_coeff_coe_mul_rescale_exp`: pairing the
  coefficients of a polynomial `P` with `s! * coeff s (Q * exp (ψ X))` yields
  `∑ d ≤ natDegree Q, Q.coeff d * (derivative^[d] P).eval ψ`.

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2.
-/

public section

open scoped Polynomial

namespace PowerSeries

/-- If `f′ = c f`, then `(Q f)′ = (Q′ + c Q) f` for a polynomial `Q`. -/
theorem derivative_coe_mul_of_derivative_eq_C_mul {A : Type*} [CommSemiring A] {f : A⟦X⟧}
    {c : A} (hf : d⁄dX f = C c * f) (Q : A[X]) :
    d⁄dX ((Q : A⟦X⟧) * f) = ((Polynomial.expDerivFactor c 1 Q : A[X]) : A⟦X⟧) * f := by
  rw [Polynomial.expDerivFactor_one, Derivation.leibniz, hf]
  push_cast [derivative_coe, smul_eq_mul]
  ring

/-- If `f′ = c f`, then the `m`-th derivative of `Q f` is `((D + c) ^ m Q) f` for a polynomial
`Q`. -/
theorem iterate_derivative_coe_mul_of_derivative_eq_C_mul {A : Type*} [CommSemiring A]
    {f : A⟦X⟧} {c : A} (hf : d⁄dX f = C c * f) (Q : A[X]) (m : ℕ) :
    (d⁄dX)^[m] ((Q : A⟦X⟧) * f) = ((Polynomial.expDerivFactor c m Q : A[X]) : A⟦X⟧) * f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivative_coe_mul_of_derivative_eq_C_mul hf,
      ← Polynomial.expDerivFactor_add, add_comm]

/-- If `f′ = c f`, then multiplying the `s`-th coefficient of `Q f` by `s!` yields
`(Polynomial.expDerivFactor c s Q).eval 0 * constantCoeff f`. -/
theorem factorial_mul_coeff_coe_mul_of_derivative_eq_C_mul {A : Type*} [CommSemiring A] {f : A⟦X⟧}
    {c : A} (hf : d⁄dX f = C c * f) (Q : A[X]) (s : ℕ) :
    (s.factorial : A) * coeff s ((Q : A⟦X⟧) * f) =
      (Polynomial.expDerivFactor c s Q).eval 0 * constantCoeff f := by
  rw [← constantCoeff_iterate_derivative, iterate_derivative_coe_mul_of_derivative_eq_C_mul hf,
    map_mul]
  simp [← coeff_zero_eq_constantCoeff, Polynomial.coeff_zero_eq_eval_zero]

/-- If `f′ = c f`, then pairing the coefficients of a polynomial `P` against `s! * coeff s (Q f)`
evaluates the iterated derivatives of `P` at `c`, weighted by the coefficients of `Q`, times
`constantCoeff f`. -/
theorem sum_range_coeff_mul_factorial_mul_coeff_coe_mul_of_derivative_eq_C_mul {A : Type*}
    [CommSemiring A] {f : A⟦X⟧} {c : A} (hf : d⁄dX f = C c * f) (Q P : A[X]) :
    ∑ s ∈ Finset.range (P.natDegree + 1),
        P.coeff s * ((s.factorial : A) * coeff s ((Q : A⟦X⟧) * f)) =
      (∑ d ∈ Finset.range (Q.natDegree + 1),
        Q.coeff d * (Polynomial.derivative^[d] P).eval c) * constantCoeff f := by
  have hterm (s : ℕ) :
      P.coeff s * ((s.factorial : A) * coeff s ((Q : A⟦X⟧) * f)) =
        ∑ d ∈ Finset.range (Q.natDegree + 1),
          P.coeff s *
            ((Polynomial.expDerivFactor c s
              (Polynomial.C (Q.coeff d) * Polynomial.X ^ d)).eval 0 * constantCoeff f) := by
    conv_lhs =>
      rw [factorial_mul_coeff_coe_mul_of_derivative_eq_C_mul hf, Q.as_sum_range_C_mul_X_pow]
      simp only [map_sum, Polynomial.eval_finsetSum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_zero_expDerivFactor_X_pow]
  rw [Polynomial.eval_iterate_derivative_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The derivative of `exp (ψ X)` is `ψ exp (ψ X)`. -/
@[simp]
theorem derivative_rescale_exp (ψ : A) :
    d⁄dX (rescale ψ (exp A)) = C ψ * rescale ψ (exp A) := by
  rw [derivative_rescale, derivative_exp]

/-- **The derivatives of an exponential polynomial.** The `m`-th derivative of `Q (X) exp (ψ X)`
is `((D + ψ) ^ m Q) (X) exp (ψ X)`. -/
theorem iterate_derivative_coe_mul_rescale_exp (Q : A[X]) (ψ : A) (m : ℕ) :
    (d⁄dX)^[m] ((Q : A⟦X⟧) * rescale ψ (exp A)) =
      ((Polynomial.expDerivFactor ψ m Q : A[X]) : A⟦X⟧) * rescale ψ (exp A) :=
  iterate_derivative_coe_mul_of_derivative_eq_C_mul (derivative_rescale_exp ψ) Q m

/-- Multiplying the `s`-th coefficient of `Q (X) exp (ψ X)` by `s!` yields the constant term of
`Polynomial.expDerivFactor ψ s Q`. -/
theorem factorial_mul_coeff_coe_mul_rescale_exp (Q : A[X]) (ψ : A) (s : ℕ) :
    (s.factorial : A) * coeff s ((Q : A⟦X⟧) * rescale ψ (exp A)) =
      (Polynomial.expDerivFactor ψ s Q).eval 0 := by
  simpa [← coeff_zero_eq_constantCoeff] using
    factorial_mul_coeff_coe_mul_of_derivative_eq_C_mul (derivative_rescale_exp ψ) Q s

/-- Pairing the coefficients of a polynomial `P` against `s! * coeff s (Q * exp (ψ X))` evaluates
the iterated derivatives of `P` at `ψ` weighted by the coefficients of `Q`. -/
theorem sum_range_coeff_mul_factorial_mul_coeff_coe_mul_rescale_exp (Q : A[X]) (ψ : A)
    (P : A[X]) :
    ∑ s ∈ Finset.range (P.natDegree + 1),
        P.coeff s * ((s.factorial : A) * coeff s ((Q : A⟦X⟧) * rescale ψ (exp A))) =
      ∑ d ∈ Finset.range (Q.natDegree + 1),
        Q.coeff d * (Polynomial.derivative^[d] P).eval ψ := by
  simpa [← coeff_zero_eq_constantCoeff] using
    sum_range_coeff_mul_factorial_mul_coeff_coe_mul_of_derivative_eq_C_mul
      (derivative_rescale_exp ψ) Q P

end PowerSeries
