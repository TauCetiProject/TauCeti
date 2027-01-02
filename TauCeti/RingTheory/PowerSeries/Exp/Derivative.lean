/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.Algebra.Polynomial.ExpDerivFactor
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
* `PowerSeries.iterate_derivative_coe_mul_rescale_exp`: the `m`-th derivative of
  `Q (X) exp (ψ X)` is `((D + ψ) ^ m Q) (X) exp (ψ X)`.
* `Polynomial.iterate_derivative_polynomial_smul_rescale_exp`: the same for `Q ∈ R[X]` and `ψ ∈ R`,
  where `A` is an `R`-algebra.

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

/-- **The derivatives of an exponential polynomial**, for a polynomial `Q` and a frequency `ψ` over
a commutative semiring `R` of which `A` is an algebra: the `m`-th derivative of `Q (X) exp (ψ X)` is
`((D + ψ) ^ m Q) (X) exp (ψ X)`. -/
theorem _root_.Polynomial.iterate_derivative_polynomial_smul_rescale_exp
    {R : Type*} [CommSemiring R] [Algebra R A]
    (Q : R[X]) (ψ : R) (m : ℕ) :
    (d⁄dX)^[m] (Q • rescale (algebraMap R A ψ) (exp A)) =
      Polynomial.expDerivFactor ψ m Q • rescale (algebraMap R A ψ) (exp A) := by
  have h (P : R[X]) (f : A⟦X⟧) : P • f = ((P.map (algebraMap R A) : A[X]) : A⟦X⟧) * f := by
    rw [Algebra.smul_def, algebraMap_apply', Polynomial.polynomial_map_coe]
  rw [h, h, iterate_derivative_coe_mul_rescale_exp, Polynomial.map_expDerivFactor]

open Module Polynomial in
/-- A polynomial multiple of `exp (a X)` lies in the generalized eigenspace of formal
differentiation with eigenvalue `a`. -/
theorem _root_.Polynomial.coe_mul_rescale_exp_mem_maxGenEigenspace
    {k R : Type*} [CommRing k] [CommRing R] [Algebra ℚ R] [Algebra k R]
    (p : R[X]) (a : k) :
    (p : R⟦X⟧) * rescale (algebraMap k R a) (exp R) ∈
      End.maxGenEigenspace (derivative.toLinearMap.restrictScalars k) a := by
  let T := derivative.toLinearMap.restrictScalars k - a • (1 : End k R⟦X⟧)
  have step : Function.Semiconj
      (fun q : R[X] ↦ (q : R⟦X⟧) * rescale (algebraMap k R a) (exp R))
      Polynomial.derivative T := by
    intro q
    simp [T, Derivation.leibniz, derivative_coe, derivative_rescale, derivative_exp,
      Algebra.smul_def, PowerSeries.algebraMap_apply, mul_comm, mul_left_comm]
  refine (End.mem_maxGenEigenspace ..).mpr ⟨p.natDegree + 1, ?_⟩
  simpa only [pow_apply_eq_iterate, iterate_derivative_eq_zero p.natDegree.lt_succ_self,
    Polynomial.coe_zero, zero_mul] using (step.iterate_right (p.natDegree + 1) p).symm

end PowerSeries
