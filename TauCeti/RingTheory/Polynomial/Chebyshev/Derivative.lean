/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility

/-!
# The derivative of the rescaled Chebyshev polynomials of the first kind

Mathlib's rescaled Chebyshev polynomials satisfy `Cₙ(2 cos θ) = 2 cos nθ` and
`Sₙ(2 cos θ) sin θ = sin (n + 1)θ`. This file proves, over an arbitrary commutative ring and for
all integer indices, that `Cₙ' = n Sₙ₋₁` (`Polynomial.Chebyshev.C_derivative_eq_S`), the analogue
for the rescaled polynomials of Mathlib's `Polynomial.Chebyshev.T_derivative_eq_U`.

## References

* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, 2003, §§1.2, 2.4.
-/

public section

namespace Polynomial.Chebyshev

variable (R : Type*) [CommRing R]

/-- The derivative of `Cₙ` is `n Sₙ₋₁`. -/
theorem C_derivative_eq_S (n : ℤ) : derivative (C R n) = n * S R (n - 1) := by
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp
  | add_two n ih1 ih2 =>
    have h₁ := congr(derivative $(C_add_two R n))
    have h₂ := S_add_two R (n - 1)
    have h₃ := C_eq_S_sub_S R (n + 1)
    simp only [derivative_sub, derivative_mul, derivative_X] at h₁
    linear_combination (norm := (push_cast; ring_nf))
      h₁ + (X : R[X]) * ih1 - ih2 + h₃ - (n + 1) * h₂
  | neg_add_one n ih1 ih2 =>
    have h₁ := congr(derivative $(C_sub_one R (-n)))
    have h₂ := S_sub_two R (-n)
    have h₃ := C_eq_S_sub_S R (-n)
    simp only [derivative_sub, derivative_mul, derivative_X] at h₁
    linear_combination (norm := (push_cast; ring_nf))
      h₁ + (X : R[X]) * ih1 - ih2 + h₃ + n * h₂

end Polynomial.Chebyshev
