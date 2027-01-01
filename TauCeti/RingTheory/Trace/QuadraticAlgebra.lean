/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.QuadraticAlgebra

/-!
# Gram matrices of twisted trace forms of quadratic algebras

For a commutative ring `R`, `a b ∈ R` and `h` in the quadratic algebra
`QuadraticAlgebra R a b = R[ω] / (ω² - b ω - a)`, the trace form twisted by `h` is the bilinear
form `(x, y) ↦ Tr (x h y)`, whose quadratic form is `x ↦ Tr (h x²)`. In the basis `1, ω` its Gram
matrix, for `h = u + v ω`, is `[[t₀, t₁], [t₁, a t₀ + b t₁]]` with `t₀ = Tr h = 2u + bv` and
`t₁ = Tr (h ω) = bu + (2a + b²) v` (`QuadraticAlgebra.traceForm_compl₂_lmul_toMatrix_basis`). Its
determinant is `discr a b * norm h` (`QuadraticAlgebra.det_traceForm_compl₂_lmul_toMatrix_basis`).

The indices of inertia of these forms over an ordered field are computed in
`TauCeti.RingTheory.Trace.OrderedField`.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, proof of Theorem 5.3.
-/

public section

open Matrix

namespace QuadraticAlgebra

variable {R : Type*} [CommRing R] {a b : R}

/-- In the basis `1, ω` of `QuadraticAlgebra R a b`, the trace form twisted by `h = u + v ω` has
Gram matrix `[[t₀, t₁], [t₁, a t₀ + b t₁]]`, where `t₀ = Tr h = 2u + bv` and
`t₁ = Tr (h ω) = bu + (2a + b²) v`. -/
theorem traceForm_compl₂_lmul_toMatrix_basis (h : QuadraticAlgebra R a b) :
    LinearMap.BilinForm.toMatrix (basis a b)
        ((Algebra.traceForm R (QuadraticAlgebra R a b)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R a b) h)) =
      !![2 * h.re + b * h.im, b * h.re + (2 * a + b ^ 2) * h.im;
        b * h.re + (2 * a + b ^ 2) * h.im,
          (2 * a + b ^ 2) * h.re + b * (3 * a + b ^ 2) * h.im] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.BilinForm.toMatrix_apply, Algebra.traceForm_apply, trace_def] <;> ring

/-- In the basis `1, ω` of `QuadraticAlgebra R a b`, the Gram determinant of the trace form
twisted by `h` is `discr a b * norm h`. -/
theorem det_traceForm_compl₂_lmul_toMatrix_basis (h : QuadraticAlgebra R a b) :
    (LinearMap.BilinForm.toMatrix (basis a b)
      ((Algebra.traceForm R (QuadraticAlgebra R a b)).compl₂
        (Algebra.lmul R (QuadraticAlgebra R a b) h))).det = discr a b * norm h := by
  rw [traceForm_compl₂_lmul_toMatrix_basis, det_fin_two_of, discr_def, norm_def]
  ring

end QuadraticAlgebra
