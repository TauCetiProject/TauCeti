/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.QuadraticAlgebra
import TauCeti.LinearAlgebra.QuadraticForm.Binary.Signature

/-!
# Twisted trace forms of quadratic algebras

For a commutative ring `R`, `a b ∈ R` and `h` in the quadratic algebra
`QuadraticAlgebra R a b = R[ω] / (ω² - b ω - a)`, the trace form twisted by `h` is the bilinear
form `(x, y) ↦ Tr (x h y)`, whose quadratic form is `x ↦ Tr (h x²)`. In the basis `1, ω` its Gram
matrix, for `h = u + v ω`, is `[[t₀, t₁], [t₁, a t₀ + b t₁]]` with `t₀ = Tr h = 2u + bv` and
`t₁ = Tr (h ω) = bu + (2a + b²) v` (`QuadraticAlgebra.traceForm_compl₂_lmul_toMatrix_basis`). Its
determinant is `discr a b * norm h` (`QuadraticAlgebra.det_traceForm_compl₂_lmul_toMatrix_basis`).

Over an ordered field this gives the indices of inertia of the twisted trace form in two cases: the
quadratic fields with negative discriminant, which have no `R`-algebra map to `R`, and the dual
numbers, the simplest nonreduced algebra.

* For `discr a b < 0`, for instance `R[i] = QuadraticAlgebra R (-1) 0`, the form has one positive
  and one negative square when `h ≠ 0`, since its Gram determinant is then negative, and is zero
  when `h = 0`; its signature is `0` in both cases
  (`QuadraticAlgebra.sigPos_traceForm_compl₂_lmul_of_discr_neg`,
  `QuadraticAlgebra.sigNeg_traceForm_compl₂_lmul_of_discr_neg`).
* For `a = b = 0`, the dual numbers `R[ε] = QuadraticAlgebra R 0 0`, the Gram matrix is
  `diag(2u, 0)`, so the form has one positive square if `u > 0`, one negative square if `u < 0`,
  and none if `u = 0` (`QuadraticAlgebra.sigPos_traceForm_compl₂_lmul_dualNumber`,
  `QuadraticAlgebra.sigNeg_traceForm_compl₂_lmul_dualNumber`).

In both cases the signature, the positive index minus the negative index, agrees with
`TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul`, which over a real closed field equates it with
the number of `R`-algebra maps `φ` to `R` with `φ h > 0` minus the number with `φ h < 0`. For
`discr a b < 0` there is no such map (`QuadraticAlgebra.isEmpty_algHom_of_discr_neg`), and for the
dual numbers there is exactly one, which sends `h` to `u`
(`QuadraticAlgebra.natCard_algHom_dualNumber`, `QuadraticAlgebra.algHom_dualNumber_apply`).

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, proof of Theorem 5.3.
* S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, proof of Theorem 4.100.
-/

public section

open Matrix

namespace QuadraticAlgebra

variable {R : Type*}

/-- In the basis `1, ω` of `QuadraticAlgebra R a b`, the trace form twisted by `h = u + v ω` has
Gram matrix `[[t₀, t₁], [t₁, a t₀ + b t₁]]`, where `t₀ = Tr h = 2u + bv` and
`t₁ = Tr (h ω) = bu + (2a + b²) v`. -/
theorem traceForm_compl₂_lmul_toMatrix_basis [CommRing R] {a b : R}
    (h : QuadraticAlgebra R a b) :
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
theorem det_traceForm_compl₂_lmul_toMatrix_basis [CommRing R] {a b : R}
    (h : QuadraticAlgebra R a b) :
    (LinearMap.BilinForm.toMatrix (basis a b)
      ((Algebra.traceForm R (QuadraticAlgebra R a b)).compl₂
        (Algebra.lmul R (QuadraticAlgebra R a b) h))).det = discr a b * norm h := by
  rw [traceForm_compl₂_lmul_toMatrix_basis, det_fin_two_of, discr_def, norm_def]
  ring

/-- In the basis `1, ω` of the dual numbers `QuadraticAlgebra R 0 0`, the trace form twisted by
`h = u + v ω` is `diag(2u, 0)`. -/
private theorem traceForm_compl₂_lmul_toMatrix_basis_dualNumber [CommRing R]
    (h : QuadraticAlgebra R 0 0) :
    LinearMap.BilinForm.toMatrix (basis 0 0)
        ((Algebra.traceForm R (QuadraticAlgebra R 0 0)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R 0 0) h)) = diagonal ![2 * h.re, 0] := by
  rw [traceForm_compl₂_lmul_toMatrix_basis]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For `discr a b < 0` and `h ≠ 0`, the Gram determinant `discr a b * norm h` of the trace form of
`QuadraticAlgebra R a b` twisted by `h` is negative. -/
private theorem det_toMatrix_traceForm_compl₂_lmul_neg [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b : R} (hd : discr a b < 0)
    {h : QuadraticAlgebra R a b} (hh : h ≠ 0) :
    (LinearMap.BilinForm.toMatrix (basis a b)
      ((Algebra.traceForm R (QuadraticAlgebra R a b)).compl₂
        (Algebra.lmul R (QuadraticAlgebra R a b) h))).det < 0 := by
  have : h.re ≠ 0 ∨ h.im ≠ 0 := by
    by_contra! H
    exact hh (QuadraticAlgebra.ext H.1 H.2)
  have hP : 0 < (2 * h.re + b * h.im) ^ 2 - discr a b * h.im ^ 2 := by
    rcases this with h1 | h1
    · rcases eq_or_ne h.im 0 with h2 | h2
      · simpa [h2] using sq_pos_of_ne_zero (mul_ne_zero two_ne_zero h1)
      · nlinarith [sq_nonneg (2 * h.re + b * h.im), sq_pos_of_ne_zero h2]
    · nlinarith [sq_nonneg (2 * h.re + b * h.im), sq_pos_of_ne_zero h1]
  have hN : 4 * norm h = (2 * h.re + b * h.im) ^ 2 - discr a b * h.im ^ 2 := by
    rw [norm_def, discr_def]; ring
  rw [det_traceForm_compl₂_lmul_toMatrix_basis]
  exact mul_neg_of_neg_of_pos hd (by linarith)

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

section DiscrNeg

variable {a b : R}

/-- For `discr a b < 0`, the trace form of `QuadraticAlgebra R a b`, such as `R[i]`, twisted by `h`
has one positive square if `h ≠ 0`, and none if `h = 0`. -/
theorem sigPos_traceForm_compl₂_lmul_of_discr_neg (hd : discr a b < 0)
    (h : QuadraticAlgebra R a b) :
    sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R a b)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R a b) h))) = if h = 0 then 0 else 1 := by
  split_ifs with hh
  · rw [hh, map_zero, show (Algebra.traceForm R (QuadraticAlgebra R a b)).compl₂ 0 = 0 from
      LinearMap.ext₂ fun _ _ ↦ by simp]
    simp
  · exact LinearMap.BilinForm.sigPos_eq_one_of_det_toMatrix_neg (basis a b)
      (det_toMatrix_traceForm_compl₂_lmul_neg hd hh)

/-- For `discr a b < 0`, the trace form of `QuadraticAlgebra R a b`, such as `R[i]`, twisted by `h`
has one negative square if `h ≠ 0`, and none if `h = 0`. -/
theorem sigNeg_traceForm_compl₂_lmul_of_discr_neg (hd : discr a b < 0)
    (h : QuadraticAlgebra R a b) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R a b)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R a b) h))) = if h = 0 then 0 else 1 := by
  split_ifs with hh
  · rw [hh, map_zero, show (Algebra.traceForm R (QuadraticAlgebra R a b)).compl₂ 0 = 0 from
      LinearMap.ext₂ fun _ _ ↦ by simp]
    simp
  · exact LinearMap.BilinForm.sigNeg_eq_one_of_det_toMatrix_neg (basis a b)
      (det_toMatrix_traceForm_compl₂_lmul_neg hd hh)

end DiscrNeg

section DualNumber

/-- The trace form of the dual numbers `QuadraticAlgebra R 0 0` twisted by `h` has one positive
square if the real part of `h` is positive, and none otherwise. -/
theorem sigPos_traceForm_compl₂_lmul_dualNumber (h : QuadraticAlgebra R 0 0) :
    sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R 0 0)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R 0 0) h))) = if 0 < h.re then 1 else 0 := by
  rw [LinearMap.BilinForm.sigPos_eq_ncard_of_toMatrix_eq_diagonal _
    (traceForm_compl₂_lmul_toMatrix_basis_dualNumber h)]
  split_ifs with hh
  · exact Set.ncard_eq_one.mpr ⟨0, by ext i; fin_cases i <;> simp [hh]⟩
  · exact (Set.ncard_eq_zero).mpr (by ext i; fin_cases i <;> simp [not_lt.mp hh])

/-- The trace form of the dual numbers `QuadraticAlgebra R 0 0` twisted by `h` has one negative
square if the real part of `h` is negative, and none otherwise. -/
theorem sigNeg_traceForm_compl₂_lmul_dualNumber (h : QuadraticAlgebra R 0 0) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R 0 0)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R 0 0) h))) = if h.re < 0 then 1 else 0 := by
  rw [LinearMap.BilinForm.sigNeg_eq_ncard_of_toMatrix_eq_diagonal _
    (traceForm_compl₂_lmul_toMatrix_basis_dualNumber h)]
  split_ifs with hh
  · exact Set.ncard_eq_one.mpr
      ⟨0, by ext i; fin_cases i <;> simp [mul_neg_of_pos_of_neg two_pos hh]⟩
  · exact (Set.ncard_eq_zero).mpr (by ext i; fin_cases i <;> simp [not_lt.mp hh])

end DualNumber

end QuadraticAlgebra
