/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.QuadraticAlgebra
import TauCeti.LinearAlgebra.QuadraticForm.Binary.Signature

/-!
# Twisted trace forms of the quadratic algebras `R[√a]`

For a commutative ring `R`, `a ∈ R` and `h` in the quadratic algebra
`QuadraticAlgebra R a 0 = R[ω] / (ω² - a)`, the trace form twisted by `h` is the bilinear form
`(x, y) ↦ Tr (x h y)`, whose quadratic form is `x ↦ Tr (h x²)`. In the basis `1, ω` its Gram
matrix, for `h = u + v ω`, is `[[2u, 2av], [2av, 2au]]`, of determinant `4a (u² - a v²)`
(`QuadraticAlgebra.traceForm_compl₂_lmul_toMatrix_basis`).

Over an ordered field this gives the indices of inertia of the twisted trace form in two cases: the
quadratic fields `R[√a]` with `a < 0`, which have no `R`-algebra map to `R`, and the dual numbers,
the simplest nonreduced algebra.

* For `a < 0`, the field `R[√a]`, for instance `R[i] = QuadraticAlgebra R (-1) 0`, the form has
  one positive and one negative square when `h ≠ 0`, since its Gram determinant is then negative,
  and is zero when `h = 0`; its signature is `0` in both cases
  (`QuadraticAlgebra.sigPos_traceForm_compl₂_lmul_of_neg`,
  `QuadraticAlgebra.sigNeg_traceForm_compl₂_lmul_of_neg`).
* For `a = 0`, the dual numbers `R[ε] = QuadraticAlgebra R 0 0`, the Gram matrix is
  `diag(2u, 0)`, so the form has one positive square if `u > 0`, one negative square if `u < 0`,
  and none if `u = 0` (`QuadraticAlgebra.sigPos_traceForm_compl₂_lmul_dualNumber`,
  `QuadraticAlgebra.sigNeg_traceForm_compl₂_lmul_dualNumber`).

In both cases the signature, the positive index minus the negative index, agrees with
`TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul`, which over a real closed field equates it with
the number of `R`-algebra maps `φ` to `R` with `φ h > 0` minus the number with `φ h < 0`. For
`a < 0` there is no such map (`QuadraticAlgebra.isEmpty_algHom_of_neg`), and for `a = 0` there is
exactly one, which sends `h` to `u` (`QuadraticAlgebra.natCard_algHom_dualNumber`,
`QuadraticAlgebra.algHom_dualNumber_apply`).

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, proof of Theorem 5.3.
* S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, proof of Theorem 4.100.
-/

public section

open Matrix

namespace QuadraticAlgebra

variable {R : Type*}

/-- In the basis `1, ω` of `QuadraticAlgebra R a 0`, the trace form twisted by `h = u + v ω` has
Gram matrix `[[2u, 2av], [2av, 2au]]`. -/
theorem traceForm_compl₂_lmul_toMatrix_basis [CommRing R] {a : R} (h : QuadraticAlgebra R a 0) :
    LinearMap.BilinForm.toMatrix (basis a 0)
        ((Algebra.traceForm R (QuadraticAlgebra R a 0)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R a 0) h)) =
      !![2 * h.re, 2 * a * h.im; 2 * a * h.im, 2 * a * h.re] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.BilinForm.toMatrix_apply, Algebra.traceForm_apply, trace_def] <;> ring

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

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

section Neg

variable {a : R}

/-- For `a < 0` and `h ≠ 0`, the Gram determinant `4a (u² - a v²)` of the trace form of
`QuadraticAlgebra R a 0` twisted by `h = u + v ω` is negative. -/
private theorem det_toMatrix_traceForm_compl₂_lmul_neg (ha : a < 0)
    {h : QuadraticAlgebra R a 0} (hh : h ≠ 0) :
    (LinearMap.BilinForm.toMatrix (basis a 0)
      ((Algebra.traceForm R (QuadraticAlgebra R a 0)).compl₂
        (Algebra.lmul R (QuadraticAlgebra R a 0) h))).det < 0 := by
  have : h.re ≠ 0 ∨ h.im ≠ 0 := by
    by_contra! H
    exact hh (QuadraticAlgebra.ext H.1 H.2)
  rw [traceForm_compl₂_lmul_toMatrix_basis, det_fin_two_of]
  rcases this with h1 | h1 <;>
    nlinarith [sq_pos_of_ne_zero h1, sq_nonneg h.re, sq_nonneg h.im, mul_pos_of_neg_of_neg ha ha]

/-- For `a < 0`, the trace form of `QuadraticAlgebra R a 0`, such as `R[i]`, twisted by `h` has
one positive square if `h ≠ 0`, and none if `h = 0`. -/
theorem sigPos_traceForm_compl₂_lmul_of_neg (ha : a < 0) (h : QuadraticAlgebra R a 0) :
    sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R a 0)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R a 0) h))) = if h = 0 then 0 else 1 := by
  split_ifs with hh
  · rw [hh, map_zero, show (Algebra.traceForm R (QuadraticAlgebra R a 0)).compl₂ 0 = 0 from
      LinearMap.ext₂ fun _ _ ↦ by simp]
    simp
  · exact LinearMap.BilinForm.sigPos_eq_one_of_det_toMatrix_neg (basis a 0)
      (det_toMatrix_traceForm_compl₂_lmul_neg ha hh)

/-- For `a < 0`, the trace form of `QuadraticAlgebra R a 0`, such as `R[i]`, twisted by `h` has
one negative square if `h ≠ 0`, and none if `h = 0`. -/
theorem sigNeg_traceForm_compl₂_lmul_of_neg (ha : a < 0) (h : QuadraticAlgebra R a 0) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R a 0)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R a 0) h))) = if h = 0 then 0 else 1 := by
  split_ifs with hh
  · rw [hh, map_zero, show (Algebra.traceForm R (QuadraticAlgebra R a 0)).compl₂ 0 = 0 from
      LinearMap.ext₂ fun _ _ ↦ by simp]
    simp
  · exact LinearMap.BilinForm.sigNeg_eq_one_of_det_toMatrix_neg (basis a 0)
      (det_toMatrix_traceForm_compl₂_lmul_neg ha hh)

end Neg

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
