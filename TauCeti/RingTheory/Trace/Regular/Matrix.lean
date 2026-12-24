/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import TauCeti.RingTheory.Trace.Regular

/-!
# The regular trace on a matrix algebra

For matrices over a finite free algebra, each column contributes the regular trace of the
sum of the diagonal entries. This accounts for the size factor in the discriminant of the
matrix algebra, including when its coefficients do not commute.

The coordinate calculation extends `Matrix.trace_mulLeft` for commutative coefficients in
`TauCeti.LinearAlgebra.Matrix.Trace.LinearMap`.
-/

public section

open Module

namespace Matrix

variable {R S n : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [Module.Free R S]
  [Module.Finite R S] [Fintype n]

/-- The regular trace of a matrix over a finite free algebra is its size times the regular
trace of its matrix trace. -/
@[simp]
theorem trace_lmul (A : Matrix n n S) :
    LinearMap.trace R _ (LinearMap.mul R (Matrix n n S) A) =
      Fintype.card n * LinearMap.trace R S (LinearMap.mul R S A.trace) := by
  classical
  let b := Module.Free.chooseBasis R S
  rw [LinearMap.trace_eq_matrix_trace R (b.matrix n n), Matrix.trace, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, diag_apply, LinearMap.toMatrix_apply, Basis.matrix_apply]
  rw [Matrix.trace, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_eq_matrix_trace R b, Matrix.trace]
  simp [Basis.matrix, LinearMap.toMatrix_apply, mul_single_apply_same]

end Matrix
