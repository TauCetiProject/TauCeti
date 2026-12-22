/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.RingTheory.AdjoinRoot.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Norms in `R[X]/(X ^ n - a)`

Let `R` be a nontrivial commutative ring, `a ∈ R` and `n ≠ 0`, and write `y` for the class of `X`
in `S = R[X]/(X ^ n - C a)`, so that `S` is free over `R` with basis `1, y, …, y ^ (n - 1)`
(`AdjoinRoot.basisXPowSubC`). Multiplication by `x = ∑ c_k y ^ k` has, in this basis, the
`a`-twisted circulant matrix with entries `c_(i - j)` on and below the diagonal and `a c_(i - j)`
above it, the index `i - j` being read modulo `n`: multiplying `y ^ j` by `y ^ k` gives
`y ^ (j + k)` when `j + k < n` and `a y ^ (j + k - n)` otherwise. Modulo `a` this matrix is lower
triangular with diagonal `c_0`, so the norm of `x` is congruent to `c_0 ^ n` modulo `a`.

For the cyclic cover `y ^ n = f(x)` of the line, with `R = K[x]` and `a = f`, this congruence says
that the norm of a function on the curve, evaluated at a root of `f`, is the `n`-th power of the
function's value at the corresponding branch point `y = 0`. This is the identity behind the
`x - T` map in descent on Jacobians of such curves.

## Main results

* `AdjoinRoot.leftMulMatrix_basisXPowSubC_apply`: the matrix of multiplication by `x` in the basis
  `1, y, …, y ^ (n - 1)`.
* `AdjoinRoot.dvd_norm_sub_repr_zero_pow`: `a` divides `N(x) - c_0 ^ n`.
* `AdjoinRoot.map_norm_eq_lift_pow`: a ring map killing `a` sends the norm to the `n`-th power
  of the value at zero.

## References

* E. F. Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*,
  Math. Ann. 310 (1998), 447–471, Section 3.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) [NeZero n] (a : R)

/-- **The matrix of multiplication in `R[X]/(X ^ n - C a)`.** In the basis `1, y, …, y ^ (n - 1)`,
multiplication by `x` has the `a`-twisted circulant matrix: its entry at `(i, j)` is the coordinate
of `x` at `i - j` (in `Fin n`), multiplied by `a` when `i < j`. -/
theorem leftMulMatrix_basisXPowSubC_apply (x : AdjoinRoot (X ^ n - C a)) (i j : Fin n) :
    Algebra.leftMulMatrix (basisXPowSubC n a) x i j =
      (if j ≤ i then 1 else a) * (basisXPowSubC n a).repr x (i - j) := by
  conv_lhs => rw [← (basisXPowSubC n a).sum_repr x]
  rw [map_sum]
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Algebra.leftMulMatrix_eq_repr_mul, basisXPowSubC_repr_mul_apply, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp [mul_comm]

/-- **The norm in `R[X]/(X ^ n - C a)` modulo `a`.** If `x` has coordinate `c_0` at `1` in the
basis `1, y, …, y ^ (n - 1)`, then `a` divides `N(x) - c_0 ^ n`: modulo `a` the matrix of
multiplication by `x` is lower triangular with diagonal `c_0`. -/
theorem dvd_norm_sub_repr_zero_pow (x : AdjoinRoot (X ^ n - C a)) :
    a ∣ Algebra.norm R x - (basisXPowSubC n a).repr x 0 ^ n := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Algebra.norm_eq_matrix_det
    (basisXPowSubC n a), RingHom.map_det, map_pow, Matrix.det_of_isLowerTriangular]
  · simp [leftMulMatrix_basisXPowSubC_apply]
  · intro i j hij
    have hji : ¬j ≤ i := not_le.mpr (OrderDual.toDual_lt_toDual.mp hij)
    simp [leftMulMatrix_basisXPowSubC_apply, hji]

/-- For `n ≠ 0`, any ring map killing `a` sends the norm to the nth power of the value at zero. -/
theorem map_norm_eq_lift_pow {R : Type*} [CommRing R] {S : Type*} [CommRing S]
    {n : ℕ} [NeZero n] {a : R} (x : AdjoinRoot (X ^ n - C a)) (φ : R →+* S) (hφ : φ a = 0) :
    φ (Algebra.norm R x) =
      (lift φ 0 (f := X ^ n - C a) (by simp [NeZero.ne n, hφ]) x) ^ n := by
  nontriviality S
  have := φ.domain_nontrivial
  have hd := map_dvd φ (dvd_norm_sub_repr_zero_pow n a x)
  rw [hφ, zero_dvd_iff, map_sub, sub_eq_zero, map_pow] at hd
  rw [hd, apply_eq_apply_repr_zero_of_apply_root_eq_zero x (lift φ 0 _) (lift_root _), lift_of]

end AdjoinRoot
