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

## References

* E. F. Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*,
  Math. Ann. 310 (1998), 447–471, Section 3.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) [NeZero n] (a : R)

/-- The product of two basis vectors `y ^ k` and `y ^ j` of `R[X]/(X ^ n - C a)` has the single
coordinate `1` at `k + j` if `k + j < n`, and `a` at `k + j - n` otherwise; in both cases the
coordinate at `i` is nonzero only if `i - j = k` in `Fin n`. -/
private theorem basisXPowSubC_repr_mul_apply (i j k : Fin n) :
    (basisXPowSubC n a).repr (basisXPowSubC n a k * basisXPowSubC n a j) i =
      (if j ≤ i then 1 else a) * if k = i - j then 1 else 0 := by
  have hk : k = i - j ↔ (i : ℕ) = k + j ∨ (i : ℕ) + n = k + j := by
    rw [Fin.ext_iff]
    rcases le_or_gt j i with h | h
    · rw [Fin.coe_sub_iff_le.mpr h]
      omega
    · rw [Fin.coe_sub_iff_lt.mpr h]
      omega
  rw [basisXPowSubC_apply, basisXPowSubC_apply, ← pow_add]
  rcases lt_or_ge ((k : ℕ) + j) n with h | h
  · rw [basisXPowSubC_repr_root_pow _ _ ⟨k + j, h⟩, Finsupp.single_apply]
    simp only [hk, Fin.ext_iff, Fin.le_def]
    split_ifs <;> first | (exfalso; omega) | simp
  · -- `y ^ (k + j) = a y ^ (k + j - n)`
    have hlt : (k : ℕ) + j - n < n := by omega
    rw [show (k : ℕ) + j = n + ((⟨k + j - n, hlt⟩ : Fin n) : ℕ) by simp; omega, pow_add,
      AdjoinRoot.root_X_pow_sub_C_pow, ← algebraMap_eq,
      basisXPowSubC_repr_algebraMap_mul_root_pow, Finsupp.single_apply]
    simp only [hk, Fin.ext_iff, Fin.le_def]
    split_ifs <;> first | (exfalso; omega) | simp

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

end AdjoinRoot
