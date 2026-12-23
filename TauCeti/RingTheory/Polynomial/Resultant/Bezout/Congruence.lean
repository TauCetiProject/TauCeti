/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel
public import TauCeti.RingTheory.Polynomial.Resultant.Bezout.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Congruences between Bézout matrices

Let `R` be a commutative ring. Multiplying two polynomials by a common factor `h` transforms
their Bézout matrix by the (rectangular) matrix of the multiplication by `h` on both sides, and
the Bézout matrix of `f` and `1` is a Hankel matrix of coefficients of `f`. Together these bring
the Bézout matrix of `f = q g + r` and `g` to block diagonal form: it is `S * B * Sᵀ`, with `S` a
Sylvester matrix and `B` the direct sum of the Bézout matrix of `r, g` and a Hankel matrix of
coefficients of `q`. This is the Euclidean step for the Bézoutian quadratic form.

## Main results

* `Polynomial.bezout_mul_right_mul_right`: the Bézout matrix of `f h` and `g h` is
  `A * bezout f g d * Aᵀ`, where column `j` of `A` holds the coefficients of `X ^ j * h`.
* `Polynomial.bezout_one_right`, `Polynomial.bezout_one_left`: the Bézout matrix of `f` and `1`
  is the Hankel matrix `(f_{i+j+1})`, and that of `1` and `f` is its negative.
* `Polynomial.bezout_mul_add_eq_sylvester_mul_mul_transpose`: the block diagonalization of the
  Bézout matrix of `q g + r` and `g` by the Sylvester matrix of `g` and `1`, whose determinant is
  `g_m ^ d` by `Polynomial.resultant_one_right`.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer
  (2006), §9.1.2, Lemma 9.7 (p. 328).
-/

public section

open TauCeti
open scoped Matrix Polynomial.Bivariate

namespace Polynomial

/-- The Bézout matrix of `f` and `1` is the Hankel matrix `(f_{i+j+1})_{i,j<d}`, the matrix of
coefficients of `(f(X) - f(Y)) / (X - Y)` when `deg f ≤ d`. -/
@[simp]
theorem bezout_one_right {R : Type*} [Ring R] (f : R[X]) (d : ℕ) :
    bezout f 1 d = hankelMatrix (fun k ↦ f.coeff (k + 1)) d := by
  ext i j
  rw [bezout_apply, hankelMatrix_apply, Finset.sum_eq_single 0]
  · simp [coeff_one]
  · intro k hk hk0
    rw [Finset.mem_range] at hk
    rw [coeff_one, coeff_one, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · simp

/-- The Bézout matrix of `1` and `f` is the negated Hankel matrix `(-f_{i+j+1})_{i,j<d}`. -/
@[simp]
theorem bezout_one_left {R : Type*} [Ring R] (f : R[X]) (d : ℕ) :
    bezout 1 f d = -hankelMatrix (fun k ↦ f.coeff (k + 1)) d := by
  -- `bezout_comm` needs a commutative ring; the entrywise computation works over any ring.
  ext i j
  rw [bezout_apply, Matrix.neg_apply, hankelMatrix_apply, Finset.sum_eq_single 0]
  · simp [coeff_one]
  · intro k hk hk0
    rw [Finset.mem_range] at hk
    rw [coeff_one, coeff_one, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · simp

variable {R : Type*} [CommRing R]

/-- `Polynomial.bezout_mul_right_mul_right` at sizes `n` large enough for the identity that
characterizes the Bézout matrix. -/
private theorem bezout_mul_right_mul_right_of_le {f g h : R[X]} {d n : ℕ} (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) (hn : h.natDegree + d ≤ n) :
    bezout (f * h) (g * h) n =
      (Matrix.of fun (i : Fin n) (j : Fin d) ↦ (X ^ (j : ℕ) * h).coeff i) * bezout f g d *
        (Matrix.of fun (i : Fin n) (j : Fin d) ↦ (X ^ (j : ℕ) * h).coeff i)ᵀ := by
  set A : Matrix (Fin n) (Fin d) R := Matrix.of fun i j ↦ (X ^ (j : ℕ) * h).coeff i with hA
  set φ : R →+* R[X][Y] := (C : R[X] →+* R[X][Y]).comp C with hφ
  -- The generating polynomial of a matrix `M` is the bilinear form of `M` at the powers of the
  -- two variables.
  have hform {k : ℕ} (M : Matrix (Fin k) (Fin k) R) :
      ∑ i, ∑ j, CC (M i j) * C X ^ (i : ℕ) * Y ^ (j : ℕ) =
        (fun i : Fin k ↦ (C X : R[X][Y]) ^ (i : ℕ)) ⬝ᵥ (M.map φ *ᵥ fun j ↦ Y ^ (j : ℕ)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.map_apply, hφ,
      RingHom.comp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  -- The powers of either variable, times `A`, are the columns `X ^ a * h` of `A`.
  have hdeg (a : Fin d) : (X ^ (a : ℕ) * h).natDegree < n := by
    have := natDegree_mul_le (p := (X : R[X]) ^ (a : ℕ)) (q := h)
    have := natDegree_X_pow_le (R := R) (a : ℕ)
    omega
  have hvec (ψ : R[X] →+* R[X][Y]) (hψ : ψ.comp C = φ) :
      (fun i : Fin n ↦ ψ X ^ (i : ℕ)) ᵥ* A.map φ = ψ h • fun a : Fin d ↦ ψ X ^ (a : ℕ) := by
    ext1 a
    rw [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, ← map_pow,
      ← map_mul, as_sum_range_C_mul_X_pow' _ (hdeg a), map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Matrix.map_apply, hA, Matrix.of_apply, map_mul,
      map_pow, ← hψ, RingHom.comp_apply, mul_comm]
  have hX := hvec C rfl
  have hY := hvec (mapRingHom C) (by ext; simp [hφ])
  simp only [coe_mapRingHom, map_X] at hY
  refine ((eq_bezout_iff (natDegree_mul_le.trans (by omega))
    (natDegree_mul_le.trans (by omega))).2 ?_).symm
  rw [hform, Matrix.map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hX, Matrix.transpose_map, Matrix.mulVec_transpose, hY,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, ← hform, smul_eq_mul, smul_eq_mul]
  -- the identity for `f h` and `g h` is the one for `f` and `g` times `h(X) h(Y)`
  simp only [map_mul, Polynomial.map_mul]
  linear_combination (C h * h.map C) * X_sub_Y_mul_sum_bezout hf hg

/-- **The Bézout matrix of two multiples of a polynomial.** If `deg f, deg g ≤ d`, the Bézout
matrix of `f h` and `g h` at any size `n` is `A * bezout f g d * Aᵀ`, where column `j` of the
`n × d` matrix `A` holds the coefficients of `X ^ j * h` of index less than `n`. For `h = 1` and
`d ≤ n` this pads the Bézout matrix of `f` and `g` with zeros. -/
theorem bezout_mul_right_mul_right {f g : R[X]} (h : R[X]) {d : ℕ} (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) (n : ℕ) :
    bezout (f * h) (g * h) n =
      (Matrix.of fun (i : Fin n) (j : Fin d) ↦ (X ^ (j : ℕ) * h).coeff i) * bezout f g d *
        (Matrix.of fun (i : Fin n) (j : Fin d) ↦ (X ^ (j : ℕ) * h).coeff i)ᵀ := by
  -- The entries do not depend on the size, so this is a corner of the identity at a larger size.
  ext i j
  have hij := congrFun₂ (bezout_mul_right_mul_right_of_le (h := h) (n := n + (h.natDegree + d))
    hf hg (Nat.le_add_left _ _)) (Fin.castAdd _ i) (Fin.castAdd _ j)
  simpa only [bezout_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.val_castAdd] using hij

/-- **The Euclidean step for the Bézout matrix.** If `deg g, deg r ≤ m` and `deg q ≤ d`, the
Bézout matrix of `q g + r` and `g` at size `m + d` is `S * B * Sᵀ`, where `B` is block diagonal
with blocks the Bézout matrix of `r` and `g` at size `m` and the Hankel matrix
`(q_{i+j+1})_{i,j<d}`, and `S` is the Sylvester matrix of `g` and `1` at the formal degrees `m`
and `d`. The determinant of `S` is `g_m ^ d` (`Polynomial.resultant_one_right`), so this is a
congruence when the coefficient `g_m` is a unit. -/
theorem bezout_mul_add_eq_sylvester_mul_mul_transpose {q g r : R[X]} {m d : ℕ}
    (hq : q.natDegree ≤ d) (hg : g.natDegree ≤ m) (hr : r.natDegree ≤ m) :
    bezout (q * g + r) g (m + d) =
      sylvester g 1 m d *
        (Matrix.fromBlocks (bezout r g m) 0 0
          (hankelMatrix (fun k ↦ q.coeff (k + 1)) d)).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm *
        (sylvester g 1 m d)ᵀ := by
  -- The columns of the Sylvester matrix are `1, X, …, X ^ (m - 1), g, X g, …, X ^ (d - 1) g`.
  have hS : sylvester g 1 m d = (Matrix.fromCols
      (Matrix.of fun (i : Fin (m + d)) (j : Fin m) ↦ (X ^ (j : ℕ) * 1 : R[X]).coeff i)
      (Matrix.of fun (i : Fin (m + d)) (j : Fin d) ↦ (X ^ (j : ℕ) * g).coeff i)).submatrix id
        finSumFinEquiv.symm := by
    rw [sylvester_eq_coeff_X_pow_mul hg (by simp)]
    ext i j
    induction j using Fin.addCases <;> simp
  have h₁ := bezout_mul_right_mul_right g (g := 1) hq (by simp) (m + d)
  have h₂ := bezout_mul_right_mul_right 1 hr hg (m + d)
  rw [one_mul] at h₁
  rw [mul_one, mul_one] at h₂
  rw [hS, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows, bezout_add_left, h₁, h₂, ← bezout_one_right, Matrix.mul_zero,
    Matrix.mul_zero, add_zero, zero_add]
  exact add_comm _ _

end Polynomial
