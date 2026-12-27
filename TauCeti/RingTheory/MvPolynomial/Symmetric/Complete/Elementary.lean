/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
public import TauCeti.LinearAlgebra.Matrix.Determinant.OffsetSign
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity

/-!
# The `h`--`e` convolution and the Toeplitz inverse

The complete homogeneous symmetric polynomials `h_n` and the elementary symmetric polynomials
`e_n` are related by the generating-function identity

`(∑ₙ hₙ tⁿ) · (∑ₙ (-1)ⁿ eₙ tⁿ) = 1`,

whose coefficient form is the convolution

`∑_{r + s = m} h_r · (-1)ˢ e_s = δ_{m0}`.

This is the Toeplitz-inverse identity behind the dual (transpose) Jacobi--Trudi formula: the
matrix `(h_{j - i})` and the matrix `((-1)^{j - i} e_{j - i})` are inverse to each other, so the
`s_μ` minor of the first is complementary to the `s_{μᵀ}` minor of the second.  Both matrices
are upper unitriangular, hence have determinant `1`, so the Schur-complement inversion is exact.

Determinantal formulas index `h` and `e` by integers, with `h_m = e_m = 0` for `m < 0`;
`TauCeti.hsymmInt` and `TauCeti.esymmInt` are these integer-indexed polynomials.

## Main results

* `TauCeti.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one`: the generating functions of `h` and
  signed `e` are inverse.
* `TauCeti.sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm`: the convolution
  `∑_{r + s = m} h_r · (-1)ˢ e_s = δ_{m0}`.
* `TauCeti.esymm_succ_eq_sum_hsymm`: the convolution solved for `e_{k+1}`, in terms of
  `h₁, …, h_{k+1}` and `e₀, …, e_k`.
* `TauCeti.sum_Icc_hsymmInt_mul_neg_one_pow_mul_esymmInt`: its integer-indexed form, summed
  over `[i, j]`.
* `TauCeti.hsymmToeplitz`, `TauCeti.esymmToeplitz`: the Toeplitz matrices `(h_{j - i})` and
  `((-1)^{j - i} e_{j - i})`.
* `TauCeti.hsymmToeplitz_mul_esymmToeplitz`: they are inverse to each other.
* `TauCeti.det_hsymmToeplitz`, `TauCeti.det_esymmToeplitz`: both matrices are upper
  unitriangular, so both have determinant `1`.
* `TauCeti.esymmToeplitz_apply_eq_neg_one_pow_mul`: the sign of an entry of the signed `e`
  Toeplitz matrix splits as a row factor times a column factor.
* `TauCeti.det_submatrix_esymmToeplitz`: consequently a minor of the signed `e` Toeplitz matrix is
  a product of signs times the corresponding minor of `TauCeti.esymmInt`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  (2.6'), (2.9), and (3.5).
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, §7.6.
-/

public section

open Finset

namespace TauCeti

/-- **The `h`--`e` generating functions are inverse**:
`(∑ₙ hₙ tⁿ) · (∑ₙ (-1)ⁿ eₙ tⁿ) = 1`. -/
theorem mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n => MvPolynomial.hsymm σ R n) *
        PowerSeries.mk (fun n => (-1 : MvPolynomial σ R) ^ n * MvPolynomial.esymm σ R n) = 1 := by
  rw [mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X]
  simpa only [MvPolynomial.aeval_X_left_apply] using
    mk_aeval_hsymm_mul_prod_one_sub_C_mul_X (R := R) (MvPolynomial.X : σ → MvPolynomial σ R)

/-- **The `h`--`e` convolution**: `∑_{r + s = m} hᵣ · (-1)ˢ eₛ = δ_{m0}`, the coefficient form
of `TauCeti.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one`. -/
theorem sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal m,
        MvPolynomial.hsymm σ R p.1 *
          ((-1 : MvPolynomial σ R) ^ p.2 * MvPolynomial.esymm σ R p.2) =
      if m = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff m)
    (mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one (σ := σ) R)
  simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one] using h

/-- The `h`--`e` convolution summed over `range (m + 1)` rather than over an antidiagonal. -/
theorem sum_range_hsymm_mul_neg_one_pow_mul_esymm {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1),
        MvPolynomial.hsymm σ R r *
          ((-1 : MvPolynomial σ R) ^ (m - r) * MvPolynomial.esymm σ R (m - r)) =
      if m = 0 then 1 else 0 := by
  rw [← sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (σ := σ) R m,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The convolution solved for the positive-degree complete symmetric element `h_k`. -/
theorem symmetricHsymm_eq_neg_sum {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    {k : ℕ} (hk : k ≠ 0) :
    symmetricHsymm σ R k =
      -∑ r ∈ range k, symmetricHsymm σ R r * ((-1) ^ (k - r) * symmetricEsymm σ R (k - r)) := by
  have h := sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := σ) R k
  simp only [sum_range_succ, hk, ↓reduceIte, Nat.sub_self, pow_zero, MvPolynomial.esymm_zero,
    mul_one] at h
  exact Subtype.ext (by simpa [eq_neg_iff_add_eq_zero, add_comm] using h)

/-- The `h`--`e` convolution of degree `k + 1` solved for `e_{k+1}`:
`e_{k+1} = -(-1)^{k+1} ∑_{r=0}^{k} h_{r+1} (-1)^{k-r} e_{k-r}`. -/
theorem esymm_succ_eq_sum_hsymm {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    (k : ℕ) :
    MvPolynomial.esymm σ R (k + 1) = -(-1) ^ (k + 1) * ∑ r ∈ Finset.range (k + 1),
      MvPolynomial.hsymm σ R (r + 1) * ((-1) ^ (k - r) * MvPolynomial.esymm σ R (k - r)) := by
  have h := sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := σ) R (k + 1)
  rw [Finset.sum_range_succ', ite_eq_right k.succ_ne_zero] at h
  simp only [Nat.add_sub_add_right, MvPolynomial.hsymm_zero, one_mul, Nat.sub_zero] at h
  linear_combination (-1 : MvPolynomial σ R) ^ (k + 1) * h -
    MvPolynomial.esymm σ R (k + 1) * neg_one_pow_mul_neg_one_pow (α := MvPolynomial σ R) (k + 1)

/-- **The integer-indexed `h`--`e` convolution**:
`∑_{k = i}^{j} h_{k - i} · (-1)^{j - k} e_{j - k} = δ_{ij}`, the sum being empty for `j < i`. -/
theorem sum_Icc_hsymmInt_mul_neg_one_pow_mul_esymmInt {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] {i j : ℕ} :
    ∑ k ∈ Finset.Icc i j,
        hsymmInt σ R ((k : ℤ) - i) *
          ((-1 : MvPolynomial σ R) ^ ((j : ℤ) - k).toNat *
            esymmInt σ R ((j : ℤ) - k)) = if i = j then 1 else 0 := by
  by_cases hij : i ≤ j
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hIcc : Finset.Icc i (i + d) = Finset.Ico i (i + d + 1) := by
      ext k
      simp
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have hlen : i + d + 1 - i = d + 1 := by omega
    rw [hlen]
    have hif : (if i = i + d then (1 : MvPolynomial σ R) else 0) = if d = 0 then 1 else 0 := by
      by_cases hd : d = 0 <;> simp [hd]
    rw [hif, ← sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := σ) R d]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r ≤ d := by
      have := Finset.mem_range.mp hr
      omega
    have h1 : (((i + r : ℕ) : ℤ) - (i : ℕ)) = (r : ℤ) := by omega
    have h2 : (((i + d : ℕ) : ℤ) - ((i + r : ℕ) : ℤ)) = (d : ℤ) - r := by omega
    have h3 : ((d : ℤ) - (r : ℤ)).toNat = d - r := by omega
    rw [h1, h2, h3, ← Nat.cast_sub hr', hsymmInt_natCast, esymmInt_natCast]
  · have hne : i ≠ j := by omega
    rw [Finset.Icc_eq_empty hij, Finset.sum_empty, ite_eq_right hne]

/-- The `h`--`e` summand vanishes when `k` lies outside the interval `[i, j]`: either
`k < i`, so `h_{k - i} = 0`, or `j < k`, so `e_{j - k} = 0`. -/
theorem hsymmInt_sub_mul_neg_one_pow_mul_esymmInt_sub_eq_zero {σ : Type*} [Fintype σ]
    [DecidableEq σ] (R : Type*) [CommRing R] {i j k : ℕ} (hk : k < i ∨ j < k) :
    hsymmInt σ R ((k : ℤ) - i) *
      ((-1 : MvPolynomial σ R) ^ ((j : ℤ) - k).toNat * esymmInt σ R ((j : ℤ) - k)) = 0 := by
  rcases hk with hki | hkj
  · have hneg : ((k : ℤ) - (i : ℤ)) < 0 := by omega
    rw [hsymmInt_of_neg hneg, zero_mul]
  · have hneg : (((j : ℕ) : ℤ) - (k : ℤ)) < 0 := by omega
    rw [esymmInt_of_neg hneg, mul_zero, mul_zero]

section ToeplitzSemiring

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]

/-- The **Toeplitz matrix of complete homogeneous symmetric polynomials**
`(h_{j - i})_{0 ≤ i, j < n}`, with negative indices read as `0`. -/
noncomputable def hsymmToeplitz (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial σ R) :=
  Matrix.of fun i j => hsymmInt σ R ((j : ℤ) - i)

@[simp]
theorem hsymmToeplitz_apply (n : ℕ) (i j : Fin n) :
    hsymmToeplitz σ R n i j = hsymmInt σ R ((j : ℤ) - i) := by
  simp [hsymmToeplitz]

end ToeplitzSemiring

section Toeplitz

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]

omit [DecidableEq σ] in
/-- The **signed Toeplitz matrix of elementary symmetric polynomials**
`((-1)^{j - i} e_{j - i})_{0 ≤ i, j < n}`, with negative indices read as `0`. -/
noncomputable def esymmToeplitz (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial σ R) :=
  Matrix.of fun i j =>
    (-1 : MvPolynomial σ R) ^ ((j : ℤ) - i).toNat * esymmInt σ R ((j : ℤ) - i)

omit [DecidableEq σ] in
@[simp]
theorem esymmToeplitz_apply (n : ℕ) (i j : Fin n) :
    esymmToeplitz σ R n i j =
      (-1 : MvPolynomial σ R) ^ ((j : ℤ) - i).toNat * esymmInt σ R ((j : ℤ) - i) := by
  simp [esymmToeplitz]

/-- The entry of `hsymmToeplitz * esymmToeplitz` at `(i, j)` is the convolution of `h` and the
signed `e` over `r + s = j - i`, which is `δ_{ij}`. -/
theorem hsymmToeplitz_mul_esymmToeplitz_apply (n : ℕ) (i j : Fin n) :
    (hsymmToeplitz σ R n * esymmToeplitz σ R n) i j = if i = j then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [hsymmToeplitz_apply, esymmToeplitz_apply]
  rw [Fin.sum_univ_eq_sum_range (f := fun k : ℕ =>
    hsymmInt σ R ((k : ℤ) - (i : ℕ)) *
      ((-1 : MvPolynomial σ R) ^ (((j : ℕ) : ℤ) - (k : ℤ)).toNat *
        esymmInt σ R (((j : ℕ) : ℤ) - (k : ℤ))))]
  have hsub : Finset.Icc (i : ℕ) (j : ℕ) ⊆ Finset.range n := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (lt_of_le_of_lt hk.2 j.isLt)
  rw [← Finset.sum_subset hsub ?_]
  · simpa only [Fin.ext_iff] using sum_Icc_hsymmInt_mul_neg_one_pow_mul_esymmInt (σ := σ) R
  · intro k _ hki
    rw [Finset.mem_Icc] at hki
    simp only [not_and_or, not_le] at hki
    exact hsymmInt_sub_mul_neg_one_pow_mul_esymmInt_sub_eq_zero (σ := σ) R hki

/-- **The Toeplitz matrices of `h` and signed `e` are inverse**:
`(h_{j - i}) · ((-1)^{j - i} e_{j - i}) = 1`.  This is the matrix form of the `h`--`e`
convolution `TauCeti.sum_Icc_hsymmInt_mul_neg_one_pow_mul_esymmInt`, and the input to Jacobi's
complementary-minor identity in the dual (transpose) Jacobi--Trudi formula. -/
theorem hsymmToeplitz_mul_esymmToeplitz (n : ℕ) :
    hsymmToeplitz σ R n * esymmToeplitz σ R n = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [hsymmToeplitz_mul_esymmToeplitz_apply, Matrix.one_apply]

/-- The Toeplitz matrix `(h_{j - i})` is upper unitriangular, so its determinant is `1`. -/
@[simp]
theorem det_hsymmToeplitz (n : ℕ) : (hsymmToeplitz σ R n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := hsymmToeplitz σ R n) ?_]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp [hsymmToeplitz_apply]
  · intro i j hij
    have h : ((j : ℤ) - i) < 0 := by
      have : (j : ℤ) < (i : ℤ) := by exact_mod_cast hij
      linarith
    rw [hsymmToeplitz_apply, hsymmInt_of_neg h]

omit [DecidableEq σ] in
/-- The signed Toeplitz matrix `((-1)^{j - i} e_{j - i})` is upper unitriangular, so its
determinant is `1`. -/
@[simp]
theorem det_esymmToeplitz (n : ℕ) : (esymmToeplitz σ R n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := esymmToeplitz σ R n) ?_]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp [esymmToeplitz_apply]
  · intro i j hij
    have h : ((j : ℤ) - i) < 0 := by
      have : (j : ℤ) < (i : ℤ) := by exact_mod_cast hij
      linarith
    rw [esymmToeplitz_apply, esymmInt_of_neg h, mul_zero]

omit [DecidableEq σ] in
/-- The sign carried by an entry of the signed elementary Toeplitz matrix splits as a factor
depending only on the row and a factor depending only on the column. Below the diagonal the
entry vanishes, so the two sides agree there as well. -/
theorem esymmToeplitz_apply_eq_neg_one_pow_mul (N : ℕ) (i j : Fin N) :
    esymmToeplitz σ R N i j =
      (-1 : MvPolynomial σ R) ^ (i : ℕ) *
        ((-1 : MvPolynomial σ R) ^ (j : ℕ) * esymmInt σ R ((j : ℤ) - i)) := by
  rw [esymmToeplitz_apply]
  rcases le_or_gt (i : ℕ) (j : ℕ) with hij | hij
  · have htoNat : ((j : ℤ) - i).toNat = (j : ℕ) - (i : ℕ) := by omega
    have hsum : (i : ℕ) + (j : ℕ) = ((j : ℕ) - (i : ℕ)) + 2 * (i : ℕ) := by omega
    have hpow : (-1 : MvPolynomial σ R) ^ ((j : ℕ) - (i : ℕ)) =
        (-1 : MvPolynomial σ R) ^ (i : ℕ) * (-1 : MvPolynomial σ R) ^ (j : ℕ) := by
      rw [← pow_add, hsum, pow_add, pow_mul]
      simp
    rw [htoNat, hpow, mul_assoc]
  · have hneg : ((j : ℤ) - i) < 0 := by omega
    rw [esymmInt_of_neg hneg, mul_zero, mul_zero, mul_zero]

omit [DecidableEq σ] in
/-- A minor of the signed elementary Toeplitz matrix is a product of signs, one per row and one
per column, times the corresponding minor of the integer-indexed elementary symmetric
polynomials. -/
theorem det_submatrix_esymmToeplitz {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ)
    (f g : ι → Fin N) :
    ((esymmToeplitz σ R N).submatrix f g).det =
      (∏ i, (-1 : MvPolynomial σ R) ^ ((f i : ℕ))) *
        (Matrix.of fun i j : ι => esymmInt σ R ((g j : ℤ) - f i)).det *
          ∏ j, (-1 : MvPolynomial σ R) ^ ((g j : ℕ)) := by
  -- The entries are indexed by the row offset `-f i` plus the column offset `g j`, so the
  -- shared offset-sign calculation peels off one sign per row and one per column.
  have h := det_neg_one_pow_toNat_mul (esymmInt σ R) (fun _ hr ↦ esymmInt_of_neg hr)
    (fun i ↦ -((f i : ℕ) : ℤ)) (fun j ↦ ((g j : ℕ) : ℤ))
  simp only [neg_add_eq_sub, Int.natAbs_neg, Int.natAbs_natCast] at h
  rw [mul_right_comm, ← h]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ esymmToeplitz_apply σ R N (f i) (g j))

end Toeplitz

end TauCeti
