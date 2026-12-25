/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The determinant of the Taylor matrix

Let `M_N` be the integral Taylor matrix, the matrix of the finite Taylor map
`ι_{ℤ,N} : ℤ[q]/(P_{N-1}) → TaylorProduct ℤ ⧸ P_{ℤ,N}` in the digit and jet bases
(`TauCeti.CycloCompletion.taylorMatrix`), and let `δ_N = |det M_N|`
(`TauCeti.CycloCompletion.taylorAbsDet`). This file computes `δ_N` as a product of explicit
positive integers:

`δ_N = ∏_{1 ≤ n < N} D_1(n) D_2(n)`, where `D_1(n) = ∏_{m ∣ n} D_{m,n/m} ^ φ(m)`,

`D_{m,l} = m ^ (2 l - 1) (l - 1)!` is the leading Taylor factor
(`TauCeti.leadingTaylorFactor`), and `D_2(n)` is the absolute determinant of the remainder matrix
of the simultaneous remainder map `E_n` (`TauCeti.natAbs_det_simultaneousRemainderMatrix`). So
`δ_1 = 1`, `δ_2 = 1`, `δ_3 = 4`, `δ_4 = 216`. The product stops below `N`: precision `N` means
reduction modulo `P_{N-1}`, which keeps the digits of weight `n < N`.

For `n ≥ 1` and a commutative ring `R`, the *graded comparison matrix* of weight `n` is the
coefficient matrix of the graded comparison
`R[q]/(q ^ n - 1) → ∏_{m ∣ n} A_m(R)`, `[g] ↦ (D_{m,n/m} g(z_m))_{m ∣ n}`, which is the graded
Taylor map read through the graded equivalences
(`TauCeti.CycloCompletion.gradedEquiv_gradedIota_factorialGradedEquiv`). Its columns are the
powers `q ^ k`, `k < n`, and its rows the pairs `(m, j)` of a positive divisor `m` of `n` and
`j < φ(m)`, as for the remainder matrix. It is the remainder matrix with the rows of the block `m`
multiplied by `D_{m,n/m}`, so its determinant is `D_1(n)` times that of the remainder matrix. This
description of the matrix makes sense over any ring. For `n = 0` it is the empty matrix, with
determinant `1`, which does not represent a map on `R[q]/(q ^ 0 - 1) = R[q]`.

The proof of the product formula: give the row `(m, k, j)` of `M_N` the weight `m (k + 1)` and the
column `(n, i)` the weight `n + 1`. The entries of `M_N` whose row has smaller weight than their
column vanish (`TauCeti.CycloCompletion.taylorMatrix_eq_zero_of_weight_le`), and the entries
whose row and column have the same weight `n + 1` are the leading Taylor coefficients: the entry in
row `(m, k, j)` and column `(n, i)` is `D_{m,(n+1)/m}` times the coefficient of `q ^ j` in
`q ^ i mod Φ_m`. Matching the rows of weight `n + 1` with the rows `(m, j)` of the graded
comparison matrix of weight `n + 1`, and the columns `(n, i)` with its columns `q ^ i`, turns `M_N`
into a block lower triangular matrix whose diagonal blocks are the graded comparison matrices of the
weights `1, …, N - 1`. The proof works with its transpose, which is block upper triangular with the
transposes of these matrices as diagonal blocks.

## Main definitions

* `TauCeti.CycloCompletion.gradedComparisonMatrix R n`: the graded comparison matrix of weight
  `n`, over any ring.

## Main results

* `TauCeti.CycloCompletion.gradedComparisonMatrix_apply_eq_mul`,
  `TauCeti.CycloCompletion.gradedComparisonMatrix_apply`: its rows are multiples of those of the
  remainder matrix, and its entries.
* `TauCeti.CycloCompletion.det_gradedComparisonMatrix`,
  `TauCeti.CycloCompletion.natAbs_det_gradedComparisonMatrix`: its determinant is `D_1(n)` times
  that of the remainder matrix, so over `ℤ` its absolute determinant is `D_1(n) D_2(n)`.
* `TauCeti.CycloCompletion.prod_leadingTaylorFactor_pow_totient_pos`,
  `TauCeti.CycloCompletion.natAbs_det_gradedComparisonMatrix_pos`: `D_1(n)` and `D_1(n) D_2(n)` are
  positive.
* `TauCeti.CycloCompletion.taylorMatrix_apply_of_weight_eq`: the entries of the diagonal blocks of
  the Taylor matrix are those of the graded comparison matrices.
* `TauCeti.CycloCompletion.taylorAbsDet_eq_prod_natAbs_det_gradedComparisonMatrix`,
  `TauCeti.CycloCompletion.taylorAbsDet_eq_prod`: the product formula
  `δ_N = ∏_{1 ≤ n < N} D_1(n) D_2(n)`, and
  `TauCeti.CycloCompletion.taylorAbsDet_succ`: `δ_{N+1} = δ_N D_1(N) D_2(N)`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, Proposition 5.1, (311)–(315), pp. 61–62.
-/

public section

open Polynomial

open scoped Matrix Nat

namespace TauCeti.CycloCompletion

open PolyFamilyLimit TaylorProduct

/-! ### The graded comparison matrix -/

section Ring

variable (R : Type*) [Ring R]

/-- **The graded comparison matrix** of weight `n`, over any ring: the remainder matrix of `E_n`
with the row `(m, j)` multiplied by `D_{m,n/m}`. Its rows are labelled, as those of the remainder
matrix, by the pairs `(m, j)` of a positive divisor `m` of `n` and `j < φ(m)`, in increasing `m` and
then increasing `j` (`Polynomial.listRemainderLabels Nat.totient n.divisors.sort`).

For `n ≥ 1` and commutative `R` it is the coefficient matrix of the graded comparison
`R[q]/(q ^ n - 1) → ∏_{m ∣ n} A_m(R)`, `[g] ↦ (D_{m,n/m} g(z_m))_{m ∣ n}`: the column `k` holds the
reduced coordinates of the image `(D_{m,n/m} z_m ^ k)_{m ∣ n}` of `q ^ k`, for `k < n`. For `n = 0`
it is the empty matrix. -/
noncomputable def gradedComparisonMatrix (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun r : Fin n ↦
    let m := ((listRemainderLabels Nat.totient n.divisors.sort)[(r : ℕ)]'(by
      rw [length_listRemainderLabels_totient_sort_divisors]; exact r.isLt)).1
    (leadingTaylorFactor m (n / m) : R)) * simultaneousRemainderMatrix R n

variable {R}

/-- The row `(m, j)` of the graded comparison matrix of weight `n` is `D_{m,n/m}` times the row
`(m, j)` of the remainder matrix of `E_n`. -/
theorem gradedComparisonMatrix_apply_eq_mul {n : ℕ} {r : Fin n} {m j : ℕ}
    (h : (listRemainderLabels Nat.totient n.divisors.sort)[(r : ℕ)]? = some (m, j)) (k : Fin n) :
    gradedComparisonMatrix R n r k =
      (leadingTaylorFactor m (n / m) : R) * simultaneousRemainderMatrix R n r k := by
  obtain ⟨_, h'⟩ := List.getElem?_eq_some_iff.1 h
  rw [gradedComparisonMatrix, Matrix.diagonal_mul]
  simp only [h']

/-- The row `(m, j)` of the graded comparison matrix of weight `n` holds the coefficients of
`q ^ j` in the remainders modulo `Φ_m`, multiplied by `D_{m,n/m}`. -/
theorem gradedComparisonMatrix_apply {n : ℕ} {r : Fin n} {m j : ℕ}
    (h : (listRemainderLabels Nat.totient n.divisors.sort)[(r : ℕ)]? = some (m, j)) (k : Fin n) :
    gradedComparisonMatrix R n r k =
      (leadingTaylorFactor m (n / m) : R) * (X ^ (k : ℕ) %ₘ cyclotomic m R).coeff j := by
  rw [gradedComparisonMatrix_apply_eq_mul h, simultaneousRemainderMatrix_apply h]

end Ring

variable {R : Type*} [CommRing R]

/-- **The determinant of the graded comparison matrix** of weight `n` is `D_1(n)` times that of the
remainder matrix of `E_n`, where `D_1(n) = ∏_{m ∣ n} D_{m,n/m} ^ φ(m)`, over every commutative
ring. -/
theorem det_gradedComparisonMatrix (n : ℕ) :
    (gradedComparisonMatrix R n).det =
      (∏ m ∈ n.divisors, (leadingTaylorFactor m (n / m) : R) ^ φ m) *
        (simultaneousRemainderMatrix R n).det := by
  rw [gradedComparisonMatrix, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  rw [← Fintype.prod_equiv (finCongr (length_listRemainderLabels_totient_sort_divisors n))
      (fun r ↦ (fun p : ℕ × ℕ ↦ (leadingTaylorFactor p.1 (n / p.1) : R))
        (listRemainderLabels Nat.totient n.divisors.sort)[(r : ℕ)]) _ (fun _ ↦ rfl),
    Fin.prod_univ_fun_getElem _ (fun p : ℕ × ℕ ↦ (leadingTaylorFactor p.1 (n / p.1) : R)),
    prod_map_listRemainderLabels (fun m ↦ (leadingTaylorFactor m (n / m) : R)),
    ← List.prod_toFinset _ (Finset.sort_nodup n.divisors (· ≤ ·)), Finset.sort_toFinset]

/-- **The absolute determinant of the graded comparison matrix** of weight `n` over `ℤ` is
`D_1(n) D_2(n)`, where `D_1(n) = ∏_{m ∣ n} D_{m,n/m} ^ φ(m)` and `D_2(n)` is the absolute
determinant of the remainder matrix of `E_n`. -/
theorem natAbs_det_gradedComparisonMatrix (n : ℕ) :
    (gradedComparisonMatrix ℤ n).det.natAbs =
      (∏ m ∈ n.divisors, leadingTaylorFactor m (n / m) ^ φ m) *
        (simultaneousRemainderMatrix ℤ n).det.natAbs := by
  rw [det_gradedComparisonMatrix, Int.natAbs_mul, Int.natAbs_prod]
  simp

/-- **The first determinant factor `D_1(n) = ∏_{m ∣ n} D_{m,n/m} ^ φ(m)` is positive.** -/
theorem prod_leadingTaylorFactor_pow_totient_pos (n : ℕ) :
    0 < ∏ m ∈ n.divisors, leadingTaylorFactor m (n / m) ^ φ m :=
  Finset.prod_pos fun _ hm ↦ pow_pos (leadingTaylorFactor_pos (Nat.pos_of_mem_divisors hm) _) _

/-- The absolute determinant of the graded comparison matrix over `ℤ` is positive. -/
theorem natAbs_det_gradedComparisonMatrix_pos (n : ℕ) :
    0 < (gradedComparisonMatrix ℤ n).det.natAbs := by
  rw [natAbs_det_gradedComparisonMatrix]
  exact Nat.mul_pos (prod_leadingTaylorFactor_pow_totient_pos n)
    natAbs_det_simultaneousRemainderMatrix_pos

/-! ### The diagonal blocks of the Taylor matrix -/

/-- **The diagonal blocks of the Taylor matrix.** The entry of `M_N` in row `(m, k, j)` and column
`(n, i)` is `D_{m,(n+1)/m}` times the coefficient of `q ^ j` in `q ^ i mod Φ_m`, when the row and
the column have the same weight `m (k + 1) = n + 1`. These are the entries of the graded
comparison matrix of weight `n + 1`. -/
theorem taylorMatrix_apply_of_weight_eq {N : ℕ} {r : jetIndex N}
    {c : Σ n : Fin (N - 1), Fin (n + 1)} (h : (r.val.1 : ℕ) * (r.val.2.1 + 1) = c.1 + 1) :
    taylorMatrix R N r c = (leadingTaylorFactor r.val.1 ((c.1 + 1) / r.val.1) : R) *
      (X ^ (c.2 : ℕ) %ₘ cyclotomic r.val.1 R).coeff r.val.2.2 := by
  obtain ⟨hm, hk⟩ := (Nat.mul_add_one_eq_iff (Nat.succ_ne_zero _)).1 h
  have hc := weightCoeff_iota_fromPoly_factorialPoly_mul (R := R) (N := c.1 + 1)
    (X ^ (c.2 : ℕ)) ⟨r.val.1, hm⟩
  rw [weightCoeff_apply, Nat.add_sub_cancel, ← hk, mul_comm] at hc
  rw [taylorMatrix_apply, coord_eq_coeff_modByMonic (g := C (leadingTaylorFactor r.val.1
      ((c.1 + 1) / r.val.1) : R) * X ^ (c.2 : ℕ)) (by rw [hc]; simp),
    ← smul_eq_C_mul, smul_modByMonic]
  simp

/-! ### The weight-preserving matching of columns and rows -/

/-- For every column `(n, i)` of the Taylor matrix there is a row `(m, k, j)` of weight `n + 1`
such that `(m, j)` is the `i`th row label of the remainder matrix of `E_{n+1}`. -/
private theorem exists_jetIndex_of_digit {N : ℕ} (c : Σ n : Fin (N - 1), Fin (n + 1)) :
    ∃ r : jetIndex N, (r.val.1 : ℕ) * (r.val.2.1 + 1) = c.1 + 1 ∧
      (listRemainderLabels Nat.totient (c.1 + 1 : ℕ).divisors.sort)[(c.2 : ℕ)]? =
        some ((r.val.1 : ℕ), r.val.2.2) := by
  obtain ⟨m, j, h, hmn, hm, hj⟩ := exists_getElem?_listRemainderLabels_totient_sort_divisors c.2
  have hw := (Nat.mul_add_one_eq_iff (Nat.succ_ne_zero _)).2 ⟨hmn, rfl⟩
  exact ⟨⟨(⟨m, hm⟩, _, j), mem_jetIndex.2 ⟨hw.trans_lt (by omega), hj⟩⟩, hw, h⟩

/-- The row of the Taylor matrix matched with the column `(n, i)`. -/
private noncomputable def jetOfDigit {N : ℕ} (c : Σ n : Fin (N - 1), Fin (n + 1)) : jetIndex N :=
  (exists_jetIndex_of_digit c).choose

/-- The row matched with the column `(n, i)` has weight `n + 1`. -/
private theorem weight_jetOfDigit {N : ℕ} (c : Σ n : Fin (N - 1), Fin (n + 1)) :
    ((jetOfDigit c).val.1 : ℕ) * ((jetOfDigit c).val.2.1 + 1) = c.1 + 1 :=
  (exists_jetIndex_of_digit c).choose_spec.1

/-- The row `(m, k, j)` matched with the column `(n, i)` has as `(m, j)` the `i`th row label of the
remainder matrix of `E_{n+1}`. -/
private theorem getElem?_labels_eq {N : ℕ} (c : Σ n : Fin (N - 1), Fin (n + 1)) :
    (listRemainderLabels Nat.totient (c.1 + 1 : ℕ).divisors.sort)[(c.2 : ℕ)]? =
      some (((jetOfDigit c).val.1 : ℕ), (jetOfDigit c).val.2.2) :=
  (exists_jetIndex_of_digit c).choose_spec.2

private theorem jetOfDigit_injective (N : ℕ) :
    Function.Injective (jetOfDigit (N := N)) := by
  rintro ⟨n, i⟩ ⟨n', i'⟩ h
  have hn : n = n' := Fin.ext <| Nat.succ_injective <| by
    have := weight_jetOfDigit ⟨n, i⟩
    rw [h, weight_jetOfDigit] at this
    exact this.symm
  subst hn
  have hl := getElem?_labels_eq ⟨n, i⟩
  rw [h, ← getElem?_labels_eq ⟨n, i'⟩, List.Nodup.getElem?_inj
    (by rw [length_listRemainderLabels_totient_sort_divisors]; exact i.isLt)
    (nodup_listRemainderLabels _ (Finset.sort_nodup _ (· ≤ ·)))] at hl
  obtain rfl : i = i' := Fin.ext hl
  rfl

/-- A matching of the columns with the rows of the Taylor matrix that preserves the weights. -/
private noncomputable def digitJetEquiv (N : ℕ) : (Σ n : Fin (N - 1), Fin (n + 1)) ≃ jetIndex N :=
  .ofBijective jetOfDigit <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨jetOfDigit_injective N, Fintype.card_congr (nonempty_sigma_equiv_jetIndex N).some⟩

private theorem digitJetEquiv_apply {N : ℕ} (c : Σ n : Fin (N - 1), Fin (n + 1)) :
    digitJetEquiv N c = jetOfDigit c :=
  rfl

/-- The diagonal block of weight `n + 1` of the transpose of the reindexed Taylor matrix is the
transpose of the graded comparison matrix of weight `n + 1`. -/
private theorem submatrix_toSquareBlock_eq {N : ℕ} (n : Fin (N - 1)) :
    (((taylorMatrix ℤ N).submatrix (digitJetEquiv N) id)ᵀ.toSquareBlock Sigma.fst n).submatrix
      (Equiv.sigmaSubtype n).symm (Equiv.sigmaSubtype n).symm =
      (gradedComparisonMatrix ℤ (n + 1))ᵀ := by
  have he (j : Fin (n + 1)) :
      ((Equiv.sigmaSubtype (β := fun n : Fin (N - 1) ↦ Fin (n + 1)) n).symm j).val = ⟨n, j⟩ :=
    rfl
  ext i i'
  rw [Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.toBlock_apply,
    Matrix.transpose_apply, Matrix.submatrix_apply, he, he, digitJetEquiv_apply, id,
    Matrix.transpose_apply]
  exact (taylorMatrix_apply_of_weight_eq (R := ℤ) (c := ⟨n, i⟩)
    (weight_jetOfDigit ⟨n, i'⟩)).trans
      (gradedComparisonMatrix_apply (getElem?_labels_eq ⟨n, i'⟩) i).symm

/-! ### The product formula -/

/-- **The product formula for `δ_N`.** The absolute determinant of the Taylor matrix at precision
`N` is the product of the absolute determinants of the graded comparison matrices of the weights
`1 ≤ n < N`. -/
theorem taylorAbsDet_eq_prod_natAbs_det_gradedComparisonMatrix (N : ℕ) :
    taylorAbsDet N = ∏ n ∈ Finset.Ico 1 N, (gradedComparisonMatrix ℤ n).det.natAbs := by
  -- Matching rows with columns by weight, the Taylor matrix becomes block lower triangular.
  have hA : ((taylorMatrix ℤ N).submatrix (digitJetEquiv N) id)ᵀ.BlockTriangular Sigma.fst :=
    fun c c' h ↦ taylorMatrix_eq_zero_of_weight_le <| by
      rw [digitJetEquiv_apply, weight_jetOfDigit]
      exact h
  calc taylorAbsDet N
      = (((taylorMatrix ℤ N).submatrix (digitJetEquiv N) id)ᵀ).det.natAbs := by
        rw [taylorAbsDet_eq (digitJetEquiv N), Matrix.det_transpose,
          ← Matrix.det_submatrix_equiv_self (digitJetEquiv N), Matrix.submatrix_submatrix,
          Function.id_comp, Equiv.symm_comp_self]
    _ = ∏ n : Fin (N - 1), (gradedComparisonMatrix ℤ (n + 1)).det.natAbs := by
        rw [hA.det_fintype, Int.natAbs_prod]
        refine Finset.prod_congr rfl fun n _ ↦ ?_
        rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype n).symm,
          submatrix_toSquareBlock_eq, Matrix.det_transpose]
    _ = ∏ n ∈ Finset.Ico 1 N, (gradedComparisonMatrix ℤ n).det.natAbs := by
        rw [Finset.prod_Ico_eq_prod_range, Finset.prod_range]
        exact Fintype.prod_congr _ _ fun n ↦ by rw [add_comm]

/-- **The product formula `δ_N = ∏_{1 ≤ n < N} D_1(n) D_2(n)`.** The absolute determinant of the
Taylor matrix at precision `N` is the product over `1 ≤ n < N` of
`D_1(n) = ∏_{m ∣ n} D_{m,n/m} ^ φ(m)` and of the absolute determinant `D_2(n)` of the remainder
matrix of `E_n`. -/
theorem taylorAbsDet_eq_prod (N : ℕ) :
    taylorAbsDet N = ∏ n ∈ Finset.Ico 1 N,
      (∏ m ∈ n.divisors, leadingTaylorFactor m (n / m) ^ φ m) *
        (simultaneousRemainderMatrix ℤ n).det.natAbs := by
  simp_rw [taylorAbsDet_eq_prod_natAbs_det_gradedComparisonMatrix,
    natAbs_det_gradedComparisonMatrix]

/-- **The product formula, explicitly.** With `D_2(n)` expressed through the resultants of
cyclotomic polynomials, `δ_N` is the product over `1 ≤ n < N` of
`∏_{m ∣ n} D_{m,n/m} ^ φ(m)` and of `∏_{d < e} cycloAdjIndex e d ^ φ(gcd(e, d))` over the pairs of
positive divisors of `n`. -/
theorem taylorAbsDet_eq_prod_cycloAdjIndex (N : ℕ) :
    taylorAbsDet N = ∏ n ∈ Finset.Ico 1 N,
      (∏ m ∈ n.divisors, leadingTaylorFactor m (n / m) ^ φ m) *
        ∏ d ∈ n.divisors, ∏ e ∈ n.divisors with d < e, cycloAdjIndex e d ^ (e.gcd d).totient := by
  simp_rw [taylorAbsDet_eq_prod, natAbs_det_simultaneousRemainderMatrix]

/-- **The recursion** `δ_{N+1} = δ_N D_1(N) D_2(N)`: raising the precision from `N` to `N + 1` adds
the digits and the jets of weight `N`. At `N = 0` all three factors are `1`. -/
theorem taylorAbsDet_succ (N : ℕ) :
    taylorAbsDet (N + 1) = taylorAbsDet N * (gradedComparisonMatrix ℤ N).det.natAbs := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [taylorAbsDet_eq_prod_natAbs_det_gradedComparisonMatrix]
  rw [taylorAbsDet_eq_prod_natAbs_det_gradedComparisonMatrix,
    taylorAbsDet_eq_prod_natAbs_det_gradedComparisonMatrix, Finset.prod_Ico_succ_top hN]

end TauCeti.CycloCompletion
