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

The *graded comparison matrix* of weight `n` is the coefficient matrix of the graded comparison
`R[q]/(q ^ n - 1) → ∏_{m ∣ n} A_m(R)`, `[g] ↦ (D_{m,n/m} g(z_m))_{m ∣ n}`, which is the graded
Taylor map read through the graded equivalences
(`TauCeti.CycloCompletion.gradedEquiv_gradedIota_factorialGradedEquiv`). Its columns are the
powers `q ^ k`, `k < n`, and its rows the pairs `(m, j)` of a positive divisor `m` of `n` and
`j < φ(m)`, as for the remainder matrix. It is the remainder matrix with the rows of the block `m`
multiplied by `D_{m,n/m}`, so its determinant is `D_1(n)` times that of the remainder matrix.

The proof of the product formula: give the row `(m, k, j)` of `M_N` the weight `m (k + 1)` and the
column `(n, i)` the weight `n + 1`. The entries of `M_N` whose row has smaller weight than their
column vanish (`TauCeti.CycloCompletion.taylorMatrix_eq_zero_of_weight_le`), and the entries
whose row and column have the same weight `n + 1` are the leading Taylor coefficients: the entry in
row `(m, k, j)` and column `(n, i)` is `D_{m,(n+1)/m}` times the coefficient of `q ^ j` in
`q ^ i mod Φ_m`. Matching the rows of weight `n + 1` with the rows `(m, j)` of the graded
comparison matrix of weight `n + 1`, and the columns `(n, i)` with its columns `q ^ i`, turns `M_N`
into a block triangular matrix whose diagonal blocks are the transposes of the graded comparison
matrices of the weights `1, …, N - 1`.

## Main definitions

* `TauCeti.CycloCompletion.gradedComparisonMatrix R n`: the graded comparison matrix of weight
  `n`, over any ring.

## Main results

* `TauCeti.CycloCompletion.gradedComparisonMatrix_apply`: its entries.
* `TauCeti.CycloCompletion.det_gradedComparisonMatrix`,
  `TauCeti.CycloCompletion.natAbs_det_gradedComparisonMatrix`: its determinant is `D_1(n)` times
  that of the remainder matrix, so over `ℤ` its absolute determinant is `D_1(n) D_2(n)`.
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

/-! ### The labels of the rows of the remainder matrix -/

/-- The labels `(m, j)` of the rows of the remainder matrix of `E_n`. -/
private abbrev labels (n : ℕ) : List (ℕ × ℕ) :=
  listRemainderLabels Nat.totient n.divisors.sort

private theorem length_labels (n : ℕ) : (labels n).length = n := by
  rw [length_listRemainderLabels, Nat.sum_map_totient_sort_divisors]

private theorem lt_length_labels {n : ℕ} (i : Fin n) : (i : ℕ) < (labels n).length := by
  rw [length_labels]
  exact i.isLt

/-- The label `(m, j)` of a row of the remainder matrix of `E_n` has `m ∣ n`, `0 < m` and
`j < φ(m)`. -/
private theorem getElem_labels_mem {n : ℕ} (i : Fin n) :
    (labels n)[(i : ℕ)]'(lt_length_labels i) ∈
      {p : ℕ × ℕ | p.1 ∣ n ∧ 0 < p.1 ∧ p.2 < φ p.1} := by
  have h := List.getElem_mem (lt_length_labels i)
  generalize (labels n)[(i : ℕ)]'(lt_length_labels i) = p at h
  obtain ⟨m, j⟩ := p
  obtain ⟨hm, hj⟩ := mem_listRemainderLabels.1 h
  obtain ⟨hmn, hn⟩ := Nat.mem_divisors.1 (Finset.mem_sort _ |>.1 hm)
  exact ⟨hmn, Nat.pos_of_dvd_of_pos hmn (Nat.pos_of_ne_zero hn), hj⟩

/-! ### The graded comparison matrix -/

section Ring

variable (R : Type*) [Ring R]

/-- **The graded comparison matrix** of weight `n`, over any ring: the coefficient matrix of the
graded comparison `R[q]/(q ^ n - 1) → ∏_{m ∣ n} A_m(R)`, `[g] ↦ (D_{m,n/m} g(z_m))_{m ∣ n}`. Its
column `k` holds the reduced coordinates of the image `(D_{m,n/m} z_m ^ k)_{m ∣ n}` of `q ^ k`, for
`k < n`. Its rows are labelled, as those of the remainder matrix of `E_n`, by the pairs `(m, j)` of
a positive divisor `m` of `n` and `j < φ(m)`, in increasing `m` and then increasing `j`
(`Polynomial.listRemainderLabels Nat.totient n.divisors.sort`). So the row `(m, j)` is `D_{m,n/m}`
times the row `(m, j)` of the remainder matrix. -/
noncomputable def gradedComparisonMatrix (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun r : Fin n ↦ (leadingTaylorFactor ((labels n)[(r : ℕ)]'(lt_length_labels r)).1
    (n / ((labels n)[(r : ℕ)]'(lt_length_labels r)).1) : R)) *
      simultaneousRemainderMatrix R n

variable {R}

/-- The row `(m, j)` of the graded comparison matrix of weight `n` holds the coefficients of
`q ^ j` in the remainders modulo `Φ_m`, multiplied by `D_{m,n/m}`. -/
theorem gradedComparisonMatrix_apply {n : ℕ} {r : Fin n} {m j : ℕ}
    (h : (listRemainderLabels Nat.totient n.divisors.sort)[(r : ℕ)]? = some (m, j)) (k : Fin n) :
    gradedComparisonMatrix R n r k =
      (leadingTaylorFactor m (n / m) : R) * (X ^ (k : ℕ) %ₘ cyclotomic m R).coeff j := by
  obtain ⟨_, h'⟩ := List.getElem?_eq_some_iff.1 h
  rw [gradedComparisonMatrix, Matrix.diagonal_mul, simultaneousRemainderMatrix_apply h]
  simp only [h']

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
  rw [← Fintype.prod_equiv (finCongr (length_labels n)) (fun r : Fin (labels n).length ↦
      (leadingTaylorFactor (labels n)[(r : ℕ)].1 (n / (labels n)[(r : ℕ)].1) : R)) _
      (fun _ ↦ rfl), Fin.prod_univ_fun_getElem (labels n)
      (fun p ↦ (leadingTaylorFactor p.1 (n / p.1) : R)),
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

/-- The absolute determinant of the graded comparison matrix over `ℤ` is positive. -/
theorem natAbs_det_gradedComparisonMatrix_pos (n : ℕ) :
    0 < (gradedComparisonMatrix ℤ n).det.natAbs := by
  rw [natAbs_det_gradedComparisonMatrix]
  exact Nat.mul_pos (Finset.prod_pos fun m hm ↦
    pow_pos (leadingTaylorFactor_pos (Nat.pos_of_mem_divisors hm) _) _)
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
  have hk : ((c.1 : ℕ) + 1) / r.val.1 - 1 = r.val.2.1 := by
    rw [← h, Nat.mul_div_cancel_left _ r.val.1.pos, Nat.add_sub_cancel]
  have hc := weightCoeff_iota_fromPoly_factorialPoly_mul (R := R) (N := c.1 + 1)
    (X ^ (c.2 : ℕ)) ⟨r.val.1, Dvd.intro _ h⟩
  rw [weightCoeff_apply, Nat.add_sub_cancel, hk, mul_comm] at hc
  rw [taylorMatrix_apply, coord_eq_coeff_modByMonic (g := C (leadingTaylorFactor r.val.1
      ((c.1 + 1) / r.val.1) : R) * X ^ (c.2 : ℕ)) (by rw [hc]; simp),
    ← smul_eq_C_mul, smul_modByMonic]
  simp

/-! ### The weight-preserving matching of columns and rows -/

/-- The jet index matched with the column `(n, i)` of the Taylor matrix: if `(m, j)` is the `i`th
row label of the remainder matrix of `E_{n+1}`, it is `(m, (n + 1) / m - 1, j)`, of weight
`n + 1`. -/
private noncomputable def jetOfDigit {N : ℕ} (c : Σ n : Fin (N - 1), Fin (n + 1)) : jetIndex N :=
  ⟨(((labels (c.1 + 1))[(c.2 : ℕ)]'(lt_length_labels c.2)).1.toPNat',
    (c.1 + 1) / ((labels (c.1 + 1))[(c.2 : ℕ)]'(lt_length_labels c.2)).1 - 1,
    ((labels (c.1 + 1))[(c.2 : ℕ)]'(lt_length_labels c.2)).2), by
    obtain ⟨hmn, hm, hj⟩ := getElem_labels_mem c.2
    refine mem_jetIndex.2 ?_
    dsimp only
    rw [PNat.toPNat'_coe hm, Nat.sub_add_cancel
      (Nat.div_pos (Nat.le_of_dvd (Nat.add_one_pos _) hmn) hm), Nat.mul_div_cancel' hmn]
    exact ⟨by omega, hj⟩⟩

/-- The row label of the jet index matched with the column `(n, i)` is the `i`th row label of the
remainder matrix of `E_{n+1}`. -/
private theorem getElem_labels_eq {N : ℕ} (c : Σ n : Fin (N - 1), Fin (n + 1)) :
    (labels (c.1 + 1))[(c.2 : ℕ)]'(lt_length_labels c.2) =
      (((jetOfDigit c).val.1 : ℕ), (jetOfDigit c).val.2.2) := by
  simp only [jetOfDigit, PNat.toPNat'_coe (getElem_labels_mem c.2).2.1]

/-- The jet index matched with the column `(n, i)` has weight `n + 1`. -/
private theorem weight_jetOfDigit {N : ℕ} (c : Σ n : Fin (N - 1), Fin (n + 1)) :
    ((jetOfDigit c).val.1 : ℕ) * ((jetOfDigit c).val.2.1 + 1) = c.1 + 1 := by
  obtain ⟨hmn, hm, -⟩ := getElem_labels_mem c.2
  simp only [jetOfDigit, PNat.toPNat'_coe hm]
  rw [Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (Nat.add_one_pos _) hmn) hm),
    Nat.mul_div_cancel' hmn]

private theorem jetOfDigit_injective (N : ℕ) :
    Function.Injective (jetOfDigit (N := N)) := by
  rintro ⟨n, i⟩ ⟨n', i'⟩ h
  have hn : n = n' := Fin.ext <| Nat.succ_injective <| by
    have := weight_jetOfDigit ⟨n, i⟩
    rw [h, weight_jetOfDigit] at this
    exact this.symm
  subst hn
  have hl := (getElem_labels_eq ⟨n, i⟩).trans ((congrArg (fun r : jetIndex N ↦
    (((r.val.1 : ℕ), r.val.2.2) : ℕ × ℕ)) h).trans (getElem_labels_eq ⟨n, i'⟩).symm)
  rw [(nodup_listRemainderLabels _ (Finset.sort_nodup _ (· ≤ ·))).getElem_inj_iff] at hl
  obtain rfl : i = i' := Fin.ext hl
  rfl

/-- A matching of the columns with the rows of the Taylor matrix that preserves the weights. -/
private noncomputable def digitJetEquiv (N : ℕ) : (Σ n : Fin (N - 1), Fin (n + 1)) ≃ jetIndex N :=
  .ofBijective jetOfDigit <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨jetOfDigit_injective N, Fintype.card_congr (nonempty_sigma_equiv_jetIndex N).some⟩

private theorem digitJetEquiv_apply {N : ℕ} (c : Σ n : Fin (N - 1), Fin (n + 1)) :
    digitJetEquiv N c = jetOfDigit c :=
  rfl

/-- The weight of a jet index. -/
private abbrev jetWeight {N : ℕ} (r : jetIndex N) : ℕ := r.val.1 * (r.val.2.1 + 1)

/-- The rows of weight `n + 1` are matched with the columns `(n, i)`, `i ≤ n`. -/
private noncomputable def blockEquiv {N n : ℕ} (hn : n < N - 1) :
    Fin (n + 1) ≃ {r : jetIndex N // jetWeight r = n + 1} :=
  .ofBijective (fun i ↦ ⟨digitJetEquiv N ⟨⟨n, hn⟩, i⟩, weight_jetOfDigit _⟩) <| by
    refine ⟨fun i i' h ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · exact eq_of_heq ((Sigma.mk.inj_iff.1 ((digitJetEquiv N).injective
        (congrArg Subtype.val h))).2)
    · obtain ⟨⟨⟨a, ha⟩, i⟩, rfl⟩ := (digitJetEquiv N).surjective r
      have hw : a = n := by
        have := weight_jetOfDigit ⟨⟨a, ha⟩, i⟩
        dsimp only at this
        rw [jetWeight, digitJetEquiv_apply] at hr
        omega
      subst hw
      exact ⟨i, rfl⟩

private theorem blockEquiv_apply {N n : ℕ} (hn : n < N - 1) (i : Fin (n + 1)) :
    (blockEquiv hn i : jetIndex N) = digitJetEquiv N ⟨⟨n, hn⟩, i⟩ :=
  rfl

/-- The diagonal block of weight `n + 1` of the reindexed Taylor matrix is the transpose of the
graded comparison matrix of weight `n + 1`. -/
private theorem submatrix_toSquareBlock_eq {N n : ℕ} (hn : n < N - 1) :
    ((((taylorMatrix ℤ N).submatrix id (digitJetEquiv N).symm)ᵀ.toSquareBlock jetWeight
      (n + 1)).submatrix (blockEquiv hn) (blockEquiv hn)) =
      (gradedComparisonMatrix ℤ (n + 1))ᵀ := by
  ext i i'
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, id, blockEquiv_apply,
    Equiv.symm_apply_apply]
  rw [digitJetEquiv_apply]
  refine (taylorMatrix_apply_of_weight_eq (R := ℤ) (c := ⟨⟨n, hn⟩, i⟩)
    (weight_jetOfDigit ⟨⟨n, hn⟩, i'⟩)).trans ?_
  rw [gradedComparisonMatrix_apply (List.getElem?_eq_some_iff.2 ⟨_,
      getElem_labels_eq ⟨⟨n, hn⟩, i'⟩⟩)]

/-! ### The product formula -/

/-- **The product formula for `δ_N`.** The absolute determinant of the Taylor matrix at precision
`N` is the product of the absolute determinants of the graded comparison matrices of the weights
`1 ≤ n < N`. -/
theorem taylorAbsDet_eq_prod_natAbs_det_gradedComparisonMatrix (N : ℕ) :
    taylorAbsDet N = ∏ n ∈ Finset.Ico 1 N, (gradedComparisonMatrix ℤ n).det.natAbs := by
  set A := (taylorMatrix ℤ N).submatrix id (digitJetEquiv N).symm
  -- Matching columns and rows by weight, the Taylor matrix becomes block lower triangular.
  have hA : Aᵀ.BlockTriangular jetWeight := fun i j hij ↦ by
    obtain ⟨c, rfl⟩ := (digitJetEquiv N).surjective i
    simp only [Matrix.transpose_apply, A, Matrix.submatrix_apply, id, Equiv.symm_apply_apply]
    refine taylorMatrix_eq_zero_of_weight_le (Nat.le_of_lt_succ ?_)
    rw [digitJetEquiv_apply, jetWeight, jetWeight, weight_jetOfDigit] at hij
    exact hij
  rw [taylorAbsDet_eq (digitJetEquiv N), ← Matrix.det_transpose, hA.det, Int.natAbs_prod]
  -- The weights of the rows are the `n` with `1 ≤ n < N`; a weight that does not occur has an
  -- empty block.
  have hsub : Finset.univ.image (jetWeight (N := N)) ⊆ Finset.Ico 1 N := by
    intro w hw
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hw
    have := (mem_jetIndex.1 r.property).1
    exact Finset.mem_Ico.2 ⟨Nat.mul_pos r.val.1.pos (Nat.succ_pos _), this⟩
  rw [Finset.prod_subset hsub (f := fun w ↦ (Aᵀ.toSquareBlock jetWeight w).det.natAbs)
    fun w _ hw ↦ by
    have : IsEmpty {r : jetIndex N // jetWeight r = w} :=
      ⟨fun r ↦ hw (Finset.mem_image.2 ⟨r, Finset.mem_univ _, r.property⟩)⟩
    rw [Matrix.det_isEmpty, Int.natAbs_one]]
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  obtain ⟨hw1, hwN⟩ := Finset.mem_Ico.1 hw
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hw1
  rw [← Matrix.det_submatrix_equiv_self (blockEquiv (show n < N - 1 by omega)),
    submatrix_toSquareBlock_eq, Matrix.det_transpose]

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
