/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Chern
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.Algebra.Ring.Parity
import TauCeti.Combinatorics.Young.BoxShuffle
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.RingTheory.MvPolynomial.Symmetric.Chern
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.ToeplitzMinor

/-!
# The dual Jacobi--Trudi identity

The Schur polynomial `s_μ` is a determinant of elementary symmetric polynomials indexed by the
column lengths `μ'ⱼ` of `μ`:

`s_μ = det (e_{μ'ᵢ - i + j})_{0 ≤ i, j < r}`

for every `r` at least the number of columns of `μ`, in any number of variables and over any
commutative ring.  The indices are integers, and `e_m` is `0` for `m < 0`; this is
`TauCeti.esymmInt`.  Combined with the Jacobi--Trudi identity
`TauCeti.diagramSchurPoly_eq_det_hsymmInt`, it says that the determinant of complete homogeneous
symmetric polynomials attached to the rows of `μ` equals the determinant of elementary symmetric
polynomials attached to its columns, `YoungDiagram.det_hsymmInt_eq_det_esymmInt`; this form holds in
any finite alphabet.  For a one-column shape the identity is `TauCeti.schurPoly_ones`,
`s_{(1ⁿ)} = e_n`.

The determinant form holds for a pair of diagrams `μ` (`inner`) and `λ` (`outer`) as well:
`det (h_{λᵢ - μⱼ - i + j})_{i, j < m} = det (e_{λ'ᵢ - μ'ⱼ - i + j})_{i, j < n}` whenever both fit
in the box with `m` rows and `n` columns, `YoungDiagram.det_skew_hsymmInt_eq_det_skew_esymmInt`.
For `μ ≤ λ` the two sides are the determinants of the skew Jacobi--Trudi identity and of its dual
for the skew shape `λ / μ` (Macdonald (I.5.4), (I.5.5)), so this identity is the step from one to
the other.  The straight case is `μ = ⊥`.

## The proof

The route is Macdonald's (I.2.9).  We describe it for one diagram `μ`; for a pair, the rows of the
minor of `H` are shuffled by `inner` and its columns by `outer`, and the sign of each shuffle
cancels the signs it contributes to the complementary minor of `E`.  Let `μ` fit in the box with
`m` rows and `n` columns, and put `K = m + n`.

* The Toeplitz matrices `H = (h_{j - i})` and `E = ((-1)^{j - i} e_{j - i})` of size `K` are
  inverse to each other (`TauCeti.hsymmToeplitz_mul_esymmToeplitz`) and have determinant `1`.
* The `m` numbers `μ_{m-1-q} + q` and the `n` numbers `m + j - μ'ⱼ` are complementary in
  `{0, …, K - 1}` (Macdonald (I.1.7)): the first family increases in `q`, the second in `j`, and
  `m + j - μ'ⱼ < μᵢ + m - 1 - i` holds exactly when the cell `(i, j)` lies in `μ`, the reverse
  strict inequality holding otherwise.  Listing the first family and then the second is therefore
  a permutation of `{0, …, K - 1}`, `YoungDiagram.boxShufflePerm`, whose inversions are in
  bijection with the cells of `μ`, so its sign is `(-1)^{|μ|}`
  (`YoungDiagram.sign_boxShufflePerm`).
* Jacobi's complementary-minor identity for the two Toeplitz matrices,
  `TauCeti.det_submatrix_hsymmToeplitz`, applied with the shuffle `τ`, equates the minor of `H` on
  the first `m` rows and the shuffled first `m` columns with `sign τ` times the complementary minor
  of `E`.  The first is, after reversing the order of its rows and columns, the transpose of the
  Jacobi--Trudi matrix `(h_{μᵢ - i + j})`.  The second is `((-1)^{μ'ⱼ - j + k} e_{μ'ⱼ - j + k})`,
  whose determinant is `(-1)^{|μ|} det (e_{μ'ⱼ - j + k})` by
  `TauCeti.det_submatrix_esymmToeplitz`, and the signs cancel.

## Main results

* `YoungDiagram.det_skew_hsymmInt_eq_det_skew_esymmInt`: for `μ` and `λ` inside the `m × n`
  box, `det (h_{λᵢ - μⱼ - i + j})_{i, j < m} = det (e_{λ'ᵢ - μ'ⱼ - i + j})_{i, j < n}`.
* `YoungDiagram.det_hsymmInt_eq_det_esymmInt`: for `μ` inside the `m × n` box,
  `det (h_{μᵢ - i + j})_{i, j < m} = det (e_{μ'ᵢ - i + j})_{i, j < n}`.
* `TauCeti.diagramSchurPoly_eq_det_esymmInt`: **the dual Jacobi--Trudi identity** for the Schur
  polynomial of a Young diagram.
* `Nat.Partition.schurPoly_eq_det_esymmInt`: the dual Jacobi--Trudi identity for the Schur
  polynomial of a partition.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  (1.7), (2.9), (3.5), (5.4), (5.5).
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Corollary 7.16.2.
-/

public section

/-! ### The dual Jacobi--Trudi identity -/

namespace YoungDiagram

open TauCeti MvPolynomial Finset

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The box shuffle of `μ` sends the index `q < m`, the image of `q` under the splitting `e` of
`Fin (m + n)` as `Fin n ⊕ Fin m`, to `μ_{m-1-q} + q`. -/
private theorem boxShufflePerm_comp_inr (μ : YoungDiagram) {m n : ℕ} (hm : μ.colLen 0 ≤ m)
    (hn : μ.rowLen 0 ≤ n) (e : Fin n ⊕ Fin m ≃ Fin (m + n))
    (he : e = (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv) (q : Fin m) :
    (((boxShufflePerm hm hn ∘ e ∘ Sum.inr) q : Fin (m + n)) : ℕ) = μ.rowLen (m - (q + 1)) + q := by
  simp [he, boxShufflePerm_apply_val, boxShuffle_def]

/-- The box shuffle of `μ` sends the index `m + j`, the image of `j < n` under the splitting `e`
of `Fin (m + n)` as `Fin n ⊕ Fin m`, to `m + j - μ'ⱼ`. -/
private theorem boxShufflePerm_comp_inl (μ : YoungDiagram) {m n : ℕ} (hm : μ.colLen 0 ≤ m)
    (hn : μ.rowLen 0 ≤ n) (e : Fin n ⊕ Fin m ≃ Fin (m + n))
    (he : e = (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv) (j : Fin n) :
    (((boxShufflePerm hm hn ∘ e ∘ Sum.inl) j : Fin (m + n)) : ℕ) = m + j - μ.colLen j := by
  simp [he, boxShufflePerm_apply_val, boxShuffle_def]

/-- The minor of the complete-symmetric Toeplitz matrix `H` on the first `m` rows shuffled by
`inner` and the first `m` columns shuffled by `outer` is the skew Jacobi--Trudi matrix, reversed
and transposed. Here `e` splits `Fin (m + n)` as `Fin n ⊕ Fin m`, so that the `Fin m` part is the
first `m` indices. -/
private theorem submatrix_hsymmToeplitz_boxShufflePerm (inner outer : YoungDiagram) {m n : ℕ}
    (him : inner.colLen 0 ≤ m) (hin : inner.rowLen 0 ≤ n) (hom : outer.colLen 0 ≤ m)
    (hon : outer.rowLen 0 ≤ n) (e : Fin n ⊕ Fin m ≃ Fin (m + n))
    (he : e = (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv) :
    (hsymmToeplitz σ R (m + n)).submatrix (⇑(boxShufflePerm him hin) ∘ ⇑e ∘ Sum.inr)
      (⇑(boxShufflePerm hom hon) ∘ ⇑e ∘ Sum.inr) = ((Matrix.of fun i j : Fin m =>
        hsymmInt σ R ((outer.rowLen i : ℤ) - inner.rowLen j - (i : ℕ) + (j : ℕ))).submatrix
          Fin.revPerm Fin.revPerm).transpose := by
  refine Matrix.ext fun p q ↦ ?_
  rw [Matrix.submatrix_apply, hsymmToeplitz_apply, boxShufflePerm_comp_inr inner him hin e he,
    boxShufflePerm_comp_inr outer hom hon e he]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply,
    Fin.val_rev]
  congr 1
  omega

omit [DecidableEq σ] in
/-- The complementary minor of the elementary-symmetric Toeplitz matrix `E`, stripped of its
signs, is the dual skew Jacobi--Trudi matrix, and the row signs `(-1)^{m + j - outer'ⱼ}` and the
column signs `(-1)^{m + k - inner'ₖ}` leave `(-1)^{|outer| + |inner|}`. -/
private theorem complementary_minor_boxShufflePerm (inner outer : YoungDiagram) {m n : ℕ}
    (him : inner.colLen 0 ≤ m) (hin : inner.rowLen 0 ≤ n) (hom : outer.colLen 0 ≤ m)
    (hon : outer.rowLen 0 ≤ n) (e : Fin n ⊕ Fin m ≃ Fin (m + n))
    (he : e = (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv) :
    (Matrix.of fun j k : Fin n => esymmInt σ R
      ((((boxShufflePerm him hin ∘ e ∘ Sum.inl) k : Fin (m + n)) : ℤ) -
        ((boxShufflePerm hom hon ∘ e ∘ Sum.inl) j : ℕ))) =
      Matrix.of (fun i j : Fin n =>
        esymmInt σ R ((outer.colLen i : ℤ) - inner.colLen j - (i : ℕ) + (j : ℕ))) ∧
    (∏ j : Fin n, (-1 : MvPolynomial σ R) ^ (((boxShufflePerm hom hon ∘ e ∘ Sum.inl) j :
      Fin (m + n)) : ℕ)) * ∏ k : Fin n, (-1 : MvPolynomial σ R) ^
        (((boxShufflePerm him hin ∘ e ∘ Sum.inl) k : Fin (m + n)) : ℕ) =
      (-1) ^ (outer.card + inner.card) := by
  have hcol {μ : YoungDiagram} (hm : μ.colLen 0 ≤ m) (j : ℕ) : μ.colLen j ≤ m :=
    (μ.colLen_anti 0 j j.zero_le).trans hm
  refine ⟨Matrix.ext fun j k ↦ ?_, ?_⟩
  · rw [Matrix.of_apply, Matrix.of_apply, boxShufflePerm_comp_inl inner him hin e he,
      boxShufflePerm_comp_inl outer hom hon e he]
    congr 1
    have := hcol him k
    have := hcol hom j
    omega
  rw [← YoungDiagram.sum_colLen_eq_card outer hon, ← YoungDiagram.sum_colLen_eq_card inner hin,
    ← sum_add_distrib, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [boxShufflePerm_comp_inl inner him hin e he, boxShufflePerm_comp_inl outer hom hon e he,
    ← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := _ + _)]
  have := hcol him j
  have := hcol hom j
  congr 1
  omega

/-- **The skew `h`-determinant of the rows equals the skew `e`-determinant of the columns.**  For
Young diagrams `inner` and `outer` with at most `m` rows and at most `n` columns,
`det (h_{λᵢ - μⱼ - i + j})_{i, j < m} = det (e_{λ'ᵢ - μ'ⱼ - i + j})_{i, j < n}`, where `λ` is
`outer`, `μ` is `inner`, `λᵢ`, `μⱼ` are the row lengths, `λ'ᵢ`, `μ'ⱼ` the column lengths, and
`h_k = e_k = 0` for `k < 0`.  No containment `inner ≤ outer` is assumed.  For `inner ≤ outer` the
left side is the skew Jacobi--Trudi determinant of the skew shape `outer / inner`, so this is the
passage from the skew Jacobi--Trudi identity to its dual form. -/
theorem det_skew_hsymmInt_eq_det_skew_esymmInt (inner outer : YoungDiagram) {m n : ℕ}
    (him : inner.colLen 0 ≤ m) (hin : inner.rowLen 0 ≤ n) (hom : outer.colLen 0 ≤ m)
    (hon : outer.rowLen 0 ≤ n) :
    (Matrix.of fun i j : Fin m =>
      hsymmInt σ R ((outer.rowLen i : ℤ) - inner.rowLen j - (i : ℕ) + (j : ℕ))).det =
      (Matrix.of fun i j : Fin n =>
        esymmInt σ R ((outer.colLen i : ℤ) - inner.colLen j - (i : ℕ) + (j : ℕ))).det := by
  -- Split `Fin (m + n)` as `Fin n ⊕ Fin m`, so that the `Fin m` part is the first `m` indices.
  set e := (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv with he
  obtain ⟨hE, hsigns⟩ :=
    complementary_minor_boxShufflePerm (σ := σ) (R := R) inner outer him hin hom hon e he
  -- Jacobi's complementary-minor identity for the two Toeplitz matrices relates the two minors.
  have key := det_submatrix_hsymmToeplitz σ R (m + n) e (boxShufflePerm hom hon)
    (boxShufflePerm him hin)
  rw [submatrix_hsymmToeplitz_boxShufflePerm inner outer him hin hom hon e he,
    det_submatrix_esymmToeplitz, hE, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
    sign_boxShufflePerm, sign_boxShufflePerm] at key
  rw [key, mul_right_comm _ (Matrix.det _), hsigns]
  -- Both signs are `(-1)^{|outer| + |inner|}`, and they cancel.
  have hsq : ((-1 : MvPolynomial σ R) ^ (outer.card + inner.card)) ^ 2 = 1 := by
    rw [← pow_mul, (even_two.mul_left _).neg_one_pow]
  push_cast
  linear_combination (Matrix.of fun i j : Fin n =>
    esymmInt σ R ((outer.colLen i : ℤ) - inner.colLen j - (i : ℕ) + (j : ℕ))).det * hsq

/-- **The `h`-determinant of the rows equals the `e`-determinant of the columns.**  For a Young
diagram `μ` with at most `m` rows and at most `n` columns,
`det (h_{μᵢ - i + j})_{i, j < m} = det (e_{μ'ᵢ - i + j})_{i, j < n}`, where `μᵢ` and `μ'ᵢ` are the
row and column lengths, and `h_k = e_k = 0` for `k < 0`.  By the Jacobi--Trudi identity the left
side is the Schur polynomial `s_μ`, so this is the dual Jacobi--Trudi identity in determinant
form.  It is the case `inner = ⊥` of `YoungDiagram.det_skew_hsymmInt_eq_det_skew_esymmInt`. -/
theorem det_hsymmInt_eq_det_esymmInt (μ : YoungDiagram) {m n : ℕ} (hm : μ.colLen 0 ≤ m)
    (hn : μ.rowLen 0 ≤ n) :
    (Matrix.of fun i j : Fin m => hsymmInt σ R ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det =
      (Matrix.of fun i j : Fin n => esymmInt σ R ((μ.colLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  simpa using det_skew_hsymmInt_eq_det_skew_esymmInt (σ := σ) (R := R) ⊥ μ (by simp) (by simp)
    hm hn

end YoungDiagram

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **The dual Jacobi--Trudi identity.**  The Schur polynomial of a Young diagram `μ` in the
alphabet `Fin N` is the determinant `det (e_{μ'ᵢ - i + j})_{0 ≤ i, j < r}` of elementary symmetric
polynomials, where `μ'ᵢ` is the length of the `i`-th column, for every `r` at least the number of
columns of `μ`.  The index `μ'ᵢ - i + j` is an integer, and `e_m = 0` for `m < 0`
(`TauCeti.esymmInt`). -/
theorem diagramSchurPoly_eq_det_esymmInt (N : ℕ) (μ : YoungDiagram) {r : ℕ}
    (hr : μ.rowLen 0 ≤ r) :
    diagramSchurPoly N R μ =
      (Matrix.of fun i j : Fin r =>
        esymmInt (Fin N) R ((μ.colLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  rw [diagramSchurPoly_eq_det_hsymmInt N μ le_rfl, μ.det_hsymmInt_eq_det_esymmInt le_rfl hr]

/-- The dual Jacobi--Trudi identity in the symmetric subalgebra. For a matrix size at least
the number of columns of `μ`, the entries are elementary symmetric polynomials indexed by
`μ'ᵢ - i + j`, extended by zero outside the alphabet range and by one at zero. -/
theorem symmetricDiagramSchurPoly_eq_det_esymm (N : ℕ) (μ : YoungDiagram) {r : ℕ}
    (hr : μ.rowLen 0 ≤ r) :
    symmetricDiagramSchurPoly N R μ =
      (Matrix.of fun i j : Fin r ↦ elementaryCoefficient
        (fun l : Fin N ↦ symmetricEsymm (Fin N) R (l + 1))
        ((μ.colLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  refine Subtype.ext ?_
  rw [coe_symmetricDiagramSchurPoly, diagramSchurPoly_eq_det_esymmInt N μ hr,
    ← Subalgebra.val_apply, ← AlgHom.coe_toRingHom, RingHom.map_det_elementaryCoefficient]
  simp only [AlgHom.coe_toRingHom, Subalgebra.val_apply,
    coe_symmetricEsymm, elementaryCoefficient_esymm]

end TauCeti

namespace Nat.Partition

open TauCeti

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]

/-- **The dual Jacobi--Trudi identity for partitions.**  In a finite alphabet `σ`, the Schur
polynomial of a partition `μ` is `det (e_{μ'ᵢ - i + j})_{0 ≤ i, j < r}`, where `μ'ᵢ` is the length
of the `i`-th column of the Young diagram of `μ`, for every `r` at least the largest part of `μ`,
and `e_m = 0` for `m < 0`. -/
theorem schurPoly_eq_det_esymmInt {n : ℕ} (μ : n.Partition) {r : ℕ}
    (hr : (YoungDiagram.ofPartition μ).rowLen 0 ≤ r) :
    schurPoly σ R μ =
      (Matrix.of fun i j : Fin r =>
        esymmInt σ R (((YoungDiagram.ofPartition μ).colLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  classical
  rw [schurPoly_eq_det_hsymmInt μ le_rfl,
    YoungDiagram.det_hsymmInt_eq_det_esymmInt _ (YoungDiagram.colLen_zero_ofPartition μ).le hr]

end Nat.Partition
