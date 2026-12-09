/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Hook
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi

/-!
# Giambelli's formula

Let `μ` be a Young diagram with Durfee size `r` (the number of its diagonal cells) and Frobenius
coordinates `(a₀, …, a_(r-1) | b₀, …, b_(r-1))`, where `aᵢ` and `bᵢ` are the arm and leg lengths
of the diagonal cell `(i, i)` (`YoungDiagram.frobeniusCoordinates`). Giambelli's formula expresses
the Schur function of `μ` in the ring `Λ_R` of symmetric functions as an `r × r` determinant of
Schur functions of hook diagrams:

`s_μ = det (s_(aᵢ | bⱼ))_(0 ≤ i, j < r)`,

where `(a | b)` is the hook diagram `TauCeti.hookDiagram a b`. It holds over every commutative
ring. For a hook (`r = 1`) it is a tautology, and for the empty diagram (`r = 0`) both sides
are `1`.

## The proof

The route is a factorization of the Jacobi--Trudi matrix. Fix `n` at least the number of rows of
`μ` and `r`, and let `M = (h_(μᵢ - i + c))_(i, c < n)` be the Jacobi--Trudi matrix, so that
`s_μ = det M`. Let `E = ((-1)^(c + c') e_(c' - c))_(c, c' < n)`; it is upper unitriangular, so
`det E = 1`, and it is the inverse of the Toeplitz matrix `(h_(c' - c))`. In the product `M E`:

* a row `i < r` has `μᵢ - i = aᵢ + 1`, and its entry in column `c'` is
  `∑_(c ≤ c') (-1)^(c + c') h_(aᵢ + 1 + c) e_(c' - c) = (-1)^(c') s_(aᵢ | c')`, by the formula
  for the Schur function of a hook,
  `TauCeti.SymmetricFunction.of_stableSchur_shapePartition_hookDiagram_eq_sum`;
* a row `i ≥ r` has `pᵢ = i - μᵢ ≥ 0`, and the relation `∑_(k + l = m) (-1)ˡ h_k e_l = δ_(m0)`
  makes it the standard basis row at the column `pᵢ`.

The leg lengths `bⱼ` and the numbers `pᵢ` are complementary in `{0, …, n - 1}`: listing them in
this order is the Frobenius shuffle `YoungDiagram.frobeniusShufflePerm`. Permuting the columns of
`M E` by it leaves a block triangular matrix with an identity block, whose determinant is that of
`((-1)^(bⱼ) s_(aᵢ | bⱼ))_(i, j < r)`. The sign of the shuffle is `(-1)^(b₀ + ⋯ + b_(r-1))`
(`YoungDiagram.sign_frobeniusShufflePerm`), and it cancels the column signs.

## Main results

* `TauCeti.SymmetricFunction.of_stableSchur_shapePartition_eq_det_hookDiagram`:
  **Giambelli's formula** `s_μ = det (s_(aᵢ | bⱼ))`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 3, Example 9.
-/

public section

namespace TauCeti

open Finset Matrix YoungDiagram

namespace SymmetricFunction

variable (R : Type*) [CommRing R]

/-- In the product of the Jacobi--Trudi matrix with the signed elementary Toeplitz matrix
`((-1)^(c + c') e_(c' - c))`, only the columns `c ≤ c'` contribute to the entry in column `c'`,
because `e_(c' - c) = 0` for `c > c'`. -/
private theorem sum_fin_mul_neg_one_pow_mul_esymmInt {n : ℕ} (g : ℕ → SymmetricFunction R)
    (c' : Fin n) :
    ∑ c : Fin n, g c * ((-1) ^ ((c : ℕ) + c') * esymmInt R ((c' : ℕ) - (c : ℕ) : ℤ)) =
      ∑ c ∈ range ((c' : ℕ) + 1),
        g c * ((-1) ^ (c + c') * esymmInt R ((c' : ℕ) - c : ℤ)) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun c ↦ g c * ((-1) ^ (c + c') * esymmInt R ((c' : ℕ) - c : ℤ))) n]
  refine (sum_subset (range_subset_range.mpr c'.isLt) fun c _ hc ↦ ?_).symm
  rw [esymmInt_of_neg (by simp only [mem_range, not_lt] at hc; omega), mul_zero, mul_zero]

/-- A row `aᵢ + 1 = μᵢ - i ≥ 1` of the Jacobi--Trudi matrix, multiplied into the signed elementary
Toeplitz matrix, gives the signed hook Schur functions `(-1)^(c') s_(aᵢ | c')`. -/
private theorem sum_range_hsymmInt_mul_neg_one_pow_mul_esymmInt_eq_hook (a n : ℕ) :
    ∑ c ∈ range (n + 1),
        hsymmInt R ((a + 1 + c : ℕ) : ℤ) * ((-1) ^ (c + n) * esymmInt R ((n : ℤ) - c)) =
      (-1) ^ n * DirectSum.of _ (hookDiagram a n).card
        (stableSchur R (shapePartition (hookDiagram a n))) := by
  rw [of_stableSchur_shapePartition_hookDiagram_eq_sum, mul_sum]
  refine sum_congr rfl fun c hc ↦ ?_
  have hc : c ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hc)
  rw [hsymmInt_natCast, show (n : ℤ) - c = ((n - c : ℕ) : ℤ) by omega, esymmInt_natCast, pow_add]
  ring

/-- A row `μᵢ - i = -p ≤ 0` of the Jacobi--Trudi matrix, multiplied into the signed elementary
Toeplitz matrix, gives the standard basis row at the column `p`: this is the relation
`∑_(k + l = m) (-1)ˡ h_k e_l = δ_(m0)`. -/
private theorem sum_range_hsymmInt_mul_neg_one_pow_mul_esymmInt_eq_ite (p n : ℕ) :
    ∑ c ∈ range (n + 1),
        hsymmInt R ((c : ℤ) - p) * ((-1) ^ (c + n) * esymmInt R ((n : ℤ) - c)) =
      if p = n then 1 else 0 := by
  have hlow : ∀ c, c < p →
      hsymmInt R ((c : ℤ) - p) * ((-1) ^ (c + n) * esymmInt R ((n : ℤ) - c)) = 0 :=
    fun c hc ↦ by rw [hsymmInt_of_neg (by omega), zero_mul]
  rcases lt_or_ge n p with hnp | hpn
  · rw [ite_eq_right hnp.ne']
    exact sum_eq_zero fun c hc ↦ hlow c (by have := mem_range.mp hc; omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpn
  have hite : (if p = p + d then (1 : SymmetricFunction R) else 0) = if d = 0 then 1 else 0 := by
    by_cases hd : d = 0 <;> simp [hd]
  rw [show p + d + 1 = p + (d + 1) by ring, sum_range_add,
    sum_eq_zero fun c hc ↦ hlow c (mem_range.mp hc), zero_add, hite,
    ← sum_antidiagonal_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show ((p + k : ℕ) : ℤ) - p = ((k : ℕ) : ℤ) by push_cast; ring, hsymmInt_natCast,
    show ((p + d : ℕ) : ℤ) - ((p + k : ℕ) : ℤ) = ((d - k : ℕ) : ℤ) by omega, esymmInt_natCast,
    show p + k + (p + d) = (d - k) + 2 * (p + k) by omega]
  simp [pow_add, pow_mul]

/-- A row `i` of the Jacobi--Trudi matrix of `μ` in the Durfee square, multiplied into the signed
elementary Toeplitz matrix, gives the signed hook Schur functions `(-1)^(c') s_(aᵢ | c')`, where
`aᵢ` is the arm length of the diagonal cell `(i, i)`. -/
private theorem sum_hsymmInt_mul_neg_one_pow_mul_esymmInt_of_lt_durfeeSize (μ : YoungDiagram)
    {n i : ℕ} (hi : i < μ.durfeeSize) (c' : Fin n) :
    ∑ c : Fin n, hsymmInt R ((μ.rowLen i : ℤ) - i + (c : ℕ)) *
        ((-1) ^ ((c : ℕ) + c') * esymmInt R ((c' : ℕ) - (c : ℕ) : ℤ)) =
      (-1) ^ (c' : ℕ) * DirectSum.of _ (hookDiagram (μ.armLength (i, i)) c').card
        (stableSchur R (shapePartition (hookDiagram (μ.armLength (i, i)) c'))) := by
  have hlen := mem_iff_lt_rowLen.mp ((μ.mk_mem_iff_lt_durfeeSize i).mpr hi)
  rw [← sum_range_hsymmInt_mul_neg_one_pow_mul_esymmInt_eq_hook,
    sum_fin_mul_neg_one_pow_mul_esymmInt R (fun c : ℕ ↦ hsymmInt R ((μ.rowLen i : ℤ) - i + c))]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [armLength_def]
  congr 2
  dsimp only
  omega

/-- A row `i` of the Jacobi--Trudi matrix of `μ` below the Durfee square, multiplied into the
signed elementary Toeplitz matrix, gives the standard basis row at the column `i - μᵢ`. -/
private theorem sum_hsymmInt_mul_neg_one_pow_mul_esymmInt_of_durfeeSize_le (μ : YoungDiagram)
    {n i : ℕ} (hi : μ.durfeeSize ≤ i) (c' : Fin n) :
    ∑ c : Fin n, hsymmInt R ((μ.rowLen i : ℤ) - i + (c : ℕ)) *
        ((-1) ^ ((c : ℕ) + c') * esymmInt R ((c' : ℕ) - (c : ℕ) : ℤ)) =
      if i - μ.rowLen i = c' then 1 else 0 := by
  have hlen := mem_iff_lt_rowLen.not.mp ((μ.mk_mem_iff_lt_durfeeSize i).not.mpr (by omega))
  rw [← sum_range_hsymmInt_mul_neg_one_pow_mul_esymmInt_eq_ite,
    sum_fin_mul_neg_one_pow_mul_esymmInt R (fun c : ℕ ↦ hsymmInt R ((μ.rowLen i : ℤ) - i + c))]
  refine sum_congr rfl fun c _ ↦ ?_
  congr 2
  omega

/-- The signed elementary Toeplitz matrix `((-1)^(c + c') e_(c' - c))` is upper unitriangular, so
its determinant is `1`. -/
private theorem det_neg_one_pow_mul_esymmInt (n : ℕ) :
    (Matrix.of fun c c' : Fin n ↦
      (-1) ^ ((c : ℕ) + c') * esymmInt R ((c' : ℕ) - (c : ℕ) : ℤ)).det = 1 := by
  rw [det_of_isUpperTriangular fun c c' (h : c' < c) ↦ by
    simp [esymmInt_of_neg (show ((c' : ℕ) : ℤ) - (c : ℕ) < 0 by
      have := Fin.lt_def.mp h; omega)]]
  exact prod_eq_one fun c _ ↦ by simp [← two_mul, pow_mul]

/-- The sign of the Frobenius shuffle, in `Λ_R`, is the product of the signs `(-1)^(bⱼ)` given
by the leg lengths `bⱼ` of the diagonal cells. -/
private theorem intCast_sign_frobeniusShufflePerm {μ : YoungDiagram} {n : ℕ}
    (hn : μ.colLen 0 ≤ n) :
    ((Equiv.Perm.sign (frobeniusShufflePerm hn) : ℤ) : SymmetricFunction R) =
      ∏ j : Fin μ.durfeeSize, (-1) ^ μ.legLength (j, j) := by
  simp [prod_pow_eq_pow_sum,
    Fin.prod_univ_eq_prod_range (fun j ↦ (-1 : SymmetricFunction R) ^ μ.legLength (j, j))]

/-- **Giambelli's formula.** The Schur function of a Young diagram `μ` with Durfee size `r` is the
`r × r` determinant `det (s_(aᵢ | bⱼ))` of Schur functions of hook diagrams, where
`(a₀, …, a_(r-1) | b₀, …, b_(r-1))` are the Frobenius coordinates of `μ`: `aᵢ` is the arm length
and `bᵢ` the leg length of the diagonal cell `(i, i)`. -/
theorem of_stableSchur_shapePartition_eq_det_hookDiagram (μ : YoungDiagram) :
    DirectSum.of _ μ.card (stableSchur R (shapePartition μ)) =
      (Matrix.of fun i j : Fin μ.durfeeSize =>
        (DirectSum.of _ (hookDiagram (μ.armLength (i, i)) (μ.legLength (j, j))).card
          (stableSchur R (shapePartition (hookDiagram (μ.armLength (i, i))
            (μ.legLength (j, j))))) : SymmetricFunction R)).det := by
  set r := μ.durfeeSize
  set ℓ := μ.colLen 0
  have hn : μ.colLen 0 ≤ r + ℓ := Nat.le_add_left _ _
  set τ := frobeniusShufflePerm hn
  -- the Jacobi--Trudi matrix `M` and the signed elementary Toeplitz matrix `E`, with `det E = 1`
  set M : Matrix (Fin (r + ℓ)) (Fin (r + ℓ)) (SymmetricFunction R) :=
    Matrix.of fun i c ↦ hsymmInt R ((μ.rowLen i : ℤ) - (i : ℕ) + (c : ℕ))
  set E : Matrix (Fin (r + ℓ)) (Fin (r + ℓ)) (SymmetricFunction R) :=
    Matrix.of fun c c' ↦ (-1) ^ ((c : ℕ) + c') * esymmInt R ((c' : ℕ) - (c : ℕ) : ℤ)
  -- the columns of `M * E` permuted by the Frobenius shuffle, split at the Durfee size
  set N := ((M * E).submatrix id τ).submatrix finSumFinEquiv finSumFinEquiv with hN
  have hcol : ∀ j : Fin r, (τ (Fin.castAdd ℓ j) : ℕ) = μ.legLength (j, j) := fun j ↦ by
    rw [frobeniusShufflePerm_apply_val, Fin.val_castAdd, frobeniusShuffle_def]
    exact ite_eq_left j.isLt
  have hrow : ∀ (i : Fin ℓ) (k : Fin (r + ℓ)), (M * E) (Fin.natAdd r i) k =
      if k = τ (Fin.natAdd r i) then 1 else 0 := fun i k ↦ by
    have hτ : (τ (Fin.natAdd r i) : ℕ) = r + i - μ.rowLen (r + i) := by
      rw [frobeniusShufflePerm_apply_val, Fin.val_natAdd, frobeniusShuffle_def,
        ite_eq_right (by simp [r])]
    simp only [Matrix.mul_apply, Fin.ext_iff, hτ, eq_comm (a := (k : ℕ))]
    exact sum_hsymmInt_mul_neg_one_pow_mul_esymmInt_of_durfeeSize_le R μ (by simp [r]) k
  set G : Matrix (Fin r) (Fin r) (SymmetricFunction R) := Matrix.of fun i j ↦
    DirectSum.of _ (hookDiagram (μ.armLength (i, i)) (μ.legLength (j, j))).card
      (stableSchur R (shapePartition (hookDiagram (μ.armLength (i, i)) (μ.legLength (j, j)))))
  have h₁₁ : N.toBlocks₁₁ = Matrix.of fun i j : Fin r ↦ (-1) ^ μ.legLength (j, j) * G i j :=
    Matrix.ext fun i j ↦ by
      simp only [toBlocks₁₁, hN, submatrix_apply, id_eq, of_apply, finSumFinEquiv_apply_left,
        Matrix.mul_apply, G]
      refine (sum_hsymmInt_mul_neg_one_pow_mul_esymmInt_of_lt_durfeeSize R μ i.isLt
        (τ (Fin.castAdd ℓ j))).trans ?_
      rw [hcol]
  have h₂₁ : N.toBlocks₂₁ = 0 := Matrix.ext fun i j ↦ by
    simp only [toBlocks₂₁, hN, submatrix_apply, id_eq, of_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, hrow, Matrix.zero_apply]
    exact ite_eq_right (τ.injective.ne fun h ↦ by simp [Fin.ext_iff] at h; omega)
  have h₂₂ : N.toBlocks₂₂ = 1 := Matrix.ext fun i j ↦ by
    simp only [toBlocks₂₂, hN, submatrix_apply, id_eq, of_apply, finSumFinEquiv_apply_right,
      hrow, Matrix.one_apply, τ.injective.eq_iff, Fin.natAdd_inj, eq_comm]
  -- `det M = det (M * E)`, and `M * E` is `N` with its columns permuted back by `τ`
  have hdetME : M.det = (M * E).det := by rw [det_mul, det_neg_one_pow_mul_esymmInt, mul_one]
  have hdetN : N.det = Equiv.Perm.sign τ * (M * E).det := by
    rw [hN, det_submatrix_equiv_self, det_permute']
  -- `N` is block triangular, and its column signs `(-1)^(bⱼ)` multiply to the sign of `τ`
  have hblocks : N.det = Equiv.Perm.sign τ * G.det := by
    rw [intCast_sign_frobeniusShufflePerm R hn, ← fromBlocks_toBlocks N, h₂₁, h₂₂,
      det_fromBlocks_zero₂₁, det_one, mul_one, h₁₁, det_mul_row]
  -- the sign of `τ` is a unit, so it cancels
  rw [of_stableSchur_shapePartition_eq_det_hsymmInt μ hn, hdetME]
  exact ((Equiv.Perm.sign τ).isUnit.map (Int.castRingHom _)).mul_left_cancel
    (hdetN.symm.trans hblocks)

end SymmetricFunction

end TauCeti
