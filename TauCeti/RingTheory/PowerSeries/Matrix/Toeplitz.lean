/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Rank.Block

/-!
# Lower triangular Toeplitz matrices of power series

The lower triangular Toeplitz matrix `TauCeti.coeffToeplitz c n` of a sequence `c` has the entry
`c (i - j)` in row `i` and column `j` when `j ≤ i`, and `0` above the diagonal; its rows and
columns are indexed by `Fin (n + 1)`. For the coefficients of a power series `F` it is the matrix
of multiplication by `F` on `R⟦X⟧ ⧸ (X ^ (n + 1))` in the basis `1, X, …, Xⁿ`, so these matrices
multiply as power series truncated after `Xⁿ`: `F ↦ coeffToeplitz (coeff · F) n` is a ring
homomorphism `TauCeti.coeffToeplitzRingHom R n`. Power series identities therefore become matrix
identities between their Toeplitz matrices. Over `ℂ`, `coeffToeplitz c n` is the Toeplitz section
`TauCeti.toeplitzSection` of the two-sided sequence that is `c` at nonnegative indices and `0` at
negative ones; that section is the object of the theory of positive-definite sequences, while the
triangular matrix here is defined over any ring and is studied for its multiplicative structure.

Multiplication by `X` shifts the matrix down by one row. In consequence, for any `G`, the matrix
`1 - Mᴴ * M` with `M` the Toeplitz matrix of order `n + 2` of `X * G` is block diagonal, with the
blocks `1 - Tᴴ * T` for the Toeplitz matrix `T` of order `n + 1` of `G` and `[1]`
(`TauCeti.submatrix_one_sub_coeffToeplitzRingHom_X_mul_eq_fromBlocks`), so the two are positive
semidefinite together, and positive definite together, and over a commutative domain the rank of
`1 - Mᴴ * M` is that of `1 - Tᴴ * T` plus one. This is the inductive step of the Schur-algorithm
proof of the Carathéodory–Fejér criterion for Schur functions.

## Main definitions

* `TauCeti.coeffToeplitz c n`: the lower triangular Toeplitz matrix of `c 0, …, c n`.
* `TauCeti.coeffToeplitzRingHom R n`: the ring homomorphism `R⟦X⟧ → Matrix (Fin (n + 1)) _ R`
  sending `F` to the Toeplitz matrix of its coefficients.

## Main results

* `TauCeti.coeffToeplitz_eq_iff`: `coeffToeplitz c n` determines and depends only on `c 0, …, c n`.
* `TauCeti.coeffToeplitz_mul`: Toeplitz matrices of coefficients multiply as power series.
* `TauCeti.coeffToeplitzRingHom_mk`: the series with coefficients `c` goes to `coeffToeplitz c n`.
* `TauCeti.coeffToeplitzRingHom_C`: a constant series goes to a scalar matrix.
* `TauCeti.one_sub_conjTranspose_mul_self_coeffToeplitzRingHom_C_eq_zero`: the matrix `T` of a
  constant `γ` with `star γ * γ = 1` satisfies `1 - Tᴴ * T = 0`.
* `TauCeti.coeffToeplitzRingHom_mul_one_add_smul_of_mul_eq`: the Schur-step identity
  `F * (1 + a X G) = b + X G` carries over to Toeplitz matrices.
* `TauCeti.coeffToeplitzRingHom_X_mul_eq_of_mul_eq`: when `1 - a * b` is a unit, that identity
  determines the Toeplitz matrix of `X * G` from that of `F`.
* `TauCeti.submatrix_one_sub_coeffToeplitzRingHom_X_mul_eq_fromBlocks`: for the Toeplitz matrix
  `M` of `X * G`, the matrix `1 - Mᴴ * M` is block diagonal up to reordering.
* `TauCeti.posSemidef_one_sub_coeffToeplitzRingHom_X_mul_iff`,
  `TauCeti.posDef_one_sub_coeffToeplitzRingHom_X_mul_iff`: positive semidefiniteness and positive
  definiteness of `1 - Mᴴ * M` for the Toeplitz matrix `M` of `X * G` reduce to the same property
  one order lower for `G`.
* `TauCeti.rank_one_sub_coeffToeplitzRingHom_X_mul`: over a commutative domain, the rank of
  `1 - Mᴴ * M` is one more than the rank of the same matrix one order lower for `G`.
-/

public section

open Finset Matrix PowerSeries

namespace TauCeti

variable {R : Type*}

/-- The lower triangular Toeplitz matrix of order `n + 1` of a sequence `c`: its entry in row `i`
and column `j` is `c (i - j)` for `j ≤ i`, and `0` above the diagonal. -/
def coeffToeplitz [Zero R] (c : ℕ → R) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ if j ≤ i then c ((i : ℕ) - j) else 0

/-- The entries of the lower triangular Toeplitz matrix. -/
@[simp]
theorem coeffToeplitz_apply [Zero R] (c : ℕ → R) (n : ℕ) (i j : Fin (n + 1)) :
    coeffToeplitz c n i j = if j ≤ i then c ((i : ℕ) - j) else 0 := by
  rw [coeffToeplitz, of_apply]

/-- The first column of `coeffToeplitz c n` lists `c 0, …, c n`. -/
theorem coeffToeplitz_apply_zero [Zero R] (c : ℕ → R) (n : ℕ) (i : Fin (n + 1)) :
    coeffToeplitz c n i 0 = c i := by
  simp [coeffToeplitz_apply]

/-- The lower triangular Toeplitz matrix of order `n + 1` of a sequence determines, and depends
only on, its terms of index at most `n`. -/
theorem coeffToeplitz_eq_iff [Zero R] {c d : ℕ → R} {n : ℕ} :
    coeffToeplitz c n = coeffToeplitz d n ↔ ∀ k ≤ n, c k = d k := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr_fun (congr_fun h ⟨k, Nat.lt_succ_of_le hk⟩) 0
  · ext i j
    simp only [coeffToeplitz_apply]
    rw [h _ (by have := i.isLt; omega)]

/-- **Toeplitz matrices multiply as truncated power series.** The lower triangular Toeplitz
matrix of the coefficients of `F * G` is the product of those of `F` and `G`. -/
theorem coeffToeplitz_mul [Semiring R] (n : ℕ) (F G : R⟦X⟧) :
    coeffToeplitz (fun k ↦ coeff k (F * G)) n =
      coeffToeplitz (fun k ↦ coeff k F) n * coeffToeplitz (fun k ↦ coeff k G) n := by
  ext i j
  simp only [coeffToeplitz_apply, Matrix.mul_apply]
  split_ifs with hji
  · rw [coeff_mul]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ ↦ ((i : ℕ) - k, (k : ℕ) - j)) ?_ ?_ ?_ ?_
    · intro k _ hk
      rw [mem_antidiagonal]
      split_ifs at hk with h₁ h₂
      · rw [Fin.le_def] at h₁ h₂
        omega
      all_goals simp at hk
    · intro k₁ _ hk₁ k₂ _ hk₂ h
      rw [Prod.mk.injEq] at h
      split_ifs at hk₁ hk₂ with h₁ h₂ h₃ h₄
      · rw [Fin.le_def] at h₁ h₂ h₃ h₄
        exact Fin.ext (by omega)
      all_goals simp at hk₁ hk₂
    · rintro ⟨p, q⟩ hpq hne
      rw [mem_antidiagonal] at hpq
      rw [Fin.le_def] at hji
      have hk : (j : ℕ) + q < n + 1 := by omega
      refine ⟨⟨(j : ℕ) + q, hk⟩, mem_univ _, ?_, ?_⟩
      · have h₁ : (⟨(j : ℕ) + q, hk⟩ : Fin (n + 1)) ≤ i := by rw [Fin.le_def, Fin.val_mk]; omega
        have h₂ : j ≤ (⟨(j : ℕ) + q, hk⟩ : Fin (n + 1)) :=
          Fin.le_iff_val_le_val.mpr (Nat.le_add_right _ _)
        have hp : (i : ℕ) - (j + q) = p := by omega
        have hq : (j : ℕ) + q - j = q := by omega
        simpa only [h₁, h₂, ite_true, hp, hq] using hne
      · simp only [Prod.mk.injEq]
        omega
    · intro k _ hk
      split_ifs at hk ⊢ with h₁ h₂ <;> simp_all
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    split_ifs with h₁ h₂ <;> first | simp | exact absurd (h₂.trans h₁) hji

variable (R) in
/-- The lower triangular Toeplitz matrix of order `n + 1` of the coefficients of a power series,
as a ring homomorphism: it is the matrix of multiplication by the series on `R⟦X⟧ ⧸ (X ^ (n + 1))`
in the basis `1, X, …, Xⁿ`. -/
noncomputable def coeffToeplitzRingHom [Semiring R] (n : ℕ) :
    R⟦X⟧ →+* Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun F := coeffToeplitz (fun k ↦ coeff k F) n
  map_one' := by
    ext i j
    simp only [coeffToeplitz_apply, coeff_one, Matrix.one_apply, Fin.le_def, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  map_mul' := coeffToeplitz_mul n
  map_zero' := by
    ext i j
    simp [coeffToeplitz_apply]
  map_add' F G := by
    ext i j
    simp only [coeffToeplitz_apply, map_add, Matrix.add_apply]
    split_ifs <;> simp

/-- `coeffToeplitzRingHom R n F` is the Toeplitz matrix of the coefficients of `F`. -/
theorem coeffToeplitzRingHom_apply [Semiring R] (n : ℕ) (F : R⟦X⟧) :
    coeffToeplitzRingHom R n F = coeffToeplitz (fun k ↦ coeff k F) n := by
  rfl

/-- The Toeplitz matrix of the power series `mk c` with coefficients `c` is `coeffToeplitz c n`. -/
@[simp]
theorem coeffToeplitzRingHom_mk [Semiring R] (n : ℕ) (c : ℕ → R) :
    coeffToeplitzRingHom R n (mk c) = coeffToeplitz c n := by
  rw [coeffToeplitzRingHom_apply, coeffToeplitz_eq_iff]
  simp

/-- The Toeplitz matrix of a constant power series is a scalar matrix. -/
@[simp]
theorem coeffToeplitzRingHom_C [Semiring R] (n : ℕ) (a : R) :
    coeffToeplitzRingHom R n (C a) = Matrix.scalar (Fin (n + 1)) a := by
  ext i j
  simp only [coeffToeplitzRingHom_apply, coeffToeplitz_apply, coeff_C, Matrix.scalar_apply,
    Matrix.diagonal_apply, Fin.le_def, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The Toeplitz matrix `T` of a constant `γ` with `star γ * γ = 1` is an isometry:
`1 - Tᴴ * T = 0`. -/
theorem one_sub_conjTranspose_mul_self_coeffToeplitzRingHom_C_eq_zero [Ring R] [StarRing R]
    {γ : R} (hγ : star γ * γ = 1) (n : ℕ) :
    1 - (coeffToeplitzRingHom R n (C γ))ᴴ * coeffToeplitzRingHom R n (C γ) = 0 := by
  rw [coeffToeplitzRingHom_C, scalar_apply, diagonal_conjTranspose, diagonal_mul_diagonal]
  simp [hγ]

/-- Multiplying a power series by a constant `a` multiplies its Toeplitz matrix by `a`. -/
theorem coeffToeplitzRingHom_C_mul [Semiring R] (n : ℕ) (a : R) (F : R⟦X⟧) :
    coeffToeplitzRingHom R n (C a * F) = a • coeffToeplitzRingHom R n F := by
  rw [map_mul, coeffToeplitzRingHom_C, scalar_apply, ← smul_one_eq_diagonal, smul_one_mul]

/-- An identity `F * (1 + a X G) = b + X G` of power series, the shape of a Schur step, becomes
the identity `T * (1 + a • M) = b • 1 + M` between the Toeplitz matrices `T` of `F` and `M` of
`X * G`. -/
theorem coeffToeplitzRingHom_mul_one_add_smul_of_mul_eq [Semiring R] (n : ℕ) {a b : R}
    {F G : R⟦X⟧} (h : F * (1 + C a * X * G) = C b + X * G) :
    coeffToeplitzRingHom R n F * (1 + a • coeffToeplitzRingHom R n (X * G)) =
      b • 1 + coeffToeplitzRingHom R n (X * G) := by
  have h' := congrArg (coeffToeplitzRingHom R n) h
  rwa [mul_assoc (C a), map_mul, map_add, map_add, map_one, coeffToeplitzRingHom_C_mul,
    coeffToeplitzRingHom_C, scalar_apply, ← smul_one_eq_diagonal] at h'

/-- When `1 - a * b` is a unit, the Schur-step identity `F * (1 + a X G) = b + X G` determines the
Toeplitz matrix of `X * G` from that of `F`: for two such identities whose series `F` and `F'` have
the same Toeplitz matrix of order `n + 1`, so do `X * G` and `X * G'`. -/
theorem coeffToeplitzRingHom_X_mul_eq_of_mul_eq [CommRing R] {a b : R} (hab : IsUnit (1 - a * b))
    {F F' G G' : R⟦X⟧} (h : F * (1 + C a * X * G) = C b + X * G)
    (h' : F' * (1 + C a * X * G') = C b + X * G') {n : ℕ}
    (hF : coeffToeplitzRingHom R n F = coeffToeplitzRingHom R n F') :
    coeffToeplitzRingHom R n (X * G) = coeffToeplitzRingHom R n (X * G') := by
  -- The identity says `(1 - a F) * (X * G) = F - b`, and the matrix of `1 - a F` is a unit.
  have e : (1 - C a * F) * (X * G) = F - C b := by linear_combination -h
  have e' : (1 - C a * F') * (X * G') = F' - C b := by linear_combination -h'
  have hb : constantCoeff F = b := by simpa using congrArg constantCoeff h
  have hu : IsUnit (coeffToeplitzRingHom R n (1 - C a * F)) :=
    (isUnit_iff_constantCoeff.mpr (by simpa [hb] using hab)).map _
  have hT : coeffToeplitzRingHom R n (1 - C a * F') = coeffToeplitzRingHom R n (1 - C a * F) := by
    simp only [map_sub, map_mul, hF]
  refine hu.mul_left_cancel ?_
  rw [← map_mul, e, ← hT, ← map_mul, e', map_sub, map_sub, hF]

/-- The Toeplitz matrices of order `n + 1` of two power series agree exactly when the series have
the same coefficients up to order `n`. -/
theorem coeffToeplitzRingHom_eq_iff [Semiring R] {n : ℕ} {F G : R⟦X⟧} :
    coeffToeplitzRingHom R n F = coeffToeplitzRingHom R n G ↔ ∀ k ≤ n, coeff k F = coeff k G := by
  rw [coeffToeplitzRingHom_apply, coeffToeplitzRingHom_apply, coeffToeplitz_eq_iff]

/-- Multiplying a power series by `X` shifts its Toeplitz matrix down by one row: the matrix of
`X * G` of order `n + 2` has first row `0` and last column `0`, and deleting them leaves the
matrix of `G` of order `n + 1`. -/
theorem coeffToeplitzRingHom_X_mul_apply_succ_castSucc [Semiring R] (n : ℕ) (G : R⟦X⟧)
    (i j : Fin (n + 1)) :
    coeffToeplitzRingHom R (n + 1) (X * G) i.succ j.castSucc = coeffToeplitzRingHom R n G i j := by
  simp only [coeffToeplitzRingHom_apply, coeffToeplitz_apply, Fin.le_def, Fin.val_succ,
    Fin.val_castSucc]
  split_ifs with h₁ h₂ h₂
  · rw [Nat.sub_add_comm h₂, coeff_succ_X_mul]
  · rw [Nat.sub_eq_zero_of_le (Nat.lt_of_not_le h₂), coeff_zero_X_mul]
  · exact absurd (h₂.trans (Nat.le_succ _)) h₁
  · rfl

/-- The first row of the Toeplitz matrix of `X * G` vanishes. -/
theorem coeffToeplitzRingHom_X_mul_apply_zero_left [Semiring R] (n : ℕ) (G : R⟦X⟧)
    (j : Fin (n + 1)) : coeffToeplitzRingHom R n (X * G) 0 j = 0 := by
  simp only [coeffToeplitzRingHom_apply, coeffToeplitz_apply, Fin.le_def, Fin.val_zero]
  split_ifs
  · rw [Nat.zero_sub, coeff_zero_X_mul]
  · rfl

/-- The last column of the Toeplitz matrix of `X * G` vanishes. -/
theorem coeffToeplitzRingHom_X_mul_apply_last [Semiring R] (n : ℕ) (G : R⟦X⟧)
    (i : Fin (n + 1)) : coeffToeplitzRingHom R n (X * G) i (Fin.last n) = 0 := by
  simp only [coeffToeplitzRingHom_apply, coeffToeplitz_apply, Fin.le_def, Fin.val_last]
  split_ifs
  · rw [Nat.sub_eq_zero_of_le i.is_le, coeff_zero_X_mul]
  · rfl

/-- The Toeplitz matrix of order `1` of `X * G` is zero. -/
@[simp]
theorem coeffToeplitzRingHom_zero_X_mul [Semiring R] (G : R⟦X⟧) :
    coeffToeplitzRingHom R 0 (X * G) = 0 := by
  ext i j
  rw [Fin.fin_one_eq_zero i, coeffToeplitzRingHom_X_mul_apply_zero_left, Matrix.zero_apply]

/-- The Toeplitz matrices of order `n + 2` of `X * F` and `X * G` agree exactly when those of
order `n + 1` of `F` and `G` do. -/
theorem coeffToeplitzRingHom_X_mul_inj [Semiring R] {n : ℕ} {F G : R⟦X⟧} :
    coeffToeplitzRingHom R (n + 1) (X * F) = coeffToeplitzRingHom R (n + 1) (X * G) ↔
      coeffToeplitzRingHom R n F = coeffToeplitzRingHom R n G := by
  simp only [coeffToeplitzRingHom_eq_iff]
  refine ⟨fun h k hk ↦ by simpa using h (k + 1) (by omega), fun h k hk ↦ ?_⟩
  rcases k with _ | k
  · simp
  · simpa using h k (by omega)

/-- Multiplying a power series by `X` makes the identity defect of its Toeplitz matrix block
diagonal: for the Toeplitz matrix `M` of order `n + 2` of `X * G` and the Toeplitz matrix `T` of
order `n + 1` of `G`, reordering `1 - Mᴴ * M` gives the block diagonal matrix with blocks
`1 - Tᴴ * T` and `[1]`. -/
theorem submatrix_one_sub_coeffToeplitzRingHom_X_mul_eq_fromBlocks [Ring R] [StarAddMonoid R]
    (n : ℕ) (G : R⟦X⟧) :
    (1 - (coeffToeplitzRingHom R (n + 1) (X * G))ᴴ *
        coeffToeplitzRingHom R (n + 1) (X * G)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (1 - (coeffToeplitzRingHom R n G)ᴴ * coeffToeplitzRingHom R n G) 0 0 1 := by
  set M := coeffToeplitzRingHom R (n + 1) (X * G)
  set T := coeffToeplitzRingHom R n G
  have h₀ : ∀ j, M 0 j = 0 := coeffToeplitzRingHom_X_mul_apply_zero_left (n + 1) G
  have hs : ∀ i j, M i.succ j.castSucc = T i j :=
    coeffToeplitzRingHom_X_mul_apply_succ_castSucc n G
  have hl : ∀ i, M i (Fin.last (n + 1)) = 0 := coeffToeplitzRingHom_X_mul_apply_last (n + 1) G
  clear_value M T
  have hc : ∀ a : Fin (n + 1), Fin.castAdd 1 a = a.castSucc := fun _ ↦ Fin.ext (by simp)
  have hn : ∀ a : Fin 1, Fin.natAdd (n + 1) a = Fin.last (n + 1) := fun a ↦
    Fin.ext (by simp [Fin.fin_one_eq_zero a])
  ext (a | a) (b | b) <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, h₀, hs, hl, hc, hn,
      Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, Fin.fin_one_eq_zero]

/-- **Toeplitz contractions and multiplication by `X`.** For the Toeplitz matrix `M` of order
`n + 2` of `X * G` and the Toeplitz matrix `T` of order `n + 1` of `G`, the matrix `1 - Mᴴ * M` is
positive semidefinite exactly when `1 - Tᴴ * T` is. -/
theorem posSemidef_one_sub_coeffToeplitzRingHom_X_mul_iff [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (n : ℕ) (G : R⟦X⟧) :
    (1 - (coeffToeplitzRingHom R (n + 1) (X * G))ᴴ *
        coeffToeplitzRingHom R (n + 1) (X * G)).PosSemidef ↔
      (1 - (coeffToeplitzRingHom R n G)ᴴ * coeffToeplitzRingHom R n G).PosSemidef := by
  rw [← posSemidef_submatrix_equiv finSumFinEquiv,
    submatrix_one_sub_coeffToeplitzRingHom_X_mul_eq_fromBlocks,
    posSemidef_fromBlocks_zero₁₂_zero₂₁_iff, and_iff_left PosSemidef.one]

/-- For the Toeplitz matrix `M` of order `n + 2` of `X * G` and the Toeplitz matrix `T` of order
`n + 1` of `G`, the matrix `1 - Mᴴ * M` is positive definite exactly when `1 - Tᴴ * T` is. -/
theorem posDef_one_sub_coeffToeplitzRingHom_X_mul_iff [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [IsProperStar R] (n : ℕ) (G : R⟦X⟧) :
    (1 - (coeffToeplitzRingHom R (n + 1) (X * G))ᴴ *
        coeffToeplitzRingHom R (n + 1) (X * G)).PosDef ↔
      (1 - (coeffToeplitzRingHom R n G)ᴴ * coeffToeplitzRingHom R n G).PosDef := by
  rw [← posDef_submatrix_equiv finSumFinEquiv,
    submatrix_one_sub_coeffToeplitzRingHom_X_mul_eq_fromBlocks,
    posDef_fromBlocks_zero₁₂_zero₂₁_iff, and_iff_left PosDef.one]

/-- Over a commutative domain, for the Toeplitz matrix `M` of order `n + 2` of `X * G` and the
Toeplitz matrix `T` of order `n + 1` of `G`, the rank of `1 - Mᴴ * M` is the rank of `1 - Tᴴ * T`
plus one. For noncommutative domains this can fail: over the free algebra on two letters every
nonzero free module has infinite rank, so for `G = 0` both ranks are `0` by the convention of
`Matrix.rank`. -/
theorem rank_one_sub_coeffToeplitzRingHom_X_mul [CommRing R] [IsDomain R] [StarAddMonoid R]
    (n : ℕ) (G : R⟦X⟧) :
    (1 - (coeffToeplitzRingHom R (n + 1) (X * G))ᴴ * coeffToeplitzRingHom R (n + 1) (X * G)).rank =
      (1 - (coeffToeplitzRingHom R n G)ᴴ * coeffToeplitzRingHom R n G).rank + 1 := by
  rw [← rank_submatrix _ finSumFinEquiv finSumFinEquiv,
    submatrix_one_sub_coeffToeplitzRingHom_X_mul_eq_fromBlocks, rank_fromBlocks_zero₁₂_zero₂₁,
    rank_one, Fintype.card_fin]

end TauCeti
