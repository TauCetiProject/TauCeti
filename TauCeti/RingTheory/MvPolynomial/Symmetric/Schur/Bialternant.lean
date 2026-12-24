/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.LinearCombination
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Branching

/-!
# Jacobi's bialternant formula

For a Young diagram `μ` with at most `N` rows, write `λ_j = μ.rowLen j` for its row lengths and
`δ_j = N - 1 - j` for the staircase exponents on the alphabet `Fin N`.  **Jacobi's bialternant
formula** says that the Schur polynomial `s_μ`, defined combinatorially as the generating function
of the semistandard tableaux of shape `μ`, is the quotient of two alternants,
`s_μ = a_{λ+δ} / a_δ`.  The quotient is not itself an operation on `MvPolynomial`, so the formula
is stated here in the division-free form

`s_μ · a_δ = a_{λ+δ}`,

`TauCeti.diagramSchurPoly_mul_alternant`.  It is the symmetric-polynomial form of the Weyl character
formula for `GL_N`, with `a_δ` the Weyl denominator and `a_{λ+δ}` the Weyl numerator; identifying
`s_μ` with the character of the irreducible representation of highest weight `λ` is a separate
statement, not made here.

## Both sides branch in the same way

The tableau side has a branching rule in the last variable,
`TauCeti.diagramSchurPoly_eq_sum_interlacingShapes`:
`s_μ(x₀, …, x_n) = ∑_{ν ≺ μ} x_n ^ (|μ| - |ν|) · s_ν(x₀, …, x_{n-1})`, the sum running over the
shapes `ν` with at most `n` rows interlacing `μ`.  The alternant side satisfies the same rule up to
the Vandermonde factor `∏_{i < n} (x_i - x_n)`: this is
`TauCeti.alternant_eq_prod_mul_sum_interlacingShapes`,

`a_{λ+δ}(x₀, …, x_n) = ∏_{i < n} (x_i - x_n) · ∑_{ν ≺ μ} x_n ^ (|μ| - |ν|) · a_{ν+δ'}(x')`,

with `x' = (x₀, …, x_{n-1})` and `δ'` the staircase on those `n` letters.  For the empty shape it
is the recursion `a_δ = ∏_{i < n} (x_i - x_n) · a_{δ'}` of the Vandermonde determinant, and the
bialternant formula follows from the two branching rules by induction on the number of variables.

## Main statements

* `TauCeti.injective_staircase`: the staircase exponents are pairwise distinct, so `a_δ` is
  nonzero over a domain and may be cancelled.
* `TauCeti.alternant_eq_prod_mul_sum_interlacingShapes`: the branching rule for the alternants
  `a_{λ+δ}`.
* `TauCeti.diagramSchurPoly_mul_alternant`: **Jacobi's bialternant formula** for Young diagrams.
* `TauCeti.schurPoly_mul_alternant`: the formula for partitions in any finite alphabet.

## Implementation notes

The branching rule for alternants is a determinant computation.  Writing `y = x_n` and
`e_j = λ_j + n - j` for the exponents, subtracting `y ^ (e_j - e_{j+1})` times column `j + 1` from
column `j` for every `j < n` at once (right multiplication by a unitriangular matrix) empties the
last row except for its final entry `y ^ λ_n`.  In the remaining `n × n` block the entry in row `i`
and column `j` is `x_i - y` times the geometric sum
`∑_{λ_{j+1} ≤ m ≤ λ_j} x_i ^ (m + n - 1 - j) · y ^ (λ_j - m)`.  Pulling the factor `x_i - y` out of
each row and expanding the determinant multilinearly in its columns
(`MultilinearMap.map_sum_finset`) gives a sum over families `m_j ∈ [λ_{j+1}, λ_j]`. These are the
row lengths of shapes interlacing `μ` (`YoungDiagram.sum_interlacingShapes_eq_sum_piFinset`).

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 3 (the Schur functions as quotients of alternants) and Section 5 (their tableau
  expansion).
* [W. Fulton, *Young Tableaux*][fulton1997], Chapter 6.
-/

public section

open MvPolynomial Finset

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **Column reduction of an alternant.**  For weakly decreasing exponents `e` on `n + 1` letters,
subtracting `x_n ^ (e_j - e_{j+1})` times column `j + 1` from column `j`, for every `j < n` at
once, empties the last row of `(x_i ^ e_j)` except for its final entry `x_n ^ e_n`, so the
alternant is that entry times the determinant of the remaining `n × n` block. -/
private theorem alternant_eq_X_last_pow_mul_det {n : ℕ} (e : Fin (n + 1) → ℕ)
    (he : ∀ j : Fin n, e j.succ ≤ e j.castSucc) :
    alternant (Fin (n + 1)) R e = X (Fin.last n) ^ e (Fin.last n) *
      (Matrix.of fun i j : Fin n => (X i.castSucc : MvPolynomial (Fin (n + 1)) R) ^ e j.castSucc -
        X i.castSucc ^ e j.succ * X (Fin.last n) ^ (e j.castSucc - e j.succ)).det := by
  set y : MvPolynomial (Fin (n + 1)) R := X (Fin.last n) with hy
  -- The column operation, as right multiplication by a unitriangular matrix `U`.
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) R) :=
    Matrix.of fun k j =>
      (if k = j then 1 else 0) - if (k : ℕ) = j + 1 then y ^ (e j - e k) else 0 with hU
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U fun k j hkj => ?_]
    · simp [hU]
    · have hkj' : k < j := OrderDual.toDual_lt_toDual.mp hkj
      have h2 : (k : ℕ) ≠ j + 1 := by omega
      simp [hU, hkj'.ne, h2]
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) R) :=
    Matrix.of fun i j => X i ^ e j with hA
  have hAU_last : ∀ i, (A * U) i (Fin.last n) = X i ^ e (Fin.last n) := by
    intro i
    rw [Matrix.mul_apply]
    simp only [hU, hA, Matrix.of_apply, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    rw [sum_eq_zero fun k _ => ite_eq_right (by simp only [Fin.val_last]; omega), sub_zero]
  have hAU_cs : ∀ i (j : Fin n), (A * U) i j.castSucc =
      X i ^ e j.castSucc - X i ^ e j.succ * y ^ (e j.castSucc - e j.succ) := by
    intro i j
    rw [Matrix.mul_apply]
    simp only [hU, hA, Matrix.of_apply, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    congr 1
    rw [sum_eq_single j.succ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by
      simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢; omega))) (fun h => absurd (mem_univ _) h)]
    simp
  have hrow : ∀ j : Fin n, (A * U) (Fin.last n) j.castSucc = 0 := by
    intro j
    rw [hAU_cs, ← pow_add, Nat.add_sub_cancel' (he j), sub_self]
  -- Laplace expansion along the last row of `A * U`.
  rw [alternant_def, ← hA, ← mul_one (Matrix.det _), ← hdetU, ← Matrix.det_mul,
    Matrix.det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc]
  simp only [hrow, mul_zero, zero_mul, sum_const_zero, zero_add, Fin.succAbove_last,
    hAU_last, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, ← hy]
  exact congrArg (y ^ e (Fin.last n) * Matrix.det ·)
    (Matrix.ext fun i j => by rw [Matrix.submatrix_apply, hAU_cs, Matrix.of_apply])

/-- **The reduced block of the branching rule.**  Each entry of the `n × n` block left after
column reduction of the alternant of the row lengths of `μ` is `x_i - y` times the geometric sum
`∑_{λ_{j+1} ≤ m ≤ λ_j} x_i ^ (m + n - 1 - j) · y ^ (λ_j - m)`, where `y = x_n`. -/
private theorem block_eq_mul_sum (n : ℕ) (μ : _root_.YoungDiagram) :
    (Matrix.of fun i j : Fin n => (X i.castSucc : MvPolynomial (Fin (n + 1)) R) ^
      μ.betaNumber (n + 1) j.castSucc - X i.castSucc ^ μ.betaNumber (n + 1) j.succ *
        X (Fin.last n) ^ (μ.betaNumber (n + 1) j.castSucc - μ.betaNumber (n + 1) j.succ)) =
      Matrix.of fun i j : Fin n => (X i.castSucc - X (Fin.last n)) *
        (Matrix.of fun i j : Fin n =>
          ∑ m ∈ Icc (μ.rowLen ((j : ℕ) + 1)) (μ.rowLen j),
            X i.castSucc ^ (m + (n - 1 - j)) * X (Fin.last n) ^ (μ.rowLen j - m)) i j := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
  set y : MvPolynomial (Fin (n + 1)) R := X (Fin.last n)
  set a := μ.rowLen ((j : ℕ) + 1)
  set b := μ.rowLen j
  set c := n - 1 - j
  have hab : a ≤ b := μ.rowLen_anti _ _ (Nat.le_succ _)
  have h1 : μ.betaNumber (n + 1) j.castSucc = b + 1 + c := by
    simp only [YoungDiagram.betaNumber_def, Fin.val_castSucc]
    omega
  have h2 : μ.betaNumber (n + 1) j.succ = a + c := by
    simp only [YoungDiagram.betaNumber_def, Fin.val_succ]
    omega
  have h3 : μ.betaNumber (n + 1) j.castSucc - μ.betaNumber (n + 1) j.succ = b + 1 - a := by
    rw [h1, h2]; omega
  -- Keep `b + 1` in the bound so the geometric sum matches the interval calculation below.
  have hab1 : a ≤ b + 1 := Nat.le_succ_of_le hab
  have hgeom := (Commute.all (X i.castSucc : MvPolynomial (Fin (n + 1)) R) y).geom_sum₂_Ico_mul
    hab1
  have hsum : ∑ m ∈ Icc a b, (X i.castSucc : MvPolynomial (Fin (n + 1)) R) ^ (m + c) *
      y ^ (b - m) = X i.castSucc ^ c *
        ∑ m ∈ Ico a (b + 1), X i.castSucc ^ m * y ^ (b + 1 - 1 - m) := by
    rw [Finset.Ico_add_one_right_eq_Icc, Finset.mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [pow_add, Nat.add_sub_cancel]
    ring
  rw [hsum, h3, h1, h2]
  linear_combination (-(X i.castSucc ^ c : MvPolynomial (Fin (n + 1)) R)) * hgeom

/-- **Multilinear expansion of the reduced block.**  The determinant of the block whose entries
are the geometric sums of `block_eq_mul_sum` is the sum, over the families of row lengths of the
interlacing shapes, of the determinants obtained by choosing one summand in each column. -/
private theorem det_sum_block_eq_sum_det (n : ℕ) (μ : _root_.YoungDiagram) :
    (Matrix.of fun i j : Fin n =>
      ∑ m ∈ Icc (μ.rowLen ((j : ℕ) + 1)) (μ.rowLen j),
        (X i.castSucc : MvPolynomial (Fin (n + 1)) R) ^ (m + (n - 1 - j)) *
          X (Fin.last n) ^ (μ.rowLen j - m)).det =
      ∑ r ∈ Fintype.piFinset (fun j : Fin n =>
        Icc (μ.rowLen ((j : ℕ) + 1)) (μ.rowLen j)),
        (Matrix.of fun i j : Fin n =>
          (X i.castSucc : MvPolynomial (Fin (n + 1)) R) ^ (r j + (n - 1 - j)) *
            X (Fin.last n) ^ (μ.rowLen j - r j)).det := by
  simp_rw [← Matrix.det_transpose (Matrix.of _), Matrix.det.eq_1]
  have h := (Matrix.detRowAlternating (R := MvPolynomial (Fin (n + 1)) R)
    (n := Fin n)).toMultilinearMap.map_sum_finset
      (fun j (m : ℕ) i => X i.castSucc ^ (m + (n - 1 - j)) * X (Fin.last n) ^ (μ.rowLen j - m))
      (fun j : Fin n => Icc (μ.rowLen ((j : ℕ) + 1)) (μ.rowLen j))
  simp only [AlternatingMap.coe_multilinearMap] at h
  convert h using 3 with r
  · congr 1
    ext j i
    simp [Finset.sum_apply]
  · rfl

/-- One summand of `det_sum_block_eq_sum_det`: the block with entries
`x_i ^ (r_j + n - 1 - j) · y ^ (λ_j - r_j)` has determinant
`∏_j y ^ (λ_j - r_j)` times the alternant of the exponents `r_j + n - 1 - j` in the first `n`
letters. -/
private theorem det_block_term (n : ℕ) (μ : _root_.YoungDiagram) (r : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n =>
      (X i.castSucc : MvPolynomial (Fin (n + 1)) R) ^ (r j + (n - 1 - j)) *
        X (Fin.last n) ^ (μ.rowLen j - r j)).det =
      (∏ j : Fin n, X (Fin.last n) ^ (μ.rowLen j - r j)) *
        rename Fin.castSucc (alternant (Fin n) R fun j => r j + (n - 1 - j)) := by
  rw [alternant_def, AlgHom.map_det, ← Matrix.det_mul_row]
  congr 1
  ext i j : 1
  simp [mul_comm]

/-- **The branching rule for alternants.**  For a shape `μ` with at most `n + 1` rows, the
alternant `a_{λ+δ}` of its row lengths `λ` shifted by the staircase `δ_j = n - j` on `n + 1`
letters is the Vandermonde factor `∏_{i < n} (x_i - x_n)` times the sum, over the shapes `ν` with
at most `n` rows interlacing `μ`, of `x_n ^ (|μ| - |ν|)` times the alternant `a_{ν+δ'}` in the
first `n` letters, `δ'_j = n - 1 - j`.

This is the alternant counterpart of the branching rule
`TauCeti.diagramSchurPoly_eq_sum_interlacingShapes` for Schur polynomials. -/
theorem alternant_eq_prod_mul_sum_interlacingShapes (n : ℕ) (μ : _root_.YoungDiagram)
    (hμ : μ.colLen 0 ≤ n + 1) :
    alternant (Fin (n + 1)) R (fun j => μ.betaNumber (n + 1) j) =
      (∏ i : Fin n, (X i.castSucc - X (Fin.last n))) *
        ∑ ν ∈ YoungDiagram.interlacingShapes n μ,
          X (Fin.last n) ^ (μ.card - ν.card) *
            rename Fin.castSucc (alternant (Fin n) R fun j => ν.betaNumber n j) := by
  have he_anti : ∀ j : Fin n, μ.betaNumber (n + 1) j.succ ≤ μ.betaNumber (n + 1) j.castSucc := by
    intro j
    have := μ.rowLen_anti j (j + 1) (Nat.le_succ _)
    simp only [YoungDiagram.betaNumber_def, Fin.val_succ, Fin.val_castSucc]
    omega
  -- The right-hand side, as a sum over the families of row lengths of the interlacing shapes.
  have hsum : ∑ ν ∈ YoungDiagram.interlacingShapes n μ, X (Fin.last n) ^ (μ.card - ν.card) *
      rename Fin.castSucc (alternant (Fin n) R fun j => ν.betaNumber n j) =
      ∑ r ∈ Fintype.piFinset fun j : Fin n => Icc (μ.rowLen ((j : ℕ) + 1)) (μ.rowLen j),
        X (Fin.last n) ^ (μ.card - ∑ j, r j) *
          rename Fin.castSucc (alternant (Fin n) R fun j => r j + (n - 1 - j)) := by
    simp only [YoungDiagram.betaNumber_def]
    rw [← YoungDiagram.sum_interlacingShapes_eq_sum_piFinset hμ]
    refine sum_congr rfl fun ν hν => ?_
    rw [YoungDiagram.card_eq_sum_range_rowLen ν (YoungDiagram.mem_interlacingShapes.mp hν).2,
      ← Fin.sum_univ_eq_sum_range]
  have hel : μ.betaNumber (n + 1) (Fin.last n) = μ.rowLen n := by
    simp [YoungDiagram.betaNumber_def]
  rw [alternant_eq_X_last_pow_mul_det _ he_anti, hel, block_eq_mul_sum, Matrix.det_mul_column,
    det_sum_block_eq_sum_det, hsum, mul_left_comm, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have hr' : ∀ j ∈ univ, r j ≤ μ.rowLen j := fun j _ =>
    (mem_Icc.mp (Fintype.mem_piFinset.mp hr j)).2
  have hcard : μ.card = ∑ j : Fin n, μ.rowLen j + μ.rowLen n := by
    rw [YoungDiagram.card_eq_sum_range_rowLen μ hμ, sum_range_succ, Fin.sum_univ_eq_sum_range]
  have hle : ∑ j : Fin n, r j ≤ ∑ j : Fin n, μ.rowLen j := sum_le_sum hr'
  rw [det_block_term, ← mul_assoc, prod_pow_eq_pow_sum, ← pow_add, sum_tsub_distrib _ hr', hcard]
  congr 2
  omega

/-- The staircase exponents `δ_j = N - 1 - j` are pairwise distinct.  Together with
`TauCeti.alternant_ne_zero_of_injective` this is what makes the Vandermonde alternant `a_δ`
nonzero, and so cancellable, over a domain. -/
theorem injective_staircase (N : ℕ) : Function.Injective fun j : Fin N => N - 1 - (j : ℕ) :=
  fun i j hij => by
    have := i.isLt
    have := j.isLt
    exact Fin.ext (by simp only at hij; omega)

/-- **Jacobi's bialternant formula.**  For a Young diagram `μ` with at most `N` rows, the Schur
polynomial `s_μ` in the alphabet `Fin N` times the Vandermonde alternant `a_δ`, `δ_j = N - 1 - j`,
is the alternant `a_{λ+δ}` of the row lengths `λ_j = μ.rowLen j` shifted by the staircase:
`s_μ · a_δ = a_{λ+δ}`.  This is the division-free form of `s_μ = a_{λ+δ} / a_δ`.

The row bound is necessary: for a taller shape `s_μ` vanishes, while the right-hand side, which
only sees the first `N` rows, need not. -/
theorem diagramSchurPoly_mul_alternant (N : ℕ) (μ : _root_.YoungDiagram) (hμ : μ.colLen 0 ≤ N) :
    diagramSchurPoly N R μ * alternant (Fin N) R (fun j => N - 1 - j) =
      alternant (Fin N) R fun j => μ.betaNumber N j := by
  induction N generalizing μ with
  | zero =>
    have hμ0 : μ = ⊥ := YoungDiagram.rowLen_injective (funext fun i => by
      rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hμ.trans (Nat.zero_le i)), YoungDiagram.rowLen_bot])
    subst hμ0
    simp [diagramSchurPoly_bot, alternant_def, YoungDiagram.betaNumber_def]
  | succ n ih =>
    -- The Vandermonde recursion: the branching rule for the alternant of the empty shape.
    have hvan : alternant (Fin (n + 1)) R (fun j => n - j) =
        (∏ i : Fin n, (X i.castSucc - X (Fin.last n))) *
          rename Fin.castSucc (alternant (Fin n) R fun j => n - 1 - j) := by
      have hshapes : YoungDiagram.interlacingShapes n ⊥ = {⊥} := by
        ext ν
        simp only [YoungDiagram.mem_interlacingShapes, mem_singleton]
        refine ⟨fun h => le_bot_iff.mp h.1.le, ?_⟩
        rintro rfl
        exact ⟨YoungDiagram.interlacedBy_iff.mpr fun i => by simp, by simp⟩
      simpa [hshapes, YoungDiagram.betaNumber_def] using
        alternant_eq_prod_mul_sum_interlacingShapes (R := R) n ⊥ (by simp)
    simp only [Nat.add_sub_cancel]
    rw [diagramSchurPoly_eq_sum_interlacingShapes, hvan,
      alternant_eq_prod_mul_sum_interlacingShapes n μ hμ, sum_mul, mul_sum]
    refine sum_congr rfl fun ν hν => ?_
    rw [← ih ν (YoungDiagram.mem_interlacingShapes.mp hν).2, map_mul]
    ring

/-- **Jacobi's bialternant formula for the increasing staircase.**  For a Young diagram `μ` with
at most `N` rows, the alternant of the increasing staircase `j ↦ j` times the Schur polynomial
`s_μ` in the alphabet `Fin N` is the alternant `a_{λ+δ}` of
`TauCeti.diagramSchurPoly_mul_alternant`, up to the sign of the reversal of `Fin N`, which turns
the increasing staircase into `δ`. -/
theorem alternant_fin_val_mul_diagramSchurPoly (N : ℕ) (μ : _root_.YoungDiagram)
    (hμ : μ.colLen 0 ≤ N) :
    alternant (Fin N) R (fun j => (j : ℕ)) * diagramSchurPoly N R μ =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) •
        alternant (Fin N) R fun j => μ.betaNumber N j := by
  have hrev : (fun i : Fin N => (Fin.rev i : ℕ)) = fun j : Fin N => N - 1 - (j : ℕ) := by
    ext i
    rw [Fin.val_rev]
    omega
  rw [← diagramSchurPoly_mul_alternant N μ hμ, ← hrev, alternant_rev_fin_val_eq_sign_smul,
    mul_smul_comm, smul_smul, Int.units_mul_self, one_smul, mul_comm]

/-- **Jacobi's bialternant formula for partitions.** In a finite alphabet `σ`, ordered by
`Fintype.equivFin σ`, the Schur polynomial of `μ` times the renamed staircase alternant equals
the renamed alternant of the beta-numbers of its Young diagram. -/
theorem schurPoly_mul_alternant {σ : Type*} [Fintype σ] {n : ℕ} (μ : n.Partition)
    (hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ Fintype.card σ) :
    schurPoly σ R μ *
        rename (Fintype.equivFin σ).symm
          (alternant (Fin (Fintype.card σ)) R (fun j => Fintype.card σ - 1 - j)) =
      rename (Fintype.equivFin σ).symm
        (alternant (Fin (Fintype.card σ)) R
          (fun j => (YoungDiagram.ofPartition μ).betaNumber (Fintype.card σ) j)) := by
  rw [schurPoly_eq_rename, ← map_mul,
    diagramSchurPoly_mul_alternant (Fintype.card σ) (YoungDiagram.ofPartition μ) hμ]

end TauCeti
