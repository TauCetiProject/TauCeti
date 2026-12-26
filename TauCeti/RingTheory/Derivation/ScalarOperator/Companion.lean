/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.ScalarOperator.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity

/-!
# The companion matrix of a scalar differential operator

Let `B` be a commutative ring with a derivation `D`. The companion matrix `A` of a monic
differential operator `L = Xⁿ + lₙ₋₁ Xⁿ⁻¹ + ⋯ + l₀`, with `n = m + 1`, has first row
`(lₙ₋₁, -lₙ₋₂, …, (-1)ⁿ⁻¹ l₀)`, ones on the subdiagonal and zeros elsewhere. The solutions of the
linear system `y' + A y = 0` are the vectors `((-1)ᵐ f⁽ᵐ⁾, …, -f', f)` with `L f = 0`. This file
shows that `L` is recovered from `A` by elimination (`Derivation.scalarOperator`). Here an operator
is called monic of degree `n` if its coefficient of `Xⁿ` is `1` and its higher coefficients vanish.

## Main definitions

* `Derivation.operatorCompanion D m L`: the companion matrix of order `m + 1` of an operator.

## Main results

* `Derivation.eliminationVector_rowCompanion`, `Derivation.scalarOperator_rowCompanion`: elimination
  for a companion matrix with any first row.
* `Derivation.scalarOperator_operatorCompanion`: elimination inverts the companion matrix.
* `Derivation.map_operatorCompanion`: the companion matrix is natural in the coefficient ring.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.2.5, equations (4.2-13) and (4.2-14).
-/

public noncomputable section

open TauCeti TauCeti.OreExtension Matrix
open scoped Matrix.Module

namespace Derivation

variable {R B : Type*} [CommSemiring R] [CommRing B] [Algebra R B] (D : Derivation R B B) {m : ℕ}

/-- The elimination vector of a companion matrix is `((-X)ᵐ, …, -X, 1)`. -/
theorem eliminationVector_rowCompanion (q : Fin (m + 1) → B) :
    D.eliminationVector (rowCompanion q) =
      fun j : Fin (m + 1) ↦ (-X : D.OperatorRing) ^ (j.rev : ℕ) := by
  refine (D.eq_eliminationVector (isUnitUpperHessenberg_rowCompanion q) (by simp)
    fun i ↦ ?_).symm
  rw [matrixConnection_apply, Finset.sum_eq_single_of_mem i.castSucc (Finset.mem_univ _)]
  · have : (i.castSucc.rev : ℕ) = i.succ.rev + 1 := by
      rw [Fin.val_rev, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    simp only [rowCompanion_apply_succ, ite_true, C_one, this, pow_succ', smul_eq_mul]
    simp
  · intro j _ hj
    simp [hj.symm]

/-- The scalar operator of the companion matrix with first row `q` is
`Xᵐ⁺¹ + ∑ⱼ (-1)ʲ qⱼ Xᵐ⁻ʲ`. -/
theorem scalarOperator_rowCompanion (q : Fin (m + 1) → B) :
    D.scalarOperator (rowCompanion q) =
      X ^ (m + 1) + ∑ j : Fin (m + 1), C ((-1) ^ (j : ℕ) * q j) * X ^ (j.rev : ℕ) := by
  rw [scalarOperator_def, eliminationVector_rowCompanion, matrixConnection_apply, mul_add,
    Finset.mul_sum]
  congr 1
  · rw [Fin.rev_zero, Fin.val_last, smul_eq_mul, neg_pow (X : D.OperatorRing),
      mul_neg_one_pow_mul, neg_one_pow_mul_neg_one_pow_mul, pow_succ']
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsign : (-1 : B) ^ m * (-1) ^ (j.rev : ℕ) = (-1) ^ (j : ℕ) := by
      simpa only [Fin.rev_add_cast] using neg_one_pow_add_mul_neg_one_pow (α := B) j.rev j
    rw [rowCompanion_apply_zero, smul_eq_mul, C_mul_neg_X_pow_eq_monomial, ← C_neg_one_pow,
      C_mul_monomial, C_mul_X_pow_eq_monomial]
    congr 1
    linear_combination q j * hsign

/-- The coefficients of the scalar operator of a companion matrix below the leading one. -/
theorem coeff_scalarOperator_rowCompanion (q : Fin (m + 1) → B) (j : Fin (m + 1)) :
    coeff (D.scalarOperator (rowCompanion q)) j.rev = (-1) ^ (j : ℕ) * q j := by
  rw [scalarOperator_rowCompanion, coeff_add, X_pow_eq_monomial, coeff_monomial,
    ite_eq_right j.rev.isLt.ne', zero_add]
  simp only [C_mul_X_pow_eq_monomial, finsetSum_coeff, coeff_monomial, ← Fin.ext_iff,
    Fin.rev_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable (m) in
/-- **The companion matrix of a scalar operator** `L = Xᵐ⁺¹ + ∑ lₖ Xᵏ`: the matrix of order `m + 1`
with first row `(lₘ, -lₘ₋₁, …, (-1)ᵐ l₀)` and ones on the subdiagonal. The solutions of the system
`y' + A y = 0` for this matrix are the vectors `((-1)ᵐ f⁽ᵐ⁾, …, -f', f)` with `L f = 0`. -/
def operatorCompanion (L : D.OperatorRing) : Matrix (Fin (m + 1)) (Fin (m + 1)) B :=
  rowCompanion fun j ↦ (-1) ^ (j : ℕ) * coeff L j.rev

variable (m) in
theorem operatorCompanion_def (L : D.OperatorRing) :
    D.operatorCompanion m L = rowCompanion fun j ↦ (-1) ^ (j : ℕ) * coeff L j.rev :=
  (rfl)

variable (m) in
theorem isUnitUpperHessenberg_operatorCompanion (L : D.OperatorRing) :
    (D.operatorCompanion m L).IsUnitUpperHessenberg :=
  isUnitUpperHessenberg_rowCompanion _

variable (m) in
@[simp]
theorem trace_operatorCompanion (L : D.OperatorRing) :
    (D.operatorCompanion m L).trace = coeff L m := by
  rw [operatorCompanion_def, trace, Fin.sum_univ_succ]
  simp [Matrix.rowCompanion_apply]

variable (m) {D} in
/-- The companion matrix of a scalar operator is natural in the coefficient ring. -/
theorem map_operatorCompanion {R' B' : Type*} [CommSemiring R'] [CommRing B']
    [Algebra R' B'] {D' : Derivation R' B' B'} (φ : B →+* B') (hφ : ∀ b, φ (D b) = D' (φ b))
    (L : D.OperatorRing) :
    (D.operatorCompanion m L).map φ = D'.operatorCompanion m (OperatorRing.map φ hφ L) := by
  rw [operatorCompanion_def, operatorCompanion_def, map_rowCompanion _ (map_zero φ) (map_one φ)]
  congr 1
  ext j
  simp

/-- **Elimination inverts the companion matrix.** Every monic operator `L` of degree `m + 1` is the
scalar operator of its companion matrix. -/
theorem scalarOperator_operatorCompanion {L : D.OperatorRing} (hdeg : L.natDegree ≤ m + 1)
    (hL : coeff L (m + 1) = 1) : D.scalarOperator (D.operatorCompanion m L) = L := by
  ext k
  rcases Nat.lt_or_ge m k with hk | hk
  · rw [D.coeff_scalarOperator _ hk]
    split_ifs with h
    · rw [h, hL]
    · exact (natDegree_le_iff.1 hdeg k (by omega)).symm
  · obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 1), (j.rev : ℕ) = k := ⟨Fin.rev ⟨k, by omega⟩, by simp⟩
    rw [operatorCompanion_def, coeff_scalarOperator_rowCompanion, neg_one_pow_mul_neg_one_pow_mul]

end Derivation
