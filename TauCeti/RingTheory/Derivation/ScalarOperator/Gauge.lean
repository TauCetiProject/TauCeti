/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Matrix.UpperTriangular
public import TauCeti.RingTheory.Derivation.ScalarOperator.Companion
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity
import TauCeti.RingTheory.Derivation.CyclicVector

/-!
# Gauge classes of Hessenberg matrices and scalar differential operators

Let `B` be a commutative ring with a derivation `D`. A matrix `g : GL n B` acts on connection
matrices by the gauge transformation `A ↦ g A g⁻¹ - (Dg) g⁻¹`. If `g` is upper unitriangular, it
preserves the unit upper Hessenberg matrices, those with ones on the subdiagonal and zeros below it.
This file shows that the scalar differential operator `L` obtained by elimination from the system
`y' + A y = 0` (`Derivation.scalarOperator`) classifies the unit upper Hessenberg matrices of order
`n = m + 1` up to upper unitriangular gauge transformations:

* gauge equivalent matrices have the same operator, because the last coordinate of `g y` is that
  of `y`;
* two matrices with the same operator are related by exactly one upper unitriangular gauge
  transformation;
* every monic operator `L = Xⁿ + lₙ₋₁ Xⁿ⁻¹ + ⋯ + l₀` occurs, for the companion matrix with first row
  `(lₙ₋₁, -lₙ₋₂, …, (-1)ⁿ⁻¹ l₀)` and ones on the subdiagonal
  (`Derivation.scalarOperator_operatorCompanion`).

The coefficient `lₙ₋₁` is the trace of the matrix (`Derivation.coeff_scalarOperator_eq_trace`), so
that the matrices of trace zero correspond to the operators without a term of degree `n - 1`. No
assumption on `B` is needed. Here an operator is called monic of degree `n` if its coefficient of
`Xⁿ` is `1` and its higher coefficients vanish, so that its degree is exactly `n` if `B` is
nontrivial.

## Main results

* `Derivation.scalarOperator_matrixGauge`: the scalar operator of a unit upper Hessenberg matrix is
  invariant under upper unitriangular gauge transformations.
* `Derivation.existsUnique_matrixGauge_eq`, `Derivation.exists_matrixGauge_eq_iff`: the scalar
  operator determines the gauge class, and there are no automorphisms.
* `Derivation.existsUnique_matrixGauge_eq_operatorCompanion`: the companion normal form.
* `Derivation.exists_isUnitUpperHessenberg_matrixGauge`: over a field of characteristic zero with a
  nonzero derivation, every connection matrix is gauge equivalent to a unit upper Hessenberg one.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.2.5, equations (4.2-13) and (4.2-14).
-/

public noncomputable section

open TauCeti TauCeti.OreExtension Matrix
open scoped Matrix.Module

namespace Derivation

variable {R B : Type*} [CommSemiring R] [CommRing B] [Algebra R B] (D : Derivation R B B)

/-! ### Invariance of the scalar operator -/

section Invariance

variable {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}

/-- An upper unitriangular gauge transformation transforms the elimination vector of a unit upper
Hessenberg matrix by matrix multiplication. -/
theorem eliminationVector_matrixGauge {g : GL (Fin (m + 1)) B}
    (hg : g ∈ upperUnitriangularGroup (Fin (m + 1)) B) (hA : A.IsUnitUpperHessenberg) :
    D.eliminationVector (D.matrixGauge g A) =
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) B).map (C : B → D.OperatorRing) •
        D.eliminationVector A := by
  have hg' := UpperUnitriangularGroup.mem_iff.1 hg
  have h0 {i j : Fin (m + 1)} (hij : j < i) :
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) B) i j = 0 := hg'.isUpperTriangular hij
  refine (D.eq_eliminationVector (D.isUnitUpperHessenberg_matrixGauge hg hA) ?_ fun i ↦ ?_).symm
  · rw [Matrix.Module.smul_apply, Finset.sum_eq_single_of_mem (Fin.last m) (Finset.mem_univ _)]
    · simp [hg'.apply_diag]
    · intro j _ hj
      rw [map_apply, h0 (Fin.lt_last_iff_ne_last.2 hj), map_zero, zero_smul]
  · rw [matrixConnection_matrixGauge, D.matrixConnection_eliminationVector hA]
    simp [Pi.single_apply, h0 i.succ_pos]

/-- **Gauge invariance of the scalar operator.** For a unit upper Hessenberg matrix `A`, the scalar
operator is invariant under upper unitriangular gauge transformations. -/
theorem scalarOperator_matrixGauge {g : GL (Fin (m + 1)) B}
    (hg : g ∈ upperUnitriangularGroup (Fin (m + 1)) B) (hA : A.IsUnitUpperHessenberg) :
    D.scalarOperator (D.matrixGauge g A) = D.scalarOperator A := by
  rw [scalarOperator_def, D.eliminationVector_matrixGauge hg hA, matrixConnection_matrixGauge,
    D.matrixConnection_eliminationVector hA]
  simp [Pi.single_apply, (UpperUnitriangularGroup.mem_iff.1 hg).apply_diag]

/-- A matrix `N` over `B` is determined by the vector `N P`, where `P = (P₀, …, Pₘ)` is the
elimination vector of `A`. In other words, the operators `Pᵢ` are linearly independent over `B`. -/
theorem map_C_smul_eliminationVector_injective (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    Function.Injective fun N : Matrix (Fin (m + 1)) (Fin (m + 1)) B ↦
      N.map (C : B → D.OperatorRing) • D.eliminationVector A := by
  intro N N' h
  -- `Pᵢ` has degree at most `m - i`, and its coefficient in that degree is a sign
  ext i j
  refine sub_eq_zero.1 (forall_eq_zero_of_sum_mul_eq_zero
    (of fun k l : Fin (m + 1) ↦ coeff (D.eliminationVector A k) l.rev) OrderDual.toDual
    (fun k ↦ ?_) (fun k l hkl hne ↦ ?_) (fun j ↦ N i j - N' i j) (fun l ↦ ?_) j)
  · rw [of_apply, D.coeff_eliminationVector_rev]
    exact (isUnit_one.neg.pow _).isRegular.right
  · have hlt : (l : ℕ) < k := Fin.lt_def.1 (lt_of_le_of_ne (OrderDual.toDual_le_toDual.1 hkl) hne)
    rw [of_apply, D.coeff_eliminationVector_of_lt A (by rw [Fin.val_rev]; omega)]
  · have := congr(coeff ($h i) l.rev)
    simp only [Matrix.Module.smul_apply, smul_eq_mul, map_apply, finsetSum_coeff,
      coeff_C_mul] at this
    simp only [of_apply, sub_mul, Finset.sum_sub_distrib, this, sub_self]

end Invariance

/-! ### The normal form -/

section NormalForm

variable {m : ℕ} {A A' : Matrix (Fin (m + 1)) (Fin (m + 1)) B}

/-- The coefficients of the elimination operators `Pᵢ` in the family `(-X)ᵐ, …, -X, 1` form an
upper unitriangular matrix. -/
theorem exists_eliminationVector_eq (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    ∃ g ∈ upperUnitriangularGroup (Fin (m + 1)) B, D.eliminationVector A =
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) B).map (C : B → D.OperatorRing) •
        fun j : Fin (m + 1) ↦ (-X : D.OperatorRing) ^ (j.rev : ℕ) := by
  have hU : (of fun i j : Fin (m + 1) ↦ (-1) ^ (j.rev : ℕ) *
      coeff (D.eliminationVector A i) j.rev).IsUpperUnitriangular := by
    refine (isUpperUnitriangular_iff _).2 ⟨fun i j (hij : j < i) ↦ ?_, fun i ↦ ?_⟩
    · have := Fin.lt_def.1 hij
      rw [of_apply, D.coeff_eliminationVector_of_lt A (by rw [Fin.val_rev]; omega), mul_zero]
    · rw [of_apply, D.coeff_eliminationVector_rev, neg_one_pow_mul_neg_one_pow]
  refine ⟨hU.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU, funext fun i ↦ ?_⟩
  have hdeg (k : ℕ) (hk : m + 1 ≤ k) : coeff (D.eliminationVector A i) k = 0 :=
    D.coeff_eliminationVector_of_lt A (by omega)
  rw [Matrix.Module.smul_apply, hU.coe_toGL]
  conv_lhs => rw [eq_sum_fin_monomial hdeg, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.revPerm_apply, map_apply, of_apply, smul_eq_mul, C_mul_neg_X_pow_eq_monomial]
  congr 1
  linear_combination -coeff (D.eliminationVector A i) j.rev *
    neg_one_pow_mul_neg_one_pow (α := B) (j.rev : ℕ)

/-- A unit upper Hessenberg matrix is determined by its elimination vector and its scalar
operator. -/
theorem eq_of_eliminationVector_eq_of_scalarOperator_eq (hA : A.IsUnitUpperHessenberg)
    (hA' : A'.IsUnitUpperHessenberg) (hP : D.eliminationVector A = D.eliminationVector A')
    (hL : D.scalarOperator A = D.scalarOperator A') : A = A' := by
  have h := D.matrixConnection_eliminationVector hA
  rw [hL, ← D.matrixConnection_eliminationVector hA', matrixConnection_def, matrixConnection_def,
    hP, add_right_inj] at h
  exact D.map_C_smul_eliminationVector_injective A' h

/-- **Gauge classes are determined by the scalar operator.** Two unit upper Hessenberg connection
matrices with the same scalar operator are related by a unique upper unitriangular gauge
transformation. -/
theorem existsUnique_matrixGauge_eq (hA : A.IsUnitUpperHessenberg)
    (hA' : A'.IsUnitUpperHessenberg) (h : D.scalarOperator A = D.scalarOperator A') :
    ∃! g : GL (Fin (m + 1)) B,
      g ∈ upperUnitriangularGroup (Fin (m + 1)) B ∧ D.matrixGauge g A = A' := by
  obtain ⟨u, hu, hPu⟩ := D.exists_eliminationVector_eq A
  obtain ⟨u', hu', hPu'⟩ := D.exists_eliminationVector_eq A'
  have hg : u' * u⁻¹ ∈ upperUnitriangularGroup (Fin (m + 1)) B := mul_mem hu' (inv_mem hu)
  have hP : (u' * u⁻¹ : GL (Fin (m + 1)) B).val.map (C : B → D.OperatorRing) •
      D.eliminationVector A = D.eliminationVector A' := by
    rw [hPu, hPu', ← mul_smul, ← coe_CRingHom, ← Matrix.map_mul]
    simp
  refine ⟨u' * u⁻¹, ⟨hg, ?_⟩, ?_⟩
  · refine D.eq_of_eliminationVector_eq_of_scalarOperator_eq
      (D.isUnitUpperHessenberg_matrixGauge hg hA) hA' ?_ ?_
    · rw [D.eliminationVector_matrixGauge hg hA, hP]
    · rw [D.scalarOperator_matrixGauge hg hA, h]
  · rintro g ⟨hgN, rfl⟩
    refine Units.ext (D.map_C_smul_eliminationVector_injective A ?_)
    exact (D.eliminationVector_matrixGauge hgN hA).symm.trans hP.symm

/-- Two unit upper Hessenberg connection matrices are related by an upper unitriangular gauge
transformation if and only if they have the same scalar operator. -/
theorem exists_matrixGauge_eq_iff (hA : A.IsUnitUpperHessenberg)
    (hA' : A'.IsUnitUpperHessenberg) :
    (∃ g ∈ upperUnitriangularGroup (Fin (m + 1)) B, D.matrixGauge g A = A') ↔
      D.scalarOperator A = D.scalarOperator A' := by
  refine ⟨?_, fun h ↦ (D.existsUnique_matrixGauge_eq hA hA' h).exists⟩
  rintro ⟨g, hg, rfl⟩
  exact (D.scalarOperator_matrixGauge hg hA).symm

/-- **The normal form.** Every unit upper Hessenberg connection matrix is carried to the companion
matrix of its scalar operator by a unique upper unitriangular gauge transformation. -/
theorem existsUnique_matrixGauge_eq_operatorCompanion (hA : A.IsUnitUpperHessenberg) :
    ∃! g : GL (Fin (m + 1)) B, g ∈ upperUnitriangularGroup (Fin (m + 1)) B ∧
      D.matrixGauge g A = D.operatorCompanion m (D.scalarOperator A) :=
  D.existsUnique_matrixGauge_eq hA (D.isUnitUpperHessenberg_operatorCompanion m _)
    (D.scalarOperator_operatorCompanion (D.natDegree_scalarOperator_le A)
      (D.coeff_scalarOperator_succ A)).symm

end NormalForm

/-! ### Cyclic vectors -/

section CyclicVector

variable {R K : Type*} [CommRing R] [Field K] [CharZero K] [Algebra R K] {D : Derivation R K K}

/-- **The cyclic-vector theorem for connection matrices.** Over a field `K` of characteristic zero
with a nonzero derivation, every connection matrix is gauge equivalent to a unit upper Hessenberg
matrix. The gauge transformation is the inverse of the matrix with columns `v, ∇ v, …, ∇ⁿ⁻¹ v`, for
a cyclic vector `v` of the connection operator `∇ = D + A` (`TauCeti.exists_cyclicVector`). -/
theorem exists_isUnitUpperHessenberg_matrixGauge (hD : D ≠ 0) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ g : GL (Fin n) K, (D.matrixGauge g A).IsUnitUpperHessenberg := by
  let _ : Differential K := ⟨D.restrictScalars ℤ⟩
  obtain ⟨v, hv⟩ := exists_cyclicVector (F := K) (V := Fin n → K)
    (fun h ↦ hD (Derivation.ext fun x ↦ congr($h x))) (D.matrixConnection A)
    ⟨D.matrixConnection_smul A⟩
  rw [Module.finrank_fin_fun] at hv
  obtain ⟨g, hg⟩ := linearIndependent_col_iff_isUnit (A := (of fun j : Fin n ↦
    (D.matrixConnection A)^[j] v)ᵀ).1 hv
  have key (i j : Fin n) (h : (j : ℕ) + 1 < n) :
      D.matrixGauge g⁻¹ A i j = (1 : Matrix (Fin n) (Fin n) K) i ⟨j + 1, h⟩ := by
    refine D.matrixGauge_inv_apply_of_matrixConnection_col ?_ i
    rw [hg]
    exact (Function.iterate_succ_apply' _ _ _).symm
  refine ⟨g⁻¹, ?_⟩
  obtain _ | m := n
  · exact isUnitUpperHessenberg_iff.2
      ⟨isUpperHessenberg_fin_iff.2 fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  refine isUnitUpperHessenberg_fin_succ_iff.2
    ⟨isUpperHessenberg_fin_iff.2 fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · rw [key i j (by omega), Matrix.one_apply_ne (Fin.ne_of_val_ne (by simp; omega))]
  · rw [key _ _ (by simp)]
    exact Matrix.one_apply_eq _

end CyclicVector

end Derivation
