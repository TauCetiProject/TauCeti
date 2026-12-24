/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Companion.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.RingTheory.Derivation.ScalarOperator.Basic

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
  `(lₙ₋₁, -lₙ₋₂, …, (-1)ⁿ⁻¹ l₀)` and ones on the subdiagonal.

The coefficient `lₙ₋₁` is the trace of the matrix (`Derivation.coeff_scalarOperator_eq_trace`), so
that the matrices of trace zero correspond to
the operators without a term of degree `n - 1`. No assumption on `B` is needed.

## Main definitions

* `Derivation.operatorCompanion D m L`: the companion matrix of order `m + 1` of an operator.

## Main results

* `Derivation.trace_matrixGauge`, `Derivation.matrixGauge_apply_succ`: the trace and the subdiagonal
  entries of a gauge transform by an upper triangular matrix.
* `Derivation.scalarOperator_matrixGauge`: gauge invariance of the scalar operator.
* `Derivation.existsUnique_matrixGauge_eq`, `Derivation.exists_matrixGauge_eq_iff`: the scalar
  operator determines the gauge class, and there are no automorphisms.
* `Derivation.scalarOperator_operatorCompanion`: elimination inverts the companion matrix.
* `Derivation.existsUnique_matrixGauge_eq_operatorCompanion`: the companion normal form.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.2.5, equations (4.2-13) and (4.2-14).
-/

public noncomputable section

open TauCeti TauCeti.OreExtension Matrix
open scoped Matrix.Module

namespace Derivation

/-! ### Upper triangular gauge transformations -/

section Triangular

variable {R B : Type*} [CommSemiring R] [CommRing B] [Algebra R B] (D : Derivation R B B)
  {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The right logarithmic derivative of an upper triangular matrix is upper triangular. -/
theorem isUpperTriangular_matrixRightLogDeriv {g : GL ι B} (hg : g ∈ upperTriangularGroup ι B) :
    (D.matrixRightLogDeriv g).IsUpperTriangular := by
  rw [matrixRightLogDeriv_def]
  exact BlockTriangular.mul
    (BlockTriangular.map D (UpperTriangularGroup.mem_iff.1 hg))
    (UpperTriangularGroup.mem_iff.1 (inv_mem hg))

/-- The diagonal entries of the right logarithmic derivative of an upper triangular matrix are the
logarithmic derivatives of its diagonal entries. -/
theorem matrixRightLogDeriv_apply_self (g : upperTriangularGroup ι B) (i : ι) :
    D.matrixRightLogDeriv g i i =
      D (UpperTriangularGroup.diag g i) * ↑(UpperTriangularGroup.diag g i)⁻¹ := by
  have h := congrFun (IsUpperTriangular.diag_mul
    (D.isUpperTriangular_matrixRightLogDeriv g.property)
    (UpperTriangularGroup.isUpperTriangular g)) i
  rw [matrixRightLogDeriv_mul_coe] at h
  rw [Units.eq_mul_inv_iff_mul_eq, UpperTriangularGroup.diag_apply_val]
  simpa using h.symm

/-- The trace of a connection matrix changes under an upper triangular gauge transformation by the
logarithmic derivatives of its diagonal entries. -/
theorem trace_matrixGauge (g : upperTriangularGroup ι B) (A : Matrix ι ι B) :
    (D.matrixGauge g A).trace = A.trace -
      ∑ i, D (UpperTriangularGroup.diag g i) * ↑(UpperTriangularGroup.diag g i)⁻¹ := by
  rw [matrixGauge_eq_conj_sub_matrixRightLogDeriv, trace_sub, trace_mul_comm, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]
  simp only [trace, diag_apply, matrixRightLogDeriv_apply_self]

/-- The trace of a connection matrix is invariant under upper unitriangular gauge
transformations. -/
theorem trace_matrixGauge_of_mem_upperUnitriangularGroup {g : GL ι B}
    (hg : g ∈ upperUnitriangularGroup ι B) (A : Matrix ι ι B) :
    (D.matrixGauge g A).trace = A.trace := by
  have hg' := UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hg
  have hd := (UpperTriangularGroup.diag_eq_one_iff (g := ⟨g, hg'⟩)).2 hg
  simpa [hd] using D.trace_matrixGauge ⟨g, hg'⟩ A

variable [SuccOrder ι]

/-- Upper triangular gauge transformations preserve upper Hessenberg connection matrices. -/
theorem isUpperHessenberg_matrixGauge {g : GL ι B} (hg : g ∈ upperTriangularGroup ι B)
    {A : Matrix ι ι B} (hA : A.IsUpperHessenberg) : (D.matrixGauge g A).IsUpperHessenberg := by
  rw [matrixGauge_eq_conj_sub_matrixRightLogDeriv]
  exact (((UpperTriangularGroup.mem_iff.1 hg).mul_isUpperHessenberg hA).mul_isUpperTriangular
    (UpperTriangularGroup.mem_iff.1 (inv_mem hg))).sub
      (D.isUpperTriangular_matrixRightLogDeriv hg).isUpperHessenberg

/-- Upper triangular gauge transformations rescale the subdiagonal entries of an upper Hessenberg
connection matrix by the quotients of consecutive diagonal entries. -/
theorem matrixGauge_apply_succ (g : upperTriangularGroup ι B) {A : Matrix ι ι B}
    (hA : A.IsUpperHessenberg) {j : ι} (hj : ¬IsMax j) :
    D.matrixGauge g A (Order.succ j) j =
      ↑(UpperTriangularGroup.diag g (Order.succ j) * (UpperTriangularGroup.diag g j)⁻¹) *
        A (Order.succ j) j := by
  have hg := UpperTriangularGroup.isUpperTriangular g
  have hinv : (↑(g : GL ι B)⁻¹ : Matrix ι ι B) j j = ↑(UpperTriangularGroup.diag g j)⁻¹ :=
    (UpperTriangularGroup.diag_apply_val g⁻¹ j).symm.trans (by rw [map_inv, Pi.inv_apply])
  rw [matrixGauge_eq_conj_sub_matrixRightLogDeriv, Matrix.sub_apply,
    (hg.mul_isUpperHessenberg hA).mul_apply_succ
      (UpperTriangularGroup.mem_iff.1 (inv_mem g.property)) hj,
    hg.mul_apply_succ hA, show D.matrixRightLogDeriv g (Order.succ j) j = 0 from
      D.isUpperTriangular_matrixRightLogDeriv g.property (Order.lt_succ_of_not_isMax hj), sub_zero,
    hinv, Units.val_mul, UpperTriangularGroup.diag_apply_val, mul_right_comm]

/-- Upper unitriangular gauge transformations preserve unit upper Hessenberg connection
matrices. -/
theorem isUnitUpperHessenberg_matrixGauge {g : GL ι B} (hg : g ∈ upperUnitriangularGroup ι B)
    {A : Matrix ι ι B} (hA : A.IsUnitUpperHessenberg) :
    (D.matrixGauge g A).IsUnitUpperHessenberg := by
  have hg' := UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hg
  have hd := (UpperTriangularGroup.diag_eq_one_iff (g := ⟨g, hg'⟩)).2 hg
  refine isUnitUpperHessenberg_iff.2
    ⟨D.isUpperHessenberg_matrixGauge hg' hA.isUpperHessenberg, fun j hj ↦ ?_⟩
  rw [D.matrixGauge_apply_succ ⟨g, hg'⟩ hA.isUpperHessenberg hj, hd, hA.apply_succ hj]
  simp

end Triangular

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (D : Derivation R B B)

/-! ### Invariance of the scalar operator -/

section Invariance

variable {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}

/-- An upper unitriangular gauge transformation transforms the elimination vector by matrix
multiplication. -/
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

/-- **Gauge invariance of the scalar operator** under upper unitriangular gauge transformations. -/
theorem scalarOperator_matrixGauge {g : GL (Fin (m + 1)) B}
    (hg : g ∈ upperUnitriangularGroup (Fin (m + 1)) B) (hA : A.IsUnitUpperHessenberg) :
    D.scalarOperator (D.matrixGauge g A) = D.scalarOperator A := by
  rw [scalarOperator_def, D.eliminationVector_matrixGauge hg hA, matrixConnection_matrixGauge,
    D.matrixConnection_eliminationVector hA]
  simp [Pi.single_apply, (UpperUnitriangularGroup.mem_iff.1 hg).apply_diag, ← mul_assoc, ← pow_add]

/-- The elimination operators `P₀, …, Pₘ` are linearly independent over `B`, because their degrees
are `m, …, 0` and their leading coefficients are signs. -/
theorem map_C_smul_eliminationVector_injective (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    Function.Injective fun N : Matrix (Fin (m + 1)) (Fin (m + 1)) B ↦
      N.map (C : B → D.OperatorRing) • D.eliminationVector A := by
  intro N N' h
  ext i j
  refine sub_eq_zero.1 (forall_eq_zero_of_sum_mul_eq_zero
    (of fun k l : Fin (m + 1) ↦ coeff (D.eliminationVector A k) l.rev) OrderDual.toDual
    (fun k ↦ ?_) (fun k l hkl hne ↦ ?_) (fun j ↦ N i j - N' i j) (fun l ↦ ?_) j)
  · rw [of_apply, D.coeff_eliminationVector A k (by simp; omega), ite_eq_left (by simp; omega)]
    exact (isUnit_one.neg.pow _).isRegular.right
  · have hlt : (l : ℕ) < k := Fin.lt_def.1 (lt_of_le_of_ne (OrderDual.toDual_le_toDual.1 hkl) hne)
    rw [of_apply, D.coeff_eliminationVector A k (by simp; omega), ite_eq_right (by simp; omega)]
  · have := congr(coeff ($h i) l.rev)
    simp only [Matrix.Module.smul_apply, smul_eq_mul, map_apply, finsetSum_coeff,
      coeff_C_mul] at this
    simp only [of_apply, sub_mul, Finset.sum_sub_distrib, this, sub_self]

end Invariance

/-! ### The normal form -/

section NormalForm

variable {m : ℕ} {A A' : Matrix (Fin (m + 1)) (Fin (m + 1)) B}

private theorem neg_X_pow (k : ℕ) :
    (-X : D.OperatorRing) ^ k = C ((-1) ^ k) * X ^ k := by
  rw [neg_pow, OperatorRing.C_neg_one_pow]

private theorem coeff_sum_C_mul_X_pow (c : Fin (m + 1) → B) (l : Fin (m + 1)) :
    coeff (∑ j : Fin (m + 1), C (c j) * (X : D.OperatorRing) ^ (j.rev : ℕ)) l.rev = c l := by
  simp only [C_mul_X_pow_eq_monomial, finsetSum_coeff, coeff_monomial, ← Fin.ext_iff,
    Fin.rev_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem coeff_sum_C_mul_X_pow_of_lt (c : Fin (m + 1) → B) {k : ℕ} (hk : m < k) :
    coeff (∑ j : Fin (m + 1), C (c j) * (X : D.OperatorRing) ^ (j.rev : ℕ)) k = 0 := by
  simp only [C_mul_X_pow_eq_monomial, finsetSum_coeff, coeff_monomial]
  exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by simp; omega)

/-- The coefficients of the elimination operators `Pᵢ` in the family `(-X)ᵐ, …, -X, 1` form an
upper unitriangular matrix. -/
theorem exists_eliminationVector_eq (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    ∃ g ∈ upperUnitriangularGroup (Fin (m + 1)) B, D.eliminationVector A =
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) B).map (C : B → D.OperatorRing) •
        fun j : Fin (m + 1) ↦ (-X : D.OperatorRing) ^ (j.rev : ℕ) := by
  have hU : (of fun i j : Fin (m + 1) ↦ (-1) ^ (j.rev : ℕ) *
      coeff (D.eliminationVector A i) j.rev).IsUpperUnitriangular := by
    refine (isUpperUnitriangular_iff _).2 ⟨fun i j (hij : j < i) ↦ ?_, fun i ↦ ?_⟩
    · rw [of_apply, D.coeff_eliminationVector A i (by simp; omega),
        ite_eq_right (by simp; omega), mul_zero]
    · rw [of_apply, D.coeff_eliminationVector A i (by simp; omega), ite_eq_left (by simp; omega),
        ← mul_pow]
      simp
  refine ⟨hU.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU, funext fun i ↦ ?_⟩
  have hsum : (∑ j : Fin (m + 1), C (coeff (D.eliminationVector A i) j.rev) *
      (X : D.OperatorRing) ^ (j.rev : ℕ)) = D.eliminationVector A i := by
    ext k
    rcases Nat.lt_or_ge m k with hk | hk
    · rw [D.coeff_sum_C_mul_X_pow_of_lt _ hk, D.coeff_eliminationVector A i (by omega),
        ite_eq_right (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 1), (j.rev : ℕ) = k := ⟨Fin.rev ⟨k, by omega⟩, by simp⟩
      exact D.coeff_sum_C_mul_X_pow _ j
  rw [Matrix.Module.smul_apply, hU.coe_toGL, ← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_apply, of_apply, smul_eq_mul, neg_X_pow, ← mul_assoc, ← C_mul, mul_right_comm, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]

/-- A unit upper Hessenberg matrix is determined by its elimination vector and its scalar
operator. -/
theorem eq_of_eliminationVector_eq (hA : A.IsUnitUpperHessenberg)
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
  refine ⟨u' * u⁻¹, ⟨hg, ?_⟩, ?_⟩
  · refine D.eq_of_eliminationVector_eq (D.isUnitUpperHessenberg_matrixGauge hg hA) hA' ?_ ?_
    · rw [D.eliminationVector_matrixGauge hg hA, hPu, hPu', ← mul_smul, ← OperatorRing.map_C_mul]
      simp
    · rw [D.scalarOperator_matrixGauge hg hA, h]
  · rintro g ⟨hgN, hgA⟩
    have h1 := D.eliminationVector_matrixGauge hgN hA
    have h2 : (u' * u⁻¹ : GL (Fin (m + 1)) B).val = g := by
      refine D.map_C_smul_eliminationVector_injective A ?_
      beta_reduce
      rw [← h1, hgA, hPu, hPu', ← mul_smul, ← OperatorRing.map_C_mul, Units.val_mul, mul_assoc,
        Units.inv_mul, mul_one]
    exact (Units.ext h2).symm

/-- Two unit upper Hessenberg connection matrices are related by an upper unitriangular gauge
transformation if and only if they have the same scalar operator. -/
theorem exists_matrixGauge_eq_iff (hA : A.IsUnitUpperHessenberg)
    (hA' : A'.IsUnitUpperHessenberg) :
    (∃ g ∈ upperUnitriangularGroup (Fin (m + 1)) B, D.matrixGauge g A = A') ↔
      D.scalarOperator A = D.scalarOperator A' := by
  refine ⟨?_, fun h ↦ (D.existsUnique_matrixGauge_eq hA hA' h).exists⟩
  rintro ⟨g, hg, rfl⟩
  exact (D.scalarOperator_matrixGauge hg hA).symm

/-- The elimination vector of a companion matrix is `((-X)ᵐ, …, -X, 1)`. -/
theorem eliminationVector_rowCompanion (q : Fin (m + 1) → B) :
    D.eliminationVector (rowCompanion q) =
      fun j : Fin (m + 1) ↦ (-X : D.OperatorRing) ^ (j.rev : ℕ) := by
  refine (D.eq_eliminationVector (isUnitUpperHessenberg_rowCompanion q) (by simp)
    fun i ↦ ?_).symm
  rw [matrixConnection_apply, Finset.sum_eq_single_of_mem i.castSucc (Finset.mem_univ _)]
  · have : (i.castSucc.rev : ℕ) = i.succ.rev + 1 := by simp; omega
    simp only [rowCompanion_apply_succ, ite_true, C_one, this, pow_succ', smul_eq_mul]
    simp
  · intro j _ hj
    simp [hj.symm]

/-- The scalar operator of the companion matrix with first row `q` is
`Xᵐ⁺¹ + ∑ⱼ (-1)ʲ qⱼ Xᵐ⁻ʲ`. -/
theorem scalarOperator_rowCompanion (q : Fin (m + 1) → B) :
    D.scalarOperator (rowCompanion q) =
      X ^ (m + 1) + ∑ j : Fin (m + 1), C ((-1) ^ (j : ℕ) * q j) * X ^ (j.rev : ℕ) := by
  have hsign (j : Fin (m + 1)) :
      (-1 : B) ^ m * (q j * (-1) ^ (j.rev : ℕ)) = (-1) ^ (j : ℕ) * q j := by
    rw [mul_left_comm, ← pow_add, show m + j.rev = j + 2 * j.rev by simp; omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one, mul_comm]
  rw [scalarOperator_def, eliminationVector_rowCompanion, matrixConnection_apply, mul_add,
    Finset.mul_sum]
  congr 1
  · rw [Fin.rev_zero, Fin.val_last, neg_pow (X : D.OperatorRing), smul_eq_mul,
      ((Commute.neg_one_right (X : D.OperatorRing)).pow_right m).left_comm, ← mul_assoc,
      ← pow_add, (Even.add_self m).neg_one_pow, one_mul, pow_succ']
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rowCompanion_apply_zero, neg_X_pow, smul_eq_mul, ← OperatorRing.C_neg_one_pow,
      ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, mul_assoc, hsign]

/-- The coefficients of the scalar operator of a companion matrix below the leading one. -/
theorem coeff_scalarOperator_rowCompanion (q : Fin (m + 1) → B) (j : Fin (m + 1)) :
    coeff (D.scalarOperator (rowCompanion q)) j.rev = (-1) ^ (j : ℕ) * q j := by
  rw [scalarOperator_rowCompanion, coeff_add, D.coeff_sum_C_mul_X_pow, X_pow_eq_monomial,
    coeff_monomial, ite_eq_right (by simp; omega), zero_add]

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
    rw [operatorCompanion_def, coeff_scalarOperator_rowCompanion, ← mul_assoc, ← mul_pow]
    simp

/-- **The normal form.** Every unit upper Hessenberg connection matrix is carried to the companion
matrix of its scalar operator by a unique upper unitriangular gauge transformation. -/
theorem existsUnique_matrixGauge_eq_operatorCompanion (hA : A.IsUnitUpperHessenberg) :
    ∃! g : GL (Fin (m + 1)) B, g ∈ upperUnitriangularGroup (Fin (m + 1)) B ∧
      D.matrixGauge g A = D.operatorCompanion m (D.scalarOperator A) :=
  D.existsUnique_matrixGauge_eq hA (D.isUnitUpperHessenberg_operatorCompanion m _)
    (D.scalarOperator_operatorCompanion (D.natDegree_scalarOperator_le A)
      (D.coeff_scalarOperator_succ A)).symm

end NormalForm

end Derivation
