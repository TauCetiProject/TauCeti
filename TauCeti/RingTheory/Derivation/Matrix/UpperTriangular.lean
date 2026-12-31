/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
public import TauCeti.RingTheory.Derivation.Matrix.Basic
import TauCeti.RingTheory.Derivation.Determinant

/-!
# Upper triangular gauge transformations of connection matrices

Let `B` be a commutative ring with a derivation `D`. A matrix `g : GL n B` acts on connection
matrices by the gauge transformation `A ↦ g A g⁻¹ - (Dg) g⁻¹` (`Derivation.matrixGauge`). This file
describes the action of upper triangular matrices `g`. The right logarithmic derivative `(Dg) g⁻¹`
is then upper triangular, with the logarithmic derivatives of the diagonal entries of `g` on its
diagonal, so the action preserves the upper Hessenberg matrices and rescales their subdiagonal
entries. Upper unitriangular matrices preserve the trace and the unit upper Hessenberg matrices.

## Main results

* `Derivation.isUpperTriangular_matrixRightLogDeriv`, `Derivation.matrixRightLogDeriv_apply_self`:
  the right logarithmic derivative of an upper triangular matrix.
* `Derivation.trace_matrixGauge_of_mem_upperUnitriangularGroup`: the invariance of the trace of a
  connection matrix under upper unitriangular gauge transformations.
* `Derivation.isUpperHessenberg_matrixGauge`, `Derivation.matrixGauge_apply_succ`: gauge transforms
  of upper Hessenberg matrices, and their subdiagonal entries.
* `Derivation.isUnitUpperHessenberg_matrixGauge`: gauge transforms of unit upper Hessenberg matrices
  by upper unitriangular ones.
* `Derivation.isUnitUpperHessenberg_matrixGauge_diagonal_smul_add_scalar`: a diagonal gauge
  transformation which normalizes the subdiagonal of a multiple of a unit upper Hessenberg matrix.
-/

public section

open TauCeti Matrix

namespace Derivation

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

/-- The trace of a connection matrix is invariant under upper unitriangular gauge
transformations. -/
theorem trace_matrixGauge_of_mem_upperUnitriangularGroup {g : GL ι B}
    (hg : g ∈ upperUnitriangularGroup ι B) (A : Matrix ι ι B) :
    (D.matrixGauge g A).trace = A.trace :=
  D.trace_matrixGauge_of_map_det_eq_zero
    (by rw [(UpperUnitriangularGroup.mem_iff.1 hg).det_eq_one, D.map_one_eq_zero]) A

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
  have hinv : (↑(g : GL ι B)⁻¹ : Matrix ι ι B) j j = ↑(UpperTriangularGroup.diag g j)⁻¹ := by
    rw [← Subgroup.coe_inv, ← UpperTriangularGroup.diag_apply_val, map_inv, Pi.inv_apply]
  have hlog : D.matrixRightLogDeriv g (Order.succ j) j = 0 :=
    D.isUpperTriangular_matrixRightLogDeriv g.property (Order.lt_succ_of_not_isMax hj)
  rw [matrixGauge_eq_conj_sub_matrixRightLogDeriv, Matrix.sub_apply, hlog,
    (hg.mul_isUpperHessenberg hA).mul_apply_succ
      (UpperTriangularGroup.mem_iff.1 (inv_mem g.property)) hj, hg.mul_apply_succ hA]
  simp only [hinv, Units.val_mul, UpperTriangularGroup.diag_apply_val]
  ring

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

/-- If `A` is unit upper Hessenberg, the subdiagonal entries of `v A + w`, with `w` a scalar matrix,
are equal to `v`. The gauge transformation by the diagonal matrix `(vᵐ, …, v, 1)` makes them equal
to `1`. -/
theorem isUnitUpperHessenberg_matrixGauge_diagonal_smul_add_scalar {m : ℕ} (v : Bˣ) (w : B)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B} (hA : A.IsUnitUpperHessenberg) :
    (D.matrixGauge (GeneralLinearGroup.diagonal fun i ↦ v ^ (i.rev : ℕ))
      ((v : B) • A + scalar _ w)).IsUnitUpperHessenberg := by
  have hA' : ((v : B) • A + scalar (Fin (m + 1)) w).IsUpperHessenberg := by
    refine IsUpperHessenberg.add_isUpperTriangular ?_
      (by rw [scalar_apply]; exact blockTriangular_diagonal _)
    exact isUpperHessenberg_iff.2 fun i j hij ↦ by
      rw [Matrix.smul_apply, isUpperHessenberg_iff.1 hA.isUpperHessenberg hij, smul_zero]
  rw [← UpperTriangularGroup.coe_diagonalHom]
  refine isUnitUpperHessenberg_fin_succ_iff.2
    ⟨D.isUpperHessenberg_matrixGauge (Subtype.property _) hA', fun j ↦ ?_⟩
  have := D.matrixGauge_apply_succ (UpperTriangularGroup.diagonalHom fun i : Fin (m + 1) ↦
    v ^ (i.rev : ℕ)) hA' (not_isMax_of_lt j.castSucc_lt_last)
  have hrev : (j.castSucc.rev : ℕ) = j.succ.rev + 1 := by
    rw [Fin.rev_castSucc, Fin.val_succ, Fin.rev_succ, Fin.val_castSucc]
  rw [Fin.orderSucc_castSucc, UpperTriangularGroup.diag_diagonalHom, hrev] at this
  rw [this]
  simp [hA.apply_succ_castSucc, j.castSucc_lt_succ.ne', pow_succ]

end Derivation
