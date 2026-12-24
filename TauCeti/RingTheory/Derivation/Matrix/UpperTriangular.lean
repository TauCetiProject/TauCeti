/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
public import TauCeti.RingTheory.Derivation.Matrix.Basic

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
* `Derivation.trace_matrixRightLogDeriv_upperTriangular`,
  `Derivation.trace_matrixGauge_of_mem_upperUnitriangularGroup`: its trace, and the invariance of the
  trace of a connection matrix under upper unitriangular gauge transformations.
* `Derivation.isUpperHessenberg_matrixGauge`, `Derivation.matrixGauge_apply_succ`: gauge transforms
  of upper Hessenberg matrices, and their subdiagonal entries.
* `Derivation.isUnitUpperHessenberg_matrixGauge`: gauge transforms of unit upper Hessenberg matrices
  by upper unitriangular ones.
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

/-- The trace of the right logarithmic derivative of an upper triangular matrix is the sum of the
logarithmic derivatives of its diagonal entries. -/
theorem trace_matrixRightLogDeriv_upperTriangular (g : upperTriangularGroup ι B) :
    (D.matrixRightLogDeriv (g : GL ι B)).trace =
      ∑ i, D (UpperTriangularGroup.diag g i) * ↑(UpperTriangularGroup.diag g i)⁻¹ := by
  simp only [trace, diag_apply, matrixRightLogDeriv_apply_self]

/-- The trace of a connection matrix is invariant under upper unitriangular gauge
transformations. -/
theorem trace_matrixGauge_of_mem_upperUnitriangularGroup {g : GL ι B}
    (hg : g ∈ upperUnitriangularGroup ι B) (A : Matrix ι ι B) :
    (D.matrixGauge g A).trace = A.trace := by
  have hg' := UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hg
  have hd := (UpperTriangularGroup.diag_eq_one_iff (g := ⟨g, hg'⟩)).2 hg
  have h := D.trace_matrixRightLogDeriv_upperTriangular ⟨g, hg'⟩
  rw [D.trace_matrixGauge, h, hd]
  simp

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

end Derivation
