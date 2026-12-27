/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
public import TauCeti.RingTheory.Derivation.Matrix.Basic
import TauCeti.RingTheory.Derivation.CyclicVector
import TauCeti.RingTheory.Derivation.Matrix.Connection

/-!
# The cyclic-vector theorem for connection matrices

Let `K` be a field of characteristic zero with a nonzero derivation `D`. A square matrix `A` over
`K` defines the connection operator `∇ = D + A` on column vectors, and `g : GL n K` acts on
connection matrices by the gauge transformation `A ↦ g A g⁻¹ - (Dg) g⁻¹` (`Derivation.matrixGauge`).
By the cyclic-vector theorem there is a vector `v` for which `v, ∇ v, …, ∇ⁿ⁻¹ v` is a basis. In this
basis the matrix of `∇` is upper Hessenberg with ones on the subdiagonal.

## Main results

* `Derivation.exists_isUnitUpperHessenberg_matrixGauge`: every connection matrix is gauge equivalent
  to a unit upper Hessenberg one.

## References

* P. Deligne, *Équations différentielles à points singuliers réguliers*, Lecture Notes in Math. 163
  (1970), Ch. II, Lemme 1.3.
-/

public section

open TauCeti Matrix

namespace Derivation

variable {R K : Type*} [CommRing R] [Field K] [CharZero K] [Algebra R K] {D : Derivation R K K}

/-- **The cyclic-vector theorem for connection matrices.** Over a field `K` of characteristic zero
with a nonzero derivation, every connection matrix is gauge equivalent to a unit upper Hessenberg
matrix. The gauge transformation is the inverse of the matrix with columns `v, ∇ v, …, ∇ⁿ⁻¹ v`, for
a cyclic vector `v` of the connection operator `∇ = D + A` (`TauCeti.exists_cyclicVector`). -/
theorem exists_isUnitUpperHessenberg_matrixGauge (hD : D ≠ 0) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ g : GL (Fin n) K, (D.matrixGauge g A).IsUnitUpperHessenberg := by
  let _ : Differential K := ⟨D.restrictScalars ℤ⟩
  have hderiv (x : K) : Differential.deriv x = D x := rfl
  obtain ⟨v, hv⟩ := exists_cyclicVector (F := K) (V := Fin n → K)
    (fun h ↦ hD (Derivation.ext fun x ↦ by rw [← hderiv, h, zero_apply, zero_apply]))
    (D.matrixConnection A) ⟨fun f v ↦ by rw [hderiv, D.matrixConnection_smul]⟩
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

end Derivation
