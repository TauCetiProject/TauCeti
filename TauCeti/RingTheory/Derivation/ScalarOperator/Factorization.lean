/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.ScalarOperator.Gauge

/-!
# Factorization of the scalar operator of a bidiagonal system

Let `B` be a commutative ring with a derivation `D`, and let `A` be a matrix of order `n = m + 1`
over `B` with zeros above the diagonal, with ones on the subdiagonal and with zeros below it. The
system `y' + A y = 0` reads `yᵢ₋₁ = -(yᵢ' + aᵢ yᵢ)` for `i > 0` and `y₀' + a₀ y₀ = 0`, where
`a₀, …, aₘ` are the diagonal entries of `A`. Eliminating all coordinates but the last therefore
gives the scalar differential operator as a product of operators of order one,

`L = (X + a₀) (X + a₁) ⋯ (X + aₘ)`

(`Derivation.scalarOperator_eq_prod_of_isLowerTriangular`). The matrices `A` are the connection
matrices of Miura opers in type `A`: they have the form `f + u`, where `f` has ones on the
subdiagonal and `u = diag (a₀, …, aₘ)`. The coefficients of `L` are the coordinates of the oper, up
to sign, so that the factorization computes the Miura transformation in type `A`. In this form it is
due to Kupershmidt and Wilson.

For `n = 2` and `u = diag (-v, v)` the product is `(X - v) (X + v) = X² - (v² - v')`
(`Derivation.X_sub_C_mul_X_add_C`), which gives the classical Miura transformation `v ↦ v² - v'`.

## Main results

* `Derivation.scalarOperator_eq_mul_scalarOperator_submatrix_succ`: a matrix whose first row is
  `(a₀, 0, …, 0)` gives the operator `(X + a₀) L'`, where `L'` is the operator of the matrix without
  its first row and column.
* `Derivation.scalarOperator_eq_prod_of_isLowerTriangular`: the factorization.
* `Derivation.X_sub_C_mul_X_add_C`: the classical Miura factorization.
* `Derivation.existsUnique_matrixGauge_eq_operatorCompanion_prod`: a bidiagonal connection matrix is
  carried to the companion matrix of the product by exactly one upper unitriangular gauge
  transformation.
* `Derivation.exists_matrixGauge_eq_iff_prod_eq`: two bidiagonal connection matrices are gauge
  equivalent exactly when their products agree.

## References

* B. A. Kupershmidt and G. Wilson, *Modifying Lax equations and the second Hamiltonian structure*,
  Invent. Math. **62** (1981), 403–436.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
-/

public section

open Matrix TauCeti TauCeti.OreExtension
open scoped Matrix.Module

namespace Derivation

variable {R B : Type*} [CommSemiring R] [CommRing B] [Algebra R B] (D : Derivation R B B) {m : ℕ}

/-- **Splitting off a factor of order one.** If the first row of `A` is `(a₀, 0, …, 0)`, then the
scalar operator of `A` is `X + a₀` times that of the matrix without its first row and column. -/
theorem scalarOperator_eq_mul_scalarOperator_submatrix_succ
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) B}
    (hA : ∀ j : Fin (m + 1), A 0 j.succ = 0) :
    D.scalarOperator A = (X + C (A 0 0)) * D.scalarOperator (A.submatrix Fin.succ Fin.succ) := by
  have hc : Commute ((-1 : D.OperatorRing) ^ (m + 1)) (X + C (A 0 0)) :=
    (Commute.neg_one_left _).pow_left _
  rw [scalarOperator_def, scalarOperator_def, matrixConnection_apply, Fin.sum_univ_succ,
    eliminationVector_eq_cons]
  simp only [hA, map_zero, Fin.cons_zero, Fin.cons_succ, smul_eq_mul, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [← add_mul, ← mul_assoc, hc.eq, mul_assoc, pow_succ, mul_assoc, neg_one_mul, neg_neg]

/-- **Factorization of the scalar operator.** If the entries of `A` above the diagonal vanish, then
the scalar operator of `A` is the product `(X + a₀) (X + a₁) ⋯ (X + aₘ)` over the diagonal entries
of `A`, in this order. -/
theorem scalarOperator_eq_prod_of_isLowerTriangular {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (hA : A.IsLowerTriangular) :
    D.scalarOperator A = (List.ofFn fun i ↦ (X + C (A i i) : D.OperatorRing)).prod := by
  induction m with
  | zero =>
    have h : D.eliminationVector A 0 = 1 := D.eliminationVector_last A
    simp [scalarOperator_def, matrixConnection_apply, h]
  | succ m ih =>
    rw [D.scalarOperator_eq_mul_scalarOperator_submatrix_succ fun j ↦ hA j.succ_pos,
      List.ofFn_succ, List.prod_cons,
      ih (A := A.submatrix Fin.succ Fin.succ) fun i j hij ↦ hA (Fin.succ_lt_succ_iff.2 hij)]
    simp only [submatrix_apply]

/-- **The classical Miura factorization**, `(X - v) (X + v) = X² - (v² - v')`. By
`Derivation.scalarOperator_eq_prod_of_isLowerTriangular` the left-hand side is the operator of the
system with matrix `[[-v, 0], [1, v]]`. -/
theorem X_sub_C_mul_X_add_C (v : B) :
    (X - C v) * (X + C v) = (X ^ 2 - C (v ^ 2 - D v) : D.OperatorRing) := by
  rw [mul_add, sub_mul, sub_mul, OperatorRing.X_mul_C, ← C_mul, map_sub, pow_two, pow_two]
  abel

/-- **The Miura transformation in type `A`.** Let `A` have zeros above the diagonal, ones on the
subdiagonal and zeros below it, and let `a₀, …, aₘ` be its diagonal entries. Exactly one upper
unitriangular gauge transformation carries `A` to a companion matrix, that of
`(X + a₀) (X + a₁) ⋯ (X + aₘ)`. -/
theorem existsUnique_matrixGauge_eq_operatorCompanion_prod
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B} (hA : A.IsUnitUpperHessenberg)
    (hA' : A.IsLowerTriangular) :
    ∃! g : GL (Fin (m + 1)) B, g ∈ upperUnitriangularGroup (Fin (m + 1)) B ∧
      D.matrixGauge g A =
        D.operatorCompanion m (List.ofFn fun i ↦ (X + C (A i i) : D.OperatorRing)).prod := by
  rw [← D.scalarOperator_eq_prod_of_isLowerTriangular hA']
  exact D.existsUnique_matrixGauge_eq_operatorCompanion hA

/-- **The fibres of the Miura transformation in type `A`.** Two matrices with zeros above the
diagonal, ones on the subdiagonal and zeros below it are related by an upper unitriangular gauge
transformation exactly when the products `(X + a₀) (X + a₁) ⋯ (X + aₘ)` over their diagonal entries
agree. -/
theorem exists_matrixGauge_eq_iff_prod_eq {A A' : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (hA : A.IsUnitUpperHessenberg) (hAl : A.IsLowerTriangular)
    (hA' : A'.IsUnitUpperHessenberg) (hAl' : A'.IsLowerTriangular) :
    (∃ g ∈ upperUnitriangularGroup (Fin (m + 1)) B, D.matrixGauge g A = A') ↔
      (List.ofFn fun i ↦ (X + C (A i i) : D.OperatorRing)).prod =
        (List.ofFn fun i ↦ (X + C (A' i i) : D.OperatorRing)).prod := by
  rw [D.exists_matrixGauge_eq_iff hA hA', D.scalarOperator_eq_prod_of_isLowerTriangular hAl,
    D.scalarOperator_eq_prod_of_isLowerTriangular hAl']

end Derivation
