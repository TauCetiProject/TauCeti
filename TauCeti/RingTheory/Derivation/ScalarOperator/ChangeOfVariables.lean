/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.ChangeOfVariables.Density
public import TauCeti.RingTheory.Derivation.Matrix.UpperTriangular
public import TauCeti.RingTheory.Derivation.ScalarOperator.Basic

/-!
# Elimination under a change of variables

Let `B` and `B'` be commutative rings with derivations `D` and `D'`, and let `σ : B →+* B'` satisfy
the chain rule `D' (σ b) = v σ(D b)` for a unit `v` of `B'`, as the substitution `f ↦ f ∘ g` of a
function `g` of one variable does for `v = g'`. This file shows that the scalar differential
operator `L` of a matrix `A` (`Derivation.scalarOperator`) is compatible with the pullback `v σ(A)`
of the matrix: up to a diagonal gauge transformation and a scalar matrix `w`, the operator of the
pullback is `vⁿ L'`, where `n = m + 1` is the order of `A` and `L'` is the image of `L` under
`Derivation.OperatorRing.pullback`, that is, under `σ` on the coefficients and `X ↦ v⁻¹ (X + w)`.

This is an identity of operators for every square matrix `A`. If `A` is unit upper Hessenberg, `L`
is the result of eliminating all unknowns but the last from the system `y' + A y = 0`
(`Derivation.matrixConnection_eq_zero_iff`), and the gauge transform of the pullback is again unit
upper Hessenberg. In this case the identity says that elimination commutes with the change of
variables. For other matrices `L` need not describe the solutions of the system.

If `n` is invertible in `B'`, one can choose `w` such that `L` transforms as an operator
`ω^((1 - n) / 2) → ω^((1 + n) / 2)` between powers of the line bundle `ω` of differentials
(`Derivation.OperatorRing.densityPullback`).

## Main results

* `Derivation.scalarOperator_matrixGauge_diagonal_smul_map_add_scalar`: the scalar operator of a
  matrix is compatible with changes of variables, for any scalar matrix `w`.
* `Derivation.scalarOperator_matrixGauge_diagonal_smul_map_add_densityShift`: the case of operators
  between densities.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.5.7 and §4.2.5.
-/

public section

open TauCeti TauCeti.OreExtension Matrix
open scoped Matrix.Module

namespace Derivation

variable {R B R' B' : Type*} [CommSemiring R] [CommRing B] [Algebra R B] [CommSemiring R']
  [CommRing B'] [Algebra R' B'] {D : Derivation R B B} {D' : Derivation R' B' B'}
  {σ : B →+* B'} {v : B'ˣ} {m : ℕ} (hσ : ∀ b, D' (σ b) = v * σ (D b))

private theorem scalarOperator_matrixGauge_diagonal_smul_map_add_scalar_of_hessenberg (w : B')
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B} (hA : A.IsUnitUpperHessenberg) :
    D'.scalarOperator (D'.matrixGauge (GeneralLinearGroup.diagonal fun i ↦ v ^ (i.rev : ℕ))
      ((v : B') • A.map σ + scalar _ w)) =
        C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w (D.scalarOperator A) := by
  set g : GL (Fin (m + 1)) B' := GeneralLinearGroup.diagonal fun i ↦ v ^ (i.rev : ℕ)
  have hg (y : Fin (m + 1) → D'.OperatorRing) (i : Fin (m + 1)) :
      ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) B').map (C : B' → D'.OperatorRing) • y) i =
        C ((v : B') ^ (i.rev : ℕ)) * y i := by
    rw [Matrix.Module.smul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hj ↦ by simp [g, hj.symm]]
    simp [g]
  have h (i : Fin (m + 1)) : D'.matrixConnection (D'.matrixGauge g ((v : B') • A.map σ +
      scalar _ w)) ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) B').map (C : B' → D'.OperatorRing) •
        (OperatorRing.pullback hσ w ∘ D.eliminationVector A)) i =
      C ((v : B') ^ (i.rev : ℕ)) * (C (v : B') *
        OperatorRing.pullback hσ w (D.matrixConnection A (D.eliminationVector A) i)) := by
    have hw := matrixConnection_smul_map_add_scalar hσ
      (OperatorRing.pullback hσ w).toSemilinearMap A (D.eliminationVector A) i
    rw [RingHom.coe_toSemilinearMap, smul_eq_mul] at hw
    rw [matrixConnection_matrixGauge, hg, hw]
  have hP := D'.eq_eliminationVector
    (D'.isUnitUpperHessenberg_matrixGauge_diagonal_smul_add_scalar v w
      (hA.map (map_zero σ) (map_one σ)))
    (P := (g : Matrix (Fin (m + 1)) (Fin (m + 1)) B').map (C : B' → D'.OperatorRing) •
      (OperatorRing.pullback hσ w ∘ D.eliminationVector A)) (by simp [hg])
    fun i ↦ by rw [h, D.matrixConnection_eliminationVector_succ hA]; simp
  rw [scalarOperator_def, ← hP, h, D.scalarOperator_def]
  simp only [map_mul, ← C_neg_one_pow, OperatorRing.pullback_C, ← mul_assoc, ← C_mul]
  congr 2
  simp only [Fin.rev_zero, Fin.val_last, map_pow, map_neg, map_one]
  ring

/-- **The scalar operator under a change of variables.** Let `A` be any matrix of order `m + 1`,
with scalar operator `L`. The gauge transform of the pullback `v σ(A) + w` by the diagonal matrix
`(vᵐ, …, v, 1)` has the scalar operator `vᵐ⁺¹ L'`, where `L'` is the image of `L` under the change
of variables by `(σ, v, w)`. If `A` is unit upper Hessenberg, so is this gauge transform
(`Derivation.isUnitUpperHessenberg_matrixGauge_diagonal_smul_add_scalar`), and the theorem says that
elimination commutes with the change of variables. -/
theorem scalarOperator_matrixGauge_diagonal_smul_map_add_scalar (w : B')
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    D'.scalarOperator (D'.matrixGauge (GeneralLinearGroup.diagonal fun i ↦ v ^ (i.rev : ℕ))
      ((v : B') • A.map σ + scalar _ w)) =
        C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w (D.scalarOperator A) := by
  -- both sides only depend on the entries on and above the diagonal, so the others can be changed
  let A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) B :=
    of fun i j ↦ if i ≤ j then A i j else if i = Order.succ j then 1 else 0
  have h₁ (i j : Fin (m + 1)) (hij : i ≤ j) : A i j = A₁ i j := by simp [A₁, hij]
  have hA₁ : A₁.IsUnitUpperHessenberg := by
    refine isUnitUpperHessenberg_fin_succ_iff.2 ⟨isUpperHessenberg_iff.2 fun i j hij ↦ ?_, ?_⟩
    · simp [A₁, ((Order.le_succ j).trans_lt hij).not_ge, hij.ne']
    · simp [A₁, Fin.orderSucc_castSucc, Fin.castSucc_lt_succ.not_ge]
  rw [D.scalarOperator_congr h₁,
    ← scalarOperator_matrixGauge_diagonal_smul_map_add_scalar_of_hessenberg hσ w hA₁]
  refine D'.scalarOperator_congr fun i j hij ↦ ?_
  rw [matrixGauge_def, matrixGauge_def, ← map_inv]
  simp only [GeneralLinearGroup.coe_diagonal_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, h₁ i j hij]

/-- **The scalar operator under a change of variables**, for the normalization that preserves, among
the operators of degree at most `m + 1`, those without a term of degree `m`
(`Derivation.OperatorRing.coeff_densityPullback`). Let `A` be any matrix of order `m + 1`, with
`m + 1` invertible in `B'`. The gauge transform by the diagonal matrix `(vᵐ, …, v, 1)` of the
pullback `v σ(A)`, corrected by the scalar matrix `densityShift m v`, has as scalar operator the
transform of that of `A`. As in
`Derivation.scalarOperator_matrixGauge_diagonal_smul_map_add_scalar`, this is a statement about
elimination if `A` is unit upper Hessenberg. -/
theorem scalarOperator_matrixGauge_diagonal_smul_map_add_densityShift
    [Invertible ((m + 1 : ℕ) : B')] (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    D'.scalarOperator (D'.matrixGauge (GeneralLinearGroup.diagonal fun i ↦ v ^ (i.rev : ℕ))
      ((v : B') • A.map σ + scalar _ (D'.densityShift m v))) =
        OperatorRing.densityPullback m hσ (D.scalarOperator A) :=
  (scalarOperator_matrixGauge_diagonal_smul_map_add_scalar hσ _ A).trans
    (OperatorRing.densityPullback_apply m hσ _).symm

end Derivation
