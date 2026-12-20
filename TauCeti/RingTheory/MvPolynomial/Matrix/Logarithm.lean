/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Matrix.Coordinates
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Polynomial equations for unipotence and the logarithm

A linear subspace condition on a matrix of polynomial functions defines an
algebraic set. A power equation detects unipotence. On this set, the finite logarithm
is a polynomial in the matrix entries. Requiring this logarithm to lie
in a linear subspace therefore gives algebraic equations.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open TauCeti
open Set MvPolynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A linear constraint on a matrix of polynomial functions is algebraic. -/
theorem isAlgebraicSet_eval_matrix_mem {A σ K : Type*} [Field K] (c : A → σ → K)
    (P : Matrix ι ι (MvPolynomial σ K)) (V : Submodule K (Matrix ι ι K)) :
    IsAlgebraicSet c {a | (eval (c a)).mapMatrix P ∈ V} := by
  apply isAlgebraicSet_iff.mpr
  intro a ha
  by_contra hn
  obtain ⟨f, hf, hv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show (eval (c a)).mapMatrix P ∉ V from hn) inferInstance
  let p : MvPolynomial σ K := ∑ i, ∑ j, P i j * C (f (Matrix.single i j 1))
  have he (x : A) : eval (c x) p = f ((eval (c x)).mapMatrix P) := by
    rw [Matrix.matrix_eq_sum_single ((eval (c x)).mapMatrix P)]
    simp only [p, map_sum, map_mul, eval_C, RingHom.mapMatrix_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  apply hf
  rw [← he]
  apply ha
  intro x hx
  rw [he, ← Submodule.mem_bot K, ← hv]
  exact ⟨_, hx, rfl⟩

/-- The unipotent matrices with logarithm in a given subspace over a field of
characteristic zero form an algebraic set. -/
theorem isAlgebraicSet_unipotent_log_mem {K : Type*} [Field K] [CharZero K]
    (V : Submodule K (Matrix ι ι K)) :
    IsAlgebraicSet (matrixCoordinates (MonoidHom.id (Matrix.GeneralLinearGroup ι K)))
      {a | IsNilpotent (a.val - 1) ∧ IsNilpotent.log a.val ∈ V} := by
  let c := matrixCoordinates (MonoidHom.id (Matrix.GeneralLinearGroup ι K))
  let D : Matrix ι ι (MvPolynomial (ι × ι) K) := Matrix.of (fun i j ↦ X (i, j)) - 1
  let d := Fintype.card ι
  let L := ∑ i ∈ Finset.range d, ((-1 : ℚ) ^ (i + 1) / i) • D ^ i
  have hD (a : Matrix.GeneralLinearGroup ι K) : (eval (c a)).mapMatrix D = a.val - 1 := by
    unfold D
    rw [map_sub, map_one]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_X, c,
      matrixCoordinates_apply, MonoidHom.id_apply]
  have hpow {A : Matrix ι ι K} (ha : IsNilpotent A) : A ^ d = 0 := by
    exact Matrix.pow_eq_zero_of_charpoly_eq_X_pow
      (sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ha).eq_zero)
  have hL (a : Matrix.GeneralLinearGroup ι K) (ha : IsNilpotent (a.val - 1)) :
      (eval (c a)).mapMatrix L = IsNilpotent.log a.val := by
    rw [IsNilpotent.log_eq_sum (hpow ha)]
    simp only [L, d, map_sum, map_rat_smul, map_pow, hD]
  have he : {a : Matrix.GeneralLinearGroup ι K |
        IsNilpotent (a.val - 1) ∧ IsNilpotent.log a.val ∈ V} =
      {a | (eval (c a)).mapMatrix (D ^ d) ∈ (⊥ : Submodule K (Matrix ι ι K))} ∩
      {a | (eval (c a)).mapMatrix L ∈ V} := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, map_pow, hD, Submodule.mem_bot]
    constructor
    · rintro ⟨ha, hv⟩
      exact ⟨hpow ha, (hL a ha).symm ▸ hv⟩
    · rintro ⟨ha, hv⟩
      have hn : IsNilpotent (a.val - 1) := ⟨d, ha⟩
      exact ⟨hn, hL a hn ▸ hv⟩
  rw [he]
  exact (isAlgebraicSet_eval_matrix_mem c (D ^ d) ⊥).inter (isAlgebraicSet_eval_matrix_mem c L V)

end TauCeti
