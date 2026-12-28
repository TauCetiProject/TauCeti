/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Matrix.Coordinates
import TauCeti.RingTheory.MvPolynomial.AlgebraicSet.Submodule
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Polynomial equations for unipotence and the logarithm

Over a field of characteristic zero, the unipotent matrices whose finite
logarithm lies in a given subspace form an algebraic set. The proof uses
a power equation to detect unipotence. It then expresses the logarithm
on this set as a polynomial in the matrix entries and applies the
subspace criterion.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open TauCeti
open Set MvPolynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unipotent matrices with logarithm in a given subspace over a field of
characteristic zero form an algebraic set. -/
theorem isAlgebraicSet_unipotent_log_mem {K : Type*} [Field K] [CharZero K]
    (V : Submodule K (Matrix ι ι K)) :
    IsAlgebraicSet (matrixCoordinates (MonoidHom.id (Matrix.GeneralLinearGroup ι K)))
      {a | IsNilpotent (a.val - 1) ∧ IsNilpotent.log a.val ∈ V} := by
  let c := matrixCoordinates (MonoidHom.id (Matrix.GeneralLinearGroup ι K))
  let D := Matrix.mvPolynomialX ι ι K - 1
  let d := Module.finrank K (Matrix ι ι K)
  let L := ∑ i ∈ Finset.range d, ((-1 : ℚ) ^ (i + 1) / i) • D ^ i
  have hD (a : Matrix.GeneralLinearGroup ι K) : (eval (c a)).mapMatrix D = a.val - 1 := by
    unfold D c
    rw [map_sub, map_one, matrixCoordinates_def, MonoidHom.id_apply]
    exact congrArg (· - 1) (Matrix.mvPolynomialX_mapMatrix_eval a.val)
  have hL (a : Matrix.GeneralLinearGroup ι K) (ha : IsNilpotent (a.val - 1)) :
      (eval (c a)).mapMatrix L = IsNilpotent.log a.val := by
    rw [IsNilpotent.log_eq_sum (ha.pow_finrank_eq_zero K)]
    simp only [L, d, map_sum, map_rat_smul, map_pow, hD]
  have he : {a : Matrix.GeneralLinearGroup ι K |
        IsNilpotent (a.val - 1) ∧ IsNilpotent.log a.val ∈ V} =
      {a | (eval (c a)).mapMatrix (D ^ d) ∈ (⊥ : Submodule K (Matrix ι ι K))} ∩
      {a | (eval (c a)).mapMatrix L ∈ V} := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, map_pow, hD, Submodule.mem_bot]
    constructor
    · rintro ⟨ha, hv⟩
      exact ⟨ha.pow_finrank_eq_zero K, (hL a ha).symm ▸ hv⟩
    · rintro ⟨ha, hv⟩
      have hn : IsNilpotent (a.val - 1) := ⟨d, ha⟩
      exact ⟨hn, hL a hn ▸ hv⟩
  rw [he]
  exact (isAlgebraicSet_eval_matrix_mem c (D ^ d) ⊥).inter (isAlgebraicSet_eval_matrix_mem c L V)

end TauCeti
