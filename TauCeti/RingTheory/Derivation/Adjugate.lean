/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Derivation.Basic

import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.Derivation.Determinant

/-!
# Derivations of the adjugate and the Piola identity

Let `A` be a commutative ring and `M` a square matrix over `A`. A derivation of `A` differentiates
a cofactor of `M` row by row (`Derivation.leibniz_adjugate_apply`). If a family of derivations `Dⱼ`,
indexed by the columns of `M`, satisfies `Dⱼ Mᵢₖ = Dₖ Mᵢⱼ`, so that each row of `M` is formally a
gradient, then every column of the adjugate is divergence free:
`∑ⱼ Dⱼ (adj M)ⱼₖ = 0` (`Matrix.sum_derivation_adjugate_eq_zero`).

When `Mᵢⱼ = ∂ⱼ gᵢ` is the Jacobian matrix of a map `g`, this is the classical Piola identity. The
derivations need not commute with each other, and no entry of `M` has to be invertible. The
statement for differentiable matrix fields is `Matrix.sum_fderiv_adjugate_eq_zero_of_comm`.

## Main results

* `Derivation.leibniz_adjugate_apply`: the derivative of an entry of the adjugate.
* `Matrix.sum_derivation_adjugate_eq_zero`: the Piola identity.

## References

* B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), commit
  `8341dccc7961c058876b8a833a1184b43e45faef`, file `COMB/LagrangeInversion/Piola.lean`, from which
  the statement of the Piola identity is taken. The proof here pairs determinants with two replaced
  rows as in `Matrix.sum_fderiv_adjugate_eq_zero_of_comm`.
-/

public section

open Finset Matrix

variable {R A n : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [Fintype n] [DecidableEq n]

/-- The derivative of the entry `(i, j)` of the adjugate of `M`, which is the determinant of `M`
with row `j` replaced by the `i`-th standard basis vector: it is the sum over the other rows `k` of
the determinants in which row `k` is moreover replaced by its derivative. -/
theorem Derivation.leibniz_adjugate_apply (D : Derivation R A A) (M : Matrix n n A) (i j : n) :
    D (M.adjugate i j) = ∑ k ∈ univ.erase j,
      ((M.updateRow j (Pi.single i 1)).updateRow k fun l ↦ D (M k l)).det := by
  rw [adjugate_apply, D.leibniz_det, ← sum_det_updateRow_eq_trace_adjugate_mul,
    ← add_sum_erase _ _ (mem_univ j)]
  -- the replaced row `j` is constant, so its derivative vanishes
  have hj : ((M.updateRow j (Pi.single i 1)).map D) j = 0 := by
    ext l
    by_cases h : l = i <;> simp [h]
  rw [hj, det_eq_zero_of_row_eq_zero j (by simp), zero_add]
  refine sum_congr rfl fun k hk ↦ ?_
  congr 2
  ext l
  simp [ne_of_mem_erase hk]

/-- **The Piola identity** for derivations: if `Dⱼ Mᵢₖ = Dₖ Mᵢⱼ` for all `i`, `j` and `k`, then
every column of the adjugate of `M` is divergence free, `∑ⱼ Dⱼ (adj M)ⱼₖ = 0`. -/
theorem Matrix.sum_derivation_adjugate_eq_zero (M : Matrix n n A) (D : n → Derivation R A A)
    (h : ∀ i j k, D j (M i k) = D k (M i j)) (k : n) :
    ∑ j, D j (M.adjugate j k) = 0 := by
  -- For the transpose the entry `(k, j)` of the adjugate replaces row `j`, and `D j`
  -- differentiates another row `l`. Exchanging `j` and `l` reverses the sign.
  have hterm (j : n) : D j (M.adjugate j k) = ∑ l ∈ univ.erase j,
      ((Mᵀ.updateRow j (Pi.single k 1)).updateRow l fun i ↦ D j (M i l)).det := by
    rw [← transpose_apply M.adjugate, adjugate_transpose, (D j).leibniz_adjugate_apply]
    simp only [transpose_apply]
  simp_rw [hterm]
  refine sum_sum_erase_eq_zero univ fun j _ l _ hjl ↦ ?_
  rw [det_updateRow_updateRow_swap _ _ _ _ _ hjl]
  simp only [h _ j l, neg_add_cancel]
