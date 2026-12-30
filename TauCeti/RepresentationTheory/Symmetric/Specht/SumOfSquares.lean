/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

import TauCeti.Combinatorics.Young.HookLength.DropRows
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# The sum of the squares of the numbers of standard Young tableaux

For every `n`,

`∑_{μ ⊢ n} (f^μ)² = n !`,

where `f^μ` is the number of standard Young tableaux of shape `μ`.  Both sides count `|Sₙ|`: the
right-hand side directly, and the left-hand side because the Specht modules `S^μ` are a complete
list of the irreducible representations of `Sₙ` and `f^μ` is the degree of `S^μ`, so that the sum
is the sum of the squares of the degrees of the irreducibles.  The identity has an equivalent
bijective reading through the RSK correspondence, which matches a permutation of `Fin n` with a
pair of standard tableaux of a common shape.

Substituting the hook-length formula writes each summand in terms of the shape alone, and
comparing a single summand with the whole sum bounds `f^μ` by `√(n !)`.

## Main results

* `TauCeti.sum_sq_standardCount`: **the sum-of-squares identity** `∑_{μ ⊢ n} (f^μ)² = n !`.
* `TauCeti.sum_sq_factorial_div_prod_hookLength`: the same identity with `f^μ` written by the
  hook-length formula.
* `TauCeti.standardCount_sq_le_factorial`: the resulting bound `f^μ ≤ √(n !)` for a single shape,
  in the form `(f^μ)² ≤ n !`.

* `Nat.sum_sq_standardCount_rowLen_eq_le` and `Nat.sum_sq_standardCount_colLen_eq_le`:
  bounds for shapes with prescribed first row or column, for grouping the terms of the
  random transposition character sum (Diaconis and Shahshahani, *Generating a random
  permutation with random transpositions*, 1981).

## References

* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Chapter 2 for the classification of the
  irreducibles of `Sₙ`, and Chapter 3 for the RSK proof of the identity.
* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4.
-/

public section

open Finset Nat

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition)

/-- **The sum-of-squares identity for standard Young tableaux**: the squares of the numbers `f^μ`
of standard Young tableaux, summed over the partitions `μ` of `n`, give `n !`.

Both sides count `|Sₙ|`.  On the left, `f^μ` is the degree of the Specht module `S^μ` and the
Specht modules are a complete list of the irreducible representations of `Sₙ`, so the sum is the
sum of the squares of the degrees of the irreducibles.  Equivalently, by the RSK correspondence
the summands count the pairs of standard tableaux of a common shape. -/
theorem sum_sq_standardCount (n : ℕ) :
    ∑ μ : n.Partition, standardCount (ofPartition μ) ^ 2 = n ! := by
  rw [← sum_finrank_spechtModule_sq (R := ℚ) n]
  exact Finset.sum_congr rfl fun μ _ => by rw [finrank_spechtModule μ]

/-- **The sum-of-squares identity with the hook-length formula substituted**: the shapes alone
determine the summands, each being `n !` divided by the product of the hook lengths. -/
theorem sum_sq_factorial_div_prod_hookLength (n : ℕ) :
    ∑ μ : n.Partition,
        (n ! / ∏ c ∈ (ofPartition μ).cells, (ofPartition μ).hookLength c) ^ 2 = n ! := by
  refine .trans (Finset.sum_congr rfl fun μ _ => ?_) (sum_sq_standardCount n)
  rw [standardCount_eq_factorial_div_prod_hookLength, card_ofPartition]

/-- **A single shape has at most `√(n !)` standard Young tableaux**, in the form `(f^μ)² ≤ n !`
for a diagram `μ` with `n` cells. -/
theorem standardCount_sq_le_factorial (μ : YoungDiagram) :
    standardCount μ ^ 2 ≤ μ.card ! := by
  have h := Finset.single_le_sum
    (f := fun ν : μ.card.Partition => standardCount (ofPartition ν) ^ 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (shapePartition μ))
  simp only [ofPartition_shapePartition] at h
  rw [← sum_sq_standardCount μ.card]
  exact h

end TauCeti

namespace Nat

open TauCeti
open YoungDiagram (ofPartition card_ofPartition)

/-- For shapes with first row of length `r`, the sum of squared degrees is at most
`(n choose (n - r))² (n - r)!`. The factorial counts pairs of standard tableaux of a common
shape below the first row, and each tableau has at most `n choose (n - r)` choices of entries
below that row. -/
theorem sum_sq_standardCount_rowLen_eq_le (n r : ℕ) :
    ∑ μ : n.Partition with (ofPartition μ).rowLen 0 = r, standardCount (ofPartition μ) ^ 2 ≤
      n.choose (n - r) ^ 2 * (n - r)! := by
  let s := univ.filter fun μ : n.Partition => (ofPartition μ).rowLen 0 = r
  have hrow (μ : ↥s) : (ofPartition μ.val).rowLen 0 = r := (mem_filter.mp μ.property).2
  have hsize (μ : ↥s) : ((ofPartition μ.val).dropRows 1).card = n - r := by
    have h := (ofPartition μ.val).card_eq_sum_range_rowLen_add_card_dropRows 1
    rw [card_ofPartition, sum_range_one, hrow] at h
    omega
  let tailShape (μ : ↥s) := ((ofPartition μ.val).dropRows 1).toPartition (hsize μ)
  have htail (μ : ↥s) : ofPartition (tailShape μ) = (ofPartition μ.val).dropRows 1 :=
    YoungDiagram.ofPartition_toPartition (hsize μ)
  have hinj : Function.Injective tailShape := by
    intro μ ν h
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    apply YoungDiagram.eq_of_rowLen_zero_eq_of_dropRows_one_eq ((hrow μ).trans (hrow ν).symm)
    rw [← htail, ← htail, h]
  rw [← sum_attach s, ← sum_sq_standardCount (n - r), mul_sum]
  refine sum_le_sum_of_injOn tailShape hinj.injOn (subset_univ _) (fun μ _ => ?_)
    (fun _ _ _ => Nat.zero_le _)
  rw [htail, ← mul_pow]
  apply Nat.pow_le_pow_left
  have h := (ofPartition μ.val).standardCount_le_choose_mul_standardCount_dropRows
  rw [card_ofPartition, hsize] at h
  exact h

/-- The sum of squared degrees for a prescribed first column satisfies the same bound as
for a prescribed first row. This controls the shapes with large negative content sum. -/
theorem sum_sq_standardCount_colLen_eq_le (n r : ℕ) :
    ∑ μ : n.Partition with (ofPartition μ).colLen 0 = r, standardCount (ofPartition μ) ^ 2 ≤
      n.choose (n - r) ^ 2 * (n - r)! := by
  refine le_trans ?_ (sum_sq_standardCount_rowLen_eq_le n r)
  apply le_of_eq
  have hinv : Function.Involutive (@Nat.Partition.conjugate n) :=
    Nat.Partition.conjugate_conjugate
  refine sum_equiv (hinv.toPerm _) ?_ ?_
  · intro μ
    simp only [Function.Involutive.coe_toPerm, mem_filter, mem_univ,
      YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]
  · intro μ _
    rw [Function.Involutive.coe_toPerm, YoungDiagram.ofPartition_conjugate, standardCount_transpose]

end Nat
