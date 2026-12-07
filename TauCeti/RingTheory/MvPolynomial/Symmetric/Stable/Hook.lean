/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.FrobeniusCoordinates
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri

/-!
# The Schur functions of hook diagrams

The hook diagram `(a | b)` (`TauCeti.hookDiagram`) has one row of `a + 1` cells and `b` further
cells in its first column. Its Schur function `s_(a|b)` in the ring `Λ_R` of symmetric functions is
an alternating sum of products of one complete and one elementary symmetric function:

`s_(a|b) = ∑_(k = 0)^b (-1)ᵏ h_(a+1+k) e_(b-k)`.

The proof applies the Pieri rule to the column `e_(b+1) = s_(0|b)`: the diagrams interlaced by
that column are the hooks `(a | b + 1)` and `(a + 1 | b)` of the right size
(`TauCeti.interlacedBy_hookDiagram_zero_iff`), so `h_(a+1) e_(b+1) = s_(a|b+1) + s_(a+1|b)` over any
commutative semiring, and the alternating sum telescopes. These hook Schur functions are the
entries of Giambelli's determinant, which expresses `s_λ` through the Frobenius coordinates of `λ`.

## Main results

* `TauCeti.SymmetricFunction.of_stableHsymm_mul_of_stableEsymm`:
  `h_(a+1) e_(b+1) = s_(a|b+1) + s_(a+1|b)`.
* `TauCeti.SymmetricFunction.of_stableSchur_shapePartition_hookDiagram_zero`: `s_(a|0) = h_(a+1)`.
* `TauCeti.SymmetricFunction.of_stableSchur_shapePartition_hookDiagram_eq_sum`:
  `s_(a|b) = ∑_(k = 0)^b (-1)ᵏ h_(a+1+k) e_(b-k)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 3, Example 9.
-/

public section

namespace TauCeti

open Finset MvPolynomial DirectSum YoungDiagram

namespace SymmetricFunction

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The Schur function of a diagram, built from the diagram's partition along any equality of
sizes, is the Schur function of its shape partition in degree `|μ|`. -/
private theorem of_stableSchur_toPartition (μ : YoungDiagram) {n : ℕ} (h : μ.card = n) :
    (DirectSum.of _ n (stableSchur R (μ.toPartition h)) : SymmetricFunction R) =
      DirectSum.of _ μ.card (stableSchur R (shapePartition μ)) := by
  subst h
  rw [toPartition_eq_shapePartition]

variable (R) in
/-- **The Pieri rule for a column**: `h_(a+1) e_(b+1) = s_(a|b+1) + s_(a+1|b)` in `Λ_R`, where
`s_(a|b)` is the Schur function of the hook diagram `(a | b)`. -/
theorem of_stableHsymm_mul_of_stableEsymm (a b : ℕ) :
    (DirectSum.of _ (a + 1) (stableHsymm R (a + 1)) : SymmetricFunction R) *
        DirectSum.of _ (b + 1) (stableEsymm R (b + 1)) =
      DirectSum.of _ (hookDiagram a (b + 1)).card
          (stableSchur R (shapePartition (hookDiagram a (b + 1)))) +
        DirectSum.of _ (hookDiagram (a + 1) b).card
          (stableSchur R (shapePartition (hookDiagram (a + 1) b))) := by
  classical
  have h₁ : (hookDiagram a (b + 1)).card = b + 1 + (a + 1) := by rw [card_hookDiagram]; omega
  have h₂ : (hookDiagram (a + 1) b).card = b + 1 + (a + 1) := by rw [card_hookDiagram]; omega
  have hne : (hookDiagram a (b + 1)).toPartition h₁ ≠ (hookDiagram (a + 1) b).toPartition h₂ := by
    intro h
    have hcol := congrArg (fun p ↦ (ofPartition p).colLen 0) h
    simp [ofPartition_toPartition, colLen_zero_hookDiagram] at hcol
  -- the partitions in the Pieri sum are the two hooks of size `a + b + 2`
  have hset : (univ.filter fun μ : (b + 1 + (a + 1)).Partition ↦
      (ofPartition μ).InterlacedBy (ofPartition (Nat.Partition.ones (b + 1)))) =
        {(hookDiagram a (b + 1)).toPartition h₁, (hookDiagram (a + 1) b).toPartition h₂} := by
    ext μ
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ofPartition_ones_succ,
      interlacedBy_hookDiagram_zero_iff]
    rw [← ofPartition_injective.eq_iff, ← ofPartition_injective.eq_iff, ofPartition_toPartition,
      ofPartition_toPartition]
    have hcard := card_ofPartition μ
    constructor
    · rintro ⟨c, hc | hc⟩ <;> rw [hc, card_hookDiagram] at hcard
      · exact Or.inl (by rw [hc, show c = a by omega])
      · exact Or.inr (by rw [hc, show c = a + 1 by omega])
    · rintro (hc | hc)
      exacts [⟨a, Or.inl hc⟩, ⟨a + 1, Or.inr hc⟩]
  rw [← stableSchur_ones, of_stableHsymm_mul_of_stableSchur, hset, sum_pair hne]
  rw [of_stableSchur_toPartition, of_stableSchur_toPartition]

variable (R) in
/-- **The Schur function of a row**: `s_(a|0) = h_(a+1)` in `Λ_R`. -/
theorem of_stableSchur_shapePartition_hookDiagram_zero (a : ℕ) :
    (DirectSum.of _ (hookDiagram a 0).card (stableSchur R (shapePartition (hookDiagram a 0))) :
        SymmetricFunction R) =
      DirectSum.of _ (a + 1) (stableHsymm R (a + 1)) := by
  have h : (hookDiagram a 0).card = a + 1 := by simp
  have hp : (hookDiagram a 0).toPartition h = _root_.Nat.Partition.indiscrete (a + 1) :=
    ofPartition_injective (by rw [ofPartition_toPartition, ofPartition_indiscrete_succ])
  rw [← of_stableSchur_toPartition _ h, hp, stableSchur_indiscrete]

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- **The Schur function of a hook** as an alternating sum of products of complete and elementary
symmetric functions: `s_(a|b) = ∑_(k = 0)^b (-1)ᵏ h_(a+1+k) e_(b-k)` in `Λ_R`. -/
theorem of_stableSchur_shapePartition_hookDiagram_eq_sum (a b : ℕ) :
    (DirectSum.of _ (hookDiagram a b).card (stableSchur R (shapePartition (hookDiagram a b))) :
        SymmetricFunction R) =
      ∑ k ∈ range (b + 1), (-1) ^ k *
        (DirectSum.of _ (a + 1 + k) (stableHsymm R (a + 1 + k)) *
          DirectSum.of _ (b - k) (stableEsymm R (b - k))) := by
  induction b generalizing a with
  | zero =>
    simp [of_stableSchur_shapePartition_hookDiagram_zero, stableEsymm_zero, of_stableSymmetricOne]
  | succ b ih =>
    -- split off the term `k = 0`; the remaining terms are minus the sum for `(a + 1 | b)`
    rw [sum_range_succ', eq_sub_of_add_eq (of_stableHsymm_mul_of_stableEsymm R a b).symm,
      ih (a + 1)]
    have hterm : ∀ k ∈ range (b + 1), (-1) ^ (k + 1) *
        ((DirectSum.of _ (a + 1 + (k + 1)) (stableHsymm R (a + 1 + (k + 1))) :
            SymmetricFunction R) *
          DirectSum.of _ (b + 1 - (k + 1)) (stableEsymm R (b + 1 - (k + 1)))) =
        -((-1) ^ k * (DirectSum.of _ (a + 1 + 1 + k) (stableHsymm R (a + 1 + 1 + k)) *
          DirectSum.of _ (b - k) (stableEsymm R (b - k)))) := fun k _ ↦ by
      rw [show a + 1 + (k + 1) = a + 1 + 1 + k by omega, Nat.add_sub_add_right, pow_succ]
      ring
    rw [sum_congr rfl hterm, sum_neg_distrib]
    rw [add_zero, Nat.sub_zero, pow_zero, one_mul]
    abel

end CommRing

end SymmetricFunction

end TauCeti
