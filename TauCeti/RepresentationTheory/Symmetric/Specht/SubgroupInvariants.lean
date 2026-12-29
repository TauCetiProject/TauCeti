/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Orbits
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
import TauCeti.RepresentationTheory.Induction.DoubleCosetPairing
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Invariants of the Specht modules under a subgroup

Let `H` be a subgroup of the symmetric group `Sₙ`. By Frobenius reciprocity, the dimension of the
`H`-invariants of the Specht module `S^μ` is the multiplicity of `S^μ` in the permutation
representation of `Sₙ` on the cosets `Sₙ ⧸ H`. This file records the resulting identities between
integers:

* the number of cosets of `H` fixed by `σ` is `∑_μ dim (S^μ)^H · χ^μ(σ)`;
* for two subgroups, `∑_μ dim (S^μ)^H · dim (S^μ)^K` is the number of double cosets `H \ Sₙ / K`.

The dimension of the invariants depends only on the character `χ^μ`, so it is the same for every
representation with that character over a field of characteristic zero
(`Representation.natCard_mul_finrank_invariants_of_character_eq`).

## Main results

* `Subgroup.natCard_fixedBy_quotient_eq_sum_finrank_invariants_mul_spechtChar`: the expansion of the
  permutation character of `Sₙ ⧸ H` in the characters `χ^μ`.
* `Subgroup.sum_finrank_invariants_spechtModule_mul_finrank_invariants_spechtModule`: the count of
  double cosets.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer, 1977, Chapter 7, for Frobenius
  reciprocity.
-/

public section

open Equiv Finset Module MulAction TauCeti

variable {n : ℕ}

namespace Subgroup

/-- **The permutation character of `Sₙ ⧸ H` in terms of the Specht characters.** The number of
cosets of `H` fixed by `σ` is the sum of the values `χ^μ(σ)`, each multiplied by the dimension of
the `H`-invariants of `S^μ`. -/
theorem natCard_fixedBy_quotient_eq_sum_finrank_invariants_mul_spechtChar
    (H : Subgroup (Perm (Fin n))) (σ : Perm (Fin n)) :
    (Nat.card (fixedBy (Perm (Fin n) ⧸ H) σ) : ℤ) =
      ∑ μ : n.Partition, finrank ℚ (Representation.invariants
        ((spechtModule (R := ℚ) μ).ρ.comp H.subtype)) * spechtChar μ σ := by
  have h := eq_sum_spechtChar (ClassFunction.ofCharacter
    (Representation.ofMulAction ℚ (Perm (Fin n)) (Perm (Fin n) ⧸ H))) σ
  simp only [ClassFunction.ofCharacter_apply, char_ofMulAction] at h
  rw [← Int.cast_inj (α := ℚ)]
  push_cast
  refine h.trans (sum_congr rfl fun μ _ ↦ ?_)
  have hμ := congrArg (Int.cast : ℤ → ℚ)
    (Representation.natCard_mul_finrank_invariants_of_character_eq (spechtModule (R := ℚ) μ).ρ
      (fun τ ↦ (spechtChar_cast μ τ).symm) H)
  rw [Nat.card_perm, Nat.card_fin] at hμ
  push_cast at hμ
  rw [mul_eq_mul_right_iff]
  exact .inl <| (inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)).2 hμ.symm

/-- **The invariants of the Specht modules count double cosets.** For two subgroups `H` and `K` of
`Sₙ`, the products of the dimensions of the `H`-invariants and of the `K`-invariants of `S^μ` add up
to the number of double cosets `H \ Sₙ / K`. -/
theorem sum_finrank_invariants_spechtModule_mul_finrank_invariants_spechtModule
    (H K : Subgroup (Perm (Fin n))) :
    ∑ μ : n.Partition,
        finrank ℚ (Representation.invariants ((spechtModule (R := ℚ) μ).ρ.comp H.subtype)) *
          finrank ℚ (Representation.invariants ((spechtModule (R := ℚ) μ).ρ.comp K.subtype)) =
      Nat.card (DoubleCoset.Quotient (H : Set (Perm (Fin n))) K) := by
  have hn : (Nat.card (Perm (Fin n)) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h := sum_card_fixedBy_mul_card_fixedBy_eq_card_doubleCosetQuotient_mul_card_group H K
  rw [← Nat.cast_inj (R := ℤ)] at h ⊢
  refine mul_right_cancel₀ hn (Eq.trans ?_ (h.trans (Nat.cast_mul _ _)))
  push_cast
  simp_rw [H.natCard_fixedBy_quotient_eq_sum_finrank_invariants_mul_spechtChar, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [mul_assoc, mul_comm _ (Nat.card _ : ℤ),
    Representation.natCard_mul_finrank_invariants_of_character_eq (spechtModule (R := ℚ) μ).ρ
      (fun τ ↦ (spechtChar_cast μ τ).symm) K, mul_sum]
  exact sum_congr rfl fun σ _ ↦ by ring

end Subgroup
