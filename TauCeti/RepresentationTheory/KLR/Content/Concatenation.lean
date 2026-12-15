/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Induction

/-!
# Content projections placed on a block

A block map places the quiver Hecke algebra on `n` strands on `n` consecutive strands of a larger
one. This file records how the image of a content projection `e(ν)` interacts with the sequence
idempotents of the larger algebra: `e(l)` survives multiplication by it exactly when `l` has
content `ν` on the block. It also proves transitivity of block projections under the
prefix-content hypothesis used for iterated restriction.
-/

public section

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

/-- A block content idempotent, cut down by a sequence idempotent of the larger algebra, survives
exactly when the larger sequence has the given content on the block. -/
@[simp]
theorem e_mul_blockMap_contentIdempotent {a n m : ℕ} (h : a + n ≤ m) (l : Fin m → I)
    (ν : I →₀ ℕ) :
    e l * blockMap P a n m h (contentIdempotent ν) =
      if content (fun r : Fin n ↦ l ⟨a + r, by omega⟩) = ν then e l else 0 := by
  rw [contentIdempotent_def, map_sum, Finset.mul_sum]
  simp only [e_mul_blockMap_e]
  rw [Finset.sum_ite_eq]
  simp

/-- **Transitivity of block projections.** Cutting by `e(β,ν)` on the first strands and then by
`e(β + ν, μ)` is cutting by `e(β, ρ)`, `ρ = ν + μ`, provided every sequence of content `ν + μ`
starts with one of content `ν`. -/
theorem blockMap_concatIdempotent_mul_concatIdempotent {n₁ n₂ n₃ M L : ℕ}
    (β ν μ : I →₀ ℕ) {ρ : I →₀ ℕ}
    (hνμ : ∀ j : Fin (n₂ + n₃) → I, content j = ν + μ →
      content (fun r : Fin n₂ ↦ j (Fin.castAdd n₃ r)) = ν)
    (hM : n₁ + n₂ = M) (hL : n₂ + n₃ = L) (hρ : ν + μ = ρ) :
    blockMap P 0 (n₁ + n₂) (M + n₃) (by omega) (concatIdempotent P n₁ n₂ β ν) *
        concatIdempotent P M n₃ (β + ν) μ =
      blockMap P 0 (n₁ + L) (M + n₃) (by omega) (concatIdempotent P n₁ L β ρ) := by
  subst hM hL hρ
  simp only [concatIdempotent_def, concat_tmul, map_mul, blockMap_blockMap, ← mul_assoc]
  refine eq_of_forall_e_mul_eq fun l ↦ ?_
  simp only [← mul_assoc, e_mul_blockMap_contentIdempotent, ite_mul, zero_mul, Nat.zero_add,
    ← ite_and]
  refine if_congr ?_ rfl rfl
  rw [← content_blocks_iff β ν μ hνμ l]
  tauto

end QuiverHeckeAlgebra

end TauCeti.KLR
