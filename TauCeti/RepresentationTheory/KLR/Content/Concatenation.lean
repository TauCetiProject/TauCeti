/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic
public import TauCeti.RepresentationTheory.KLR.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.Content.Basic
public import TauCeti.RingTheory.Idempotents.TensorProduct

/-!
# Content projections placed on a block

A block map places the quiver Hecke algebra on `n` strands on `n` consecutive strands of a larger
one. This file records how the image of a content projection `e(ν)` interacts with the sequence
idempotents of the larger algebra: `e(l)` survives multiplication by it exactly when `l` has
content `ν` on the block. It also proves transitivity of block projections under the
prefix-content hypothesis used for iterated restriction. The concatenation idempotent
`concatIdempotent` is the image of `e(β) ⊗ e(ν)` under concatenation. Every sequence of content
`β + ν` is a shuffle of a concatenation of sequences of contents `β` and `ν`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

section ConcatIdempotent

variable (P) (n m : ℕ) (β ν : I →₀ ℕ)

/-! ### The idempotent `e(β, ν)` -/

/-- The idempotent `e(β, ν)` of `Rₙ₊ₘ`: the image under concatenation of the tensor product of
the content idempotents `e(β)` of `Rₙ` and `e(ν)` of `Rₘ`. It is zero unless `β` has height `n`
and `ν` has height `m`. -/
def concatIdempotent : QuiverHeckeAlgebra P (n + m) :=
  concat P n m (contentIdempotent β ⊗ₜ[k] contentIdempotent ν)

theorem concatIdempotent_def :
    concatIdempotent P n m β ν = concat P n m (contentIdempotent β ⊗ₜ[k] contentIdempotent ν) :=
  (rfl)

/-- `e(β, ν)` is the sum of the idempotents `e(ij)` over the sequences `i` of content `β` and `j`
of content `ν`. -/
theorem concatIdempotent_eq_sum :
    concatIdempotent P n m β ν =
      ∑ i : Fin n → I with content i = β, ∑ j : Fin m → I with content j = ν,
        e (P := P) (Fin.append i j) := by
  rw [concatIdempotent_def, contentIdempotent_def, contentIdempotent_def, TensorProduct.sum_tmul,
    map_sum]
  simp only [TensorProduct.tmul_sum, map_sum, concat_e_tmul_e]

theorem isIdempotentElem_concatIdempotent : IsIdempotentElem (concatIdempotent P n m β ν) :=
  ((isIdempotentElem_contentIdempotent β).tmul (isIdempotentElem_contentIdempotent ν)).map
    (concat P n m)

/-- `e(β, ν)` lies under the content idempotent `e(β + ν)`. -/
@[simp]
theorem contentIdempotent_add_mul_concatIdempotent :
    contentIdempotent (β + ν) * concatIdempotent P n m β ν = concatIdempotent P n m β ν := by
  rw [concatIdempotent_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [content_append, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]

@[simp]
theorem concatIdempotent_mul_contentIdempotent_add :
    concatIdempotent P n m β ν * contentIdempotent (β + ν) = concatIdempotent P n m β ν := by
  rw [← (isMulCentral_contentIdempotent (β + ν)).comm,
    contentIdempotent_add_mul_concatIdempotent]

/-- `e(β, ν)` fixes the idempotent of a concatenation `ij` when `i` has content `β` and `j` has
content `ν`, and is orthogonal to it otherwise. -/
@[simp]
theorem concatIdempotent_mul_e_append (i : Fin n → I) (j : Fin m → I) :
    concatIdempotent P n m β ν * e (Fin.append i j) =
      if content i = β ∧ content j = ν then e (Fin.append i j) else 0 := by
  rw [concatIdempotent_def, ← concat_e_tmul_e, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    contentIdempotent_mul_e, contentIdempotent_mul_e]
  split_ifs <;> simp_all

/-- `e(β, ν)` fixes the idempotent of a concatenation `ij` when `i` has content `β` and `j` has
content `ν`, and is orthogonal to it otherwise. -/
@[simp]
theorem e_append_mul_concatIdempotent (i : Fin n → I) (j : Fin m → I) :
    e (Fin.append i j) * concatIdempotent P n m β ν =
      if content i = β ∧ content j = ν then e (Fin.append i j) else 0 := by
  rw [concatIdempotent_def, ← concat_e_tmul_e, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    e_mul_contentIdempotent, e_mul_contentIdempotent]
  split_ifs <;> simp_all

/-- `e(β, ν)` commutes with every sequence idempotent. -/
theorem commute_concatIdempotent_e (q : Fin (n + m) → I) :
    Commute (concatIdempotent P n m β ν) (e q) := by
  rw [← Fin.append_castAdd_natAdd (f := q)]
  exact (concatIdempotent_mul_e_append P n m β ν _ _).trans
    (e_append_mul_concatIdempotent P n m β ν _ _).symm

end ConcatIdempotent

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

variable {n m : ℕ} {β ν : I →₀ ℕ}

/-! ### Shuffles of concatenated sequences -/

omit [Fintype I] in
/-- **A sequence of content `β + ν` is a shuffled concatenation.** If `β` and `ν` have heights `n`
and `m`, every sequence of content `β + ν` is `(ij) ∘ u⁻¹` for a sequence `i` of content `β`, a
sequence `j` of content `ν` and an `(n, m)`-shuffle `u`. -/
theorem exists_append_comp_symm_eq (hβ : β.degree = n) (hν : ν.degree = m) {q : Fin (n + m) → I}
    (hq : content q = β + ν) :
    ∃ i : Fin n → I, ∃ j : Fin m → I, ∃ u : Equiv.Perm (Fin (n + m)),
      content i = β ∧ content j = ν ∧
        (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u ∧
          Fin.append i j ∘ u.symm = q := by
  obtain ⟨i, rfl⟩ := exists_content_iff.mpr hβ
  obtain ⟨j, rfl⟩ := exists_content_iff.mpr hν
  obtain ⟨w, rfl⟩ := content_eq_content_iff.mp (hq.trans (content_append i j).symm)
  -- Factor `w⁻¹ = u (σ ⊕ τ)`; the block permutation is absorbed into `i` and `j`.
  obtain ⟨⟨u, σ, τ⟩, huw⟩ := (minimalCosetRepProdFinSumPermEquiv n m).surjective w⁻¹
  rw [minimalCosetRepProdFinSumPermEquiv_apply] at huw
  refine ⟨i ∘ ⇑σ⁻¹, j ∘ ⇑τ⁻¹, u, content_comp_perm i _, content_comp_perm j _, u.property, ?_⟩
  have hw : w = Equiv.Perm.finSumPerm σ⁻¹ τ⁻¹ * u.val⁻¹ := by
    rw [← inv_inv w, ← huw, mul_inv_rev, Equiv.Perm.finSumPerm_inv]
  rw [← Fin.append_comp_finSumPerm, hw, Function.comp_assoc, ← Equiv.Perm.inv_def,
    ← Equiv.Perm.coe_mul]

end QuiverHeckeAlgebra

end TauCeti.KLR
