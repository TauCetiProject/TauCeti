/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Block-diagonal principal levels

Restriction along the block-diagonal embedding of finite adelic general linear groups
pulls back a principal congruence level to the product of the levels on its blocks.
-/

public section

open Matrix TauCeti

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A block-diagonal matrix belongs to a principal level if and only if both blocks
belong to that level in their respective ranks. -/
@[simp] theorem fromBlocksGL_mem_principalLevel_iff (N : Ideal R)
    (g : GL ι 𝔸ᶠ[R, K]) (h : GL κ 𝔸ᶠ[R, K]) :
    fromBlocksGL (g, h) ∈ principalLevel K (ι ⊕ κ) N ↔
      g ∈ principalLevel K ι N ∧ h ∈ principalLevel K κ N := by
  simp only [mem_principalLevel_iff]
  constructor
  · rintro ⟨hint, hinv, hred⟩
    simp only [← map_inv, Prod.inv_mk, coe_fromBlocksGL] at hinv
    refine ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩,
      ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
    · simpa only [coe_fromBlocksGL, fromBlocks_apply₁₁] using hint (.inl i) (.inl j)
    · exact hinv (.inl i) (.inl j)
    · simpa [coe_fromBlocksGL, Matrix.one_apply] using hred (.inl i) (.inl j)
    · simpa only [coe_fromBlocksGL, fromBlocks_apply₂₂] using hint (.inr i) (.inr j)
    · exact hinv (.inr i) (.inr j)
    · simpa [coe_fromBlocksGL, Matrix.one_apply] using hred (.inr i) (.inr j)
  · rintro ⟨⟨hg, hgi, hgr⟩, ⟨hh, hhi, hhr⟩⟩
    have hint (i j : ι ⊕ κ) : (↑(fromBlocksGL (g, h)) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[R, K]) i j ∈
        integralAdeles R K := by
      cases i <;> cases j <;> simp [coe_fromBlocksGL, hg, hh]
    refine ⟨hint, ?_, ?_⟩
    · intro i j
      simp only [← map_inv, Prod.inv_mk, coe_fromBlocksGL]
      cases i <;> cases j
      · exact hgi _ _
      · exact (integralAdeles R K).zero_mem
      · exact (integralAdeles R K).zero_mem
      · exact hhi _ _
    · intro i j
      cases i <;> cases j
      · simpa [coe_fromBlocksGL, Matrix.one_apply] using hgr _ _
      · simp only [Matrix.one_apply, reduceCtorEq, ite_false, sub_zero, coe_fromBlocksGL,
          fromBlocks_apply₁₂]
        exact (completedIdeal K N).zero_mem
      · simp only [Matrix.one_apply, reduceCtorEq, ite_false, sub_zero, coe_fromBlocksGL,
          fromBlocks_apply₂₁]
        exact (completedIdeal K N).zero_mem
      · simpa [coe_fromBlocksGL, Matrix.one_apply] using hhr _ _

end IsDedekindDomain.FiniteAdeleRing
