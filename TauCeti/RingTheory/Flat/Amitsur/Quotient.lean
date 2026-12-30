/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Descent modulo an ideal for the Amitsur equalizer

Let `K` be an ideal of `A` and `B` an `A`-algebra whose reduction modulo `K` is faithfully flat over
`A ⧸ K`; no flatness of `B` over `A` is assumed. If `b ⊗ 1` and `1 ⊗ b` agree modulo `K` in
`B ⊗[A] B`, then `b` is congruent modulo `K B` to an element of `A`, which is unique modulo `K`.

## Main results

* `Ideal.exists_forall_sub_mem_smul_iff_of_includeLeftSubRight_mem_smul`: existence of the
  element of `A`, together with the description of all the others.
-/

public section

open scoped TensorProduct

open Algebra.TensorProduct

namespace Ideal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- If the base change to `A/K` is faithfully flat, an element whose Amitsur difference
vanishes modulo `K` descends to a unique residue class modulo `K`. -/
theorem exists_forall_sub_mem_smul_iff_of_includeLeftSubRight_mem_smul (K : Ideal A)
    [Module.FaithfullyFlat (A ⧸ K) ((A ⧸ K) ⊗[A] B)] {b : B}
    (h : includeLeftSubRight A B b ∈ (K • ⊤ : Submodule A _)) :
    ∃ a : A, ∀ c : A, algebraMap A B c - b ∈ (K • ⊤ : Submodule A B) ↔ c - a ∈ K := by
  have he : includeLeftSubRight (A ⧸ K) ((A ⧸ K) ⊗[A] B) (1 ⊗ₜ[A] b) = 0 := by
    rw [← distribBaseChange_includeLeftSubRight_apply, LinearMap.lTensor_tmul]
    have hz := (Submodule.Quotient.mk_eq_zero _).mpr h
    rw [← _root_.TensorProduct.quotTensorEquivQuotSMul_symm_mk, hz, map_zero, map_zero]
  obtain ⟨x, hx⟩ := (Algebra.IsEffective.of_faithfullyFlat _ _ _).mp he
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Algebra.linearMap_apply] at hx
  refine ⟨a, fun c ↦ ?_⟩
  rw [← Ideal.Quotient.eq, ← (FaithfulSMul.algebraMap_injective (A ⧸ K)
    ((A ⧸ K) ⊗[A] B)).eq_iff, hx]
  rw [← (_root_.TensorProduct.quotTensorEquivQuotSMul B K).injective.eq_iff]
  simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    _root_.TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
    _root_.TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
    Algebra.smul_def c, mul_one, Submodule.Quotient.eq]

end Ideal
