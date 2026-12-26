/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Pairwise descent data for finite products

The Amitsur difference for a finite product of algebras vanishes modulo an ideal
if the corresponding differences vanish on all pairwise tensor products.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

/-- Pairwise matching modulo `K` implies matching for the product algebra.
The family may be empty. -/
theorem includeLeftSubRight_pi_mem_smul {A ι : Type*} [CommSemiring A] [Finite ι]
    (K : Ideal A) {B : ι → Type*} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)]
    (b : ∀ i, B i)
    (h : ∀ i j, b i ⊗ₜ[A] (1 : B j) - (1 : B i) ⊗ₜ[A] b j ∈
      (K • ⊤ : Submodule A (B i ⊗[A] B j))) :
    includeLeftSubRight A (∀ i, B i) b ∈ (K • ⊤ : Submodule A _) := by
  classical
  let := Fintype.ofFinite ι
  rw [includeLeftSubRight_apply, ← Finset.univ_sum_single b,
    ← Finset.univ_sum_single (1 : ∀ i, B i), TensorProduct.sum_tmul, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  have hm := Submodule.smul_top_le_comap_smul_top K
    (_root_.TensorProduct.map (LinearMap.single A B i) (LinearMap.single A B j)) (h i j)
  simpa only [Submodule.mem_comap, map_sub, _root_.TensorProduct.map_tmul,
    LinearMap.coe_single, Pi.one_apply] using hm

end Algebra.TensorProduct
