/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Prod
public import Mathlib.RingTheory.GradedAlgebra.Basic

import TauCeti.Algebra.DirectSum.Internal

/-!
# Coordinatewise products of graded algebras

The product of two internal decompositions has degree `i` piece `(𝒜 i).prod (ℬ i)`.
Its components are obtained by decomposing each coordinate. Multiplication and the unit
respect these pieces when the original decompositions are graded algebras.
-/

public section

variable {R ι A B : Type*} [Semiring R] [DecidableEq ι]
  [AddCommMonoid A] [AddCommMonoid B] [Module R A] [Module R B]
  (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B)
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]

/-- Coordinatewise product pieces form an internal decomposition. -/
noncomputable instance DirectSum.instDecompositionProd :
    DirectSum.Decomposition (fun i ↦ (𝒜 i).prod (ℬ i)) := by
  let G := TauCeti.InternalGrading.ofDecomposition 𝒜
  let H := TauCeti.InternalGrading.ofDecomposition ℬ
  have hpieces : (G.prod H).piece = fun i ↦ (𝒜 i).prod (ℬ i) := by
    funext i
    simp only [G, H, TauCeti.InternalGrading.prod_piece,
      TauCeti.InternalGrading.ofDecomposition_piece]
  rw [← hpieces]
  exact (G.prod H).isInternal.chooseDecomposition

/-- The homogeneous component of a pair is the pair of its homogeneous components. -/
@[simp]
theorem DirectSum.coe_decompose_prod (x : A × B) (i : ι) :
    (DirectSum.decompose (fun i ↦ (𝒜 i).prod (ℬ i)) x i : A × B) =
      ((DirectSum.decompose 𝒜 x.1 i : A), (DirectSum.decompose ℬ x.2 i : B)) := by
  apply Prod.ext
  · exact DirectSum.map_decompose_shift (fun i ↦ (𝒜 i).prod (ℬ i)) 𝒜
      (LinearMap.fst R A B).toAddMonoidHom id Function.injective_id
      (fun _ _ hx ↦ (Submodule.mem_prod.mp hx).1) i x
  · exact DirectSum.map_decompose_shift (fun i ↦ (𝒜 i).prod (ℬ i)) ℬ
      (LinearMap.snd R A B).toAddMonoidHom id Function.injective_id
      (fun _ _ hx ↦ (Submodule.mem_prod.mp hx).2) i x

variable {R ι A B : Type*} [CommSemiring R] [AddMonoid ι] [DecidableEq ι]
  [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
  (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B)
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The product of two graded algebras has coordinatewise homogeneous pieces. -/
noncomputable instance GradedAlgebra.instProd :
    GradedAlgebra (fun i ↦ (𝒜 i).prod (ℬ i)) where
  toDecomposition := DirectSum.instDecompositionProd 𝒜 ℬ
  one_mem := ⟨SetLike.one_mem_graded 𝒜, SetLike.one_mem_graded ℬ⟩
  mul_mem _ _ _ _ ha hb := ⟨SetLike.mul_mem_graded ha.1 hb.1, SetLike.mul_mem_graded ha.2 hb.2⟩
