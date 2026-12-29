/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Prod
public import Mathlib.RingTheory.GradedAlgebra.Basic


/-!
# Coordinatewise products of graded algebras

The coordinatewise product decomposition `DirectSum.instDecompositionProd` has degree `i` piece
`(𝒜 i).prod (ℬ i)`. Multiplication and the unit respect these pieces when the original
decompositions are graded algebras.
-/

public section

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
