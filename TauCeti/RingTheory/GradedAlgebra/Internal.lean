/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.Algebra.Module.GradedModule.BaseChange
public import TauCeti.Algebra.Module.GradedModule.ChangeScalars
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

/-!
# Internal gradings of algebras

An internal grading of an algebra whose pieces multiply makes it a graded algebra. The pieces still
multiply after restriction of scalars, extension of scalars, and coarsening along an additive
homomorphism of the index monoids.

## Main definitions

* `TauCeti.InternalGrading.gradedAlgebra`: the graded algebra of a multiplicative internal grading.

## Main results

* `TauCeti.InternalGrading.instGradedMonoidRestrictScalarsPiece`,
  `TauCeti.InternalGrading.instGradedMonoidBaseChangePiece`,
  `TauCeti.InternalGrading.instGradedMonoidCoarsenPiece`: the three constructions preserve
  multiplicativity.
-/

public section

namespace TauCeti.InternalGrading

open scoped TensorProduct

variable {R A ι : Type*} [DecidableEq ι] [AddMonoid ι]

/-- An algebra with an internal grading whose pieces multiply is a graded algebra, with the
decomposition already chosen by the internal grading. It is not a global instance. -/
@[expose, instance_reducible]
noncomputable def gradedAlgebra [CommSemiring R] [Semiring A] [Algebra R A]
    (G : InternalGrading R A ι) [SetLike.GradedMonoid G.piece] : GradedAlgebra G.piece where

/-- Restricting scalars does not change the pieces, so they still multiply. -/
instance instGradedMonoidRestrictScalarsPiece {S : Type*} [Semiring R] [Semiring S] [Semiring A]
    [Module R A] [Module S A] [SMul S R] [IsScalarTower S R A] (G : InternalGrading R A ι)
    [SetLike.GradedMonoid G.piece] : SetLike.GradedMonoid (G.restrictScalars S).piece where
  one_mem := G.mem_restrictScalars_piece.2 (SetLike.one_mem_graded G.piece)
  mul_mem _ _ _ _ ha hb := G.mem_restrictScalars_piece.2 (SetLike.mul_mem_graded
    (G.mem_restrictScalars_piece.1 ha) (G.mem_restrictScalars_piece.1 hb))

/-- The scalar extensions of the pieces of a graded algebra multiply. -/
instance instGradedMonoidBaseChangePiece [CommSemiring R] [Semiring A] [Algebra R A]
    (G : InternalGrading R A ι) [SetLike.GradedMonoid G.piece] (S : Type*) [CommSemiring S]
    [Algebra R S] : SetLike.GradedMonoid (G.baseChange S).piece := by
  let := G.gradedAlgebra
  rw [funext (G.baseChange_piece S)]
  exact (GradedAlgebra.baseChange G.piece).toGradedMonoid

/-- The coarsened pieces of a graded algebra multiply. -/
instance instGradedMonoidCoarsenPiece {κ F : Type*} [DecidableEq κ] [AddMonoid κ] [FunLike F ι κ]
    [AddMonoidHomClass F ι κ] [Semiring R] [Semiring A] [Module R A] (G : InternalGrading R A ι)
    [SetLike.GradedMonoid G.piece] (f : F) : SetLike.GradedMonoid (G.coarsen f).piece := by
  rw [coarsen_piece]
  infer_instance

end TauCeti.InternalGrading
