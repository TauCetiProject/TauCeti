/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Data.Matrix.Block

/-!
# Block-diagonal matrices, topologically

For the entrywise topologies, the block-diagonal embedding `(A, B) ↦ Matrix.fromBlocks A 0 0 B` of
`Matrix.fromBlocksRingHom` is a continuous algebra homomorphism.

## Main definitions

* `Matrix.fromBlocksContinuousAlgHom`: the block-diagonal embedding as a continuous algebra
  homomorphism.
-/

public section

namespace Matrix

/-- The block-diagonal embedding `(A, B) ↦ Matrix.fromBlocks A 0 0 B` as a continuous algebra
homomorphism, for the entrywise topologies. -/
def fromBlocksContinuousAlgHom (S m n R : Type*) [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommSemiring S] [Semiring R] [Algebra S R] [TopologicalSpace R] :
    Matrix m m R × Matrix n n R →A[S] Matrix (m ⊕ n) (m ⊕ n) R where
  __ := fromBlocksRingHom m n R
  commutes' a := by
    simp [Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul]
  cont := (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).congr
    fun p ↦ (fromBlocksRingHom_apply p).symm

/-- Applying `Matrix.fromBlocksContinuousAlgHom` forms the block-diagonal matrix. -/
@[simp]
theorem fromBlocksContinuousAlgHom_apply {S m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommSemiring S] [Semiring R] [Algebra S R] [TopologicalSpace R]
    (p : Matrix m m R × Matrix n n R) :
    fromBlocksContinuousAlgHom S m n R p = fromBlocks p.1 0 0 p.2 :=
  fromBlocksRingHom_apply p

end Matrix
