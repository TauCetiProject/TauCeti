/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Semicontinuity of the rank of a matrix

Over a topological field whose points are closed, the matrices of rank at least `p` are those with
a nonzero minor of size `p`. They form an open set, so the rank is lower semicontinuous.

## Main results

* `Matrix.lowerSemicontinuous_rank`: the rank of a matrix is a lower semicontinuous function.
-/

public section

namespace Matrix

/-- **The rank of a matrix is lower semicontinuous**: every matrix has a neighbourhood on which the
rank does not drop. -/
theorem lowerSemicontinuous_rank {m n K : Type*} [Finite m] [Finite n] [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    LowerSemicontinuous (rank : Matrix m n K → ℕ) := by
  refine lowerSemicontinuous_iff_isOpen_preimage.2 fun p ↦ ?_
  have : rank ⁻¹' Set.Ioi p = ⋃ (r : Fin (p + 1) ↪ m) (c : Fin (p + 1) ↪ n),
      {A : Matrix m n K | (A.submatrix r c).det ≠ 0} := by
    ext A
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact Nat.succ_le_iff.symm.trans le_rank_iff_exists_det_submatrix_ne_zero
  rw [this]
  exact isOpen_iUnion fun r ↦ isOpen_iUnion fun c ↦
    isOpen_compl_singleton.preimage (continuous_id.matrix_submatrix r c).matrix_det

end Matrix
