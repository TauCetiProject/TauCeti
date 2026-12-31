/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# Compact sets in the general linear group

Over a Hausdorff topological commutative ring, the inverse of a matrix is its adjugate divided by
its determinant. So a set of invertible matrices is relatively compact as soon as the matrices and
their determinants stay in compact sets of matrices and of units.

## Main results

* `Matrix.GeneralLinearGroup.isCompact_setOf_val_mem_and_det_mem`: the invertible matrices in a
  compact set of matrices with determinant in a compact set of units form a compact set.
-/

public section

open Set
open scoped MatrixGroups

namespace Matrix.GeneralLinearGroup

/-- **Compact sets in `GL ι R`.** Over a Hausdorff topological commutative ring, the invertible
matrices which lie in a compact set of matrices and whose determinant lies in a compact set of units
form a compact set. -/
theorem isCompact_setOf_val_mem_and_det_mem {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {M : Set (Matrix ι ι R)}
    (hM : IsCompact M) {D : Set Rˣ} (hD : IsCompact D) :
    IsCompact {A : GL ι R | A.val ∈ M ∧ det A ∈ D} := by
  -- `A⁻¹` is `(det A)⁻¹ • adjugate A`
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage
    ((hM.prod hD).image (f := fun p : Matrix ι ι R × Rˣ ↦
      (p.1, MulOpposite.op (((p.2⁻¹ : Rˣ) : R) • p.1.adjugate))) (by fun_prop))).of_isClosed_subset
    ((hM.isClosed.preimage Units.continuous_val).inter
      (hD.isClosed.preimage GeneralLinearGroup.continuous_det)) ?_
  rintro A ⟨hA, hdet⟩
  have hinv : ((A⁻¹ : GL ι R) : Matrix ι ι R) =
      (((det A)⁻¹ : Rˣ) : R) • (A : Matrix ι ι R).adjugate := by
    rw [coe_units_inv, inv_def, ← val_det_apply, Ring.inverse_unit]
  rw [mem_preimage, Units.embedProduct_apply, hinv]
  exact mem_image_of_mem _ (mk_mem_prod hA hdet)

end Matrix.GeneralLinearGroup
