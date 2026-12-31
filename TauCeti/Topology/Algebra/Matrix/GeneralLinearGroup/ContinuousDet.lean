/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# The determinant as a continuous homomorphism

The determinant `GL n R → Rˣ` over a topological commutative ring, as a continuous homomorphism, and
the resulting compactness criterion in `GL n R`: since the inverse of a matrix is its adjugate
divided by its determinant, a set of invertible matrices is relatively compact as soon as the
matrices and their determinants stay in compact subsets of `Matrix n n R` and of `Rˣ`.

## Main results

* `Matrix.GeneralLinearGroup.isCompact_setOf_val_mem_and_det_mem`: the invertible matrices in a
  compact set of matrices with determinant in a compact set of units form a compact set.
-/

public section

open Set

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R]

variable (n R) in
/-- The determinant of the general linear group as a continuous homomorphism to the units. -/
noncomputable def continuousDet : GL n R →ₜ* Rˣ := ⟨det, GeneralLinearGroup.continuous_det⟩

/-- The continuous determinant evaluates to the determinant. -/
@[simp]
theorem continuousDet_apply (g : GL n R) : continuousDet n R g = det g := (rfl)

/-- **Compact sets in `GL n R`.** The invertible matrices which lie in a compact set of matrices and
whose determinant lies in a compact set of units form a compact set. -/
theorem isCompact_setOf_val_mem_and_det_mem [T2Space R] {M : Set (Matrix n n R)}
    (hM : IsCompact M) {D : Set Rˣ} (hD : IsCompact D) :
    IsCompact {A : GL n R | A.val ∈ M ∧ det A ∈ D} := by
  -- `A⁻¹` is `(det A)⁻¹ • adjugate A`
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage
    ((hM.prod hD).image (f := fun p : Matrix n n R × Rˣ ↦
      (p.1, MulOpposite.op (((p.2⁻¹ : Rˣ) : R) • p.1.adjugate))) (by fun_prop))).of_isClosed_subset
    ((hM.isClosed.preimage Units.continuous_val).inter
      (hD.isClosed.preimage GeneralLinearGroup.continuous_det)) ?_
  rintro A ⟨hA, hdet⟩
  have hinv : ((A⁻¹ : GL n R) : Matrix n n R) =
      (((det A)⁻¹ : Rˣ) : R) • (A : Matrix n n R).adjugate := by
    rw [coe_units_inv, inv_def, ← val_det_apply, Ring.inverse_unit]
  rw [mem_preimage, Units.embedProduct_apply, hinv]
  exact mem_image_of_mem _ (mk_mem_prod hA hdet)

end Matrix.GeneralLinearGroup
