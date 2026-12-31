/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix

/-!
# The transpose of matrices, topologically

For the entrywise product topologies, `Matrix.transpose` is continuous in both directions, so it is
a homeomorphism `Matrix m n R ≃ₜ Matrix n m R`.

## Main definitions

* `Matrix.transposeHomeomorph`: `Matrix.transpose` as a homeomorphism.
-/

public section

namespace Matrix

variable (m n R : Type*) [TopologicalSpace R]

/-- `Matrix.transpose` as a homeomorphism `Matrix m n R ≃ₜ Matrix n m R`, for the entrywise
product topologies. -/
def transposeHomeomorph : Matrix m n R ≃ₜ Matrix n m R where
  toFun := transpose
  invFun := transpose
  left_inv := transpose_transpose
  right_inv := transpose_transpose
  continuous_toFun := continuous_id.matrix_transpose
  continuous_invFun := continuous_id.matrix_transpose

/-- The inverse of `Matrix.transposeHomeomorph` is again the transpose. -/
@[simp]
theorem transposeHomeomorph_symm :
    (transposeHomeomorph m n R).symm = transposeHomeomorph n m R :=
  (rfl)

variable {m n R}

/-- `Matrix.transposeHomeomorph` is the transpose. -/
@[simp]
theorem transposeHomeomorph_apply (A : Matrix m n R) : transposeHomeomorph m n R A = Aᵀ :=
  (rfl)

/-- Projecting a matrix onto its first `r` columns is open for the product topologies. -/
theorem isOpenMap_col_comp_castLE {r N : ℕ} (h : r ≤ N) :
    IsOpenMap fun A : Matrix m (Fin N) R ↦ A.col ∘ Fin.castLE h := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  have heq : (fun A : Matrix m (Fin (r + q)) R ↦ A.col ∘ Fin.castLE h) =
      Prod.fst ∘ (Fin.appendHomeomorph (X := m → R) r q).symm ∘
        ofHomeomorph.symm ∘ transposeHomeomorph m (Fin (r + q)) R := by
    funext A i j
    simp only [Function.comp_apply, col_apply, transposeHomeomorph_apply,
      coe_ofHomeomorph_symm, Fin.appendHomeomorph_symm_apply, of_symm_apply,
      transpose_apply, Fin.castAdd]
  rw [heq]
  exact isOpenMap_fst.comp ((Fin.appendHomeomorph (X := m → R) r q).symm.isOpenMap.comp
    (ofHomeomorph.symm.isOpenMap.comp (transposeHomeomorph m (Fin (r + q)) R).isOpenMap))

end Matrix
