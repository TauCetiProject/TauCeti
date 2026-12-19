/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.BlockSucc
import Mathlib.Topology.LocalAtTarget

/-!
# Topology of matrix stabilization

Appending a final identity block embeds the matrix space as a slice with prescribed
last row and column. This gives closed embeddings of the corresponding classical groups.
-/

public section

open Topology

namespace Matrix

variable {R : Type*} [Semiring R] [TopologicalSpace R] {n : ℕ}

/-- Extension by a final identity block is continuous in the entrywise topology. -/
@[fun_prop]
theorem continuous_blockSucc : Continuous (blockSucc (k := R) (n := n)) := by
  refine continuous_matrix fun i j ↦ ?_
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [blockSucc_last_last, blockSucc_last_castSucc, blockSucc_castSucc_last,
      blockSucc_castSucc_castSucc] <;> fun_prop

/-- Stabilization embeds the matrix space with its original topology. -/
theorem isEmbedding_blockSucc : IsEmbedding (blockSucc (k := R) (n := n)) :=
  Function.LeftInverse.isEmbedding
    (f := fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R ↦
      M.submatrix Fin.castSucc Fin.castSucc)
    submatrix_blockSucc_castSucc (continuous_id.matrix_submatrix _ _) continuous_blockSucc

/-- Over a T₁ space the image of stabilization is closed. -/
theorem isClosedEmbedding_blockSucc [T1Space R] :
    IsClosedEmbedding (blockSucc (k := R) (n := n)) := by
  refine ⟨isEmbedding_blockSucc, ?_⟩
  let e := blockSucc (1 : Matrix (Fin n) (Fin n) R)
  have hr : Set.range (blockSucc (k := R) (n := n)) =
      {M | M (Fin.last n) = e (Fin.last n)} ∩
      {M | Mᵀ (Fin.last n) = eᵀ (Fin.last n)} := by
    ext M
    constructor
    · rintro ⟨A, rfl⟩
      constructor <;> funext i <;> induction i using Fin.lastCases <;> simp [e, -blockSucc_one]
    · rintro ⟨hr, hc⟩
      refine ⟨M.submatrix Fin.castSucc Fin.castSucc, ?_⟩
      ext i j
      induction i using Fin.lastCases with
      | last =>
        rw [congrFun hr j]
        induction j using Fin.lastCases <;> simp [e, -blockSucc_one]
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa [e, -blockSucc_one] using (congrFun hc i.castSucc).symm
        | cast j => simp
  rw [hr]
  exact (isClosed_singleton.preimage (continuous_apply _)).inter
    (isClosed_singleton.preimage ((continuous_apply _).comp continuous_id.matrix_transpose))

/-- Stabilization restricts to a closed embedding when the source is the preimage
of the target. -/
theorem isClosedEmbedding_blockSucc_restrict [T1Space R]
    {S : Set (Matrix (Fin n) (Fin n) R)} {T : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) R)}
    {f : S → T} (h : ∀ M, blockSucc M ∈ T ↔ M ∈ S) (hf : ∀ M, (f M).val = blockSucc M.val) :
    IsClosedEmbedding f := by
  have he : S = blockSucc ⁻¹' T := Set.ext fun M ↦ (h M).symm
  convert (isClosedEmbedding_blockSucc.restrictPreimage T).comp
    (Homeomorph.setCongr he).isClosedEmbedding using 1
  exact funext fun M ↦ Subtype.ext (hf M)

end Matrix
