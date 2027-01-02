/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Succ
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Matrix.Block.Succ

/-!
# Continuity of block diagonal and block unipotent invertible matrices

The homomorphism `TauCeti.fromBlocksGL : GL m R × GL n R →* GL (m ⊕ n) R`, `(a, b) ↦ diag(a, b)`,
is continuous (`TauCeti.continuous_fromBlocksGL`). The same holds for the block-diagonal embedding
`TauCeti.blockDiagonal'GL R κ : (∀ i, GL (κ i) R) →* GL (Σ i, κ i) R` of a finite family
(`TauCeti.continuous_blockDiagonal'GL`), and this embedding is a closed embedding if
points of `R` are closed (`TauCeti.isClosedEmbedding_blockDiagonal'GL`). The upper-left block
inclusion `TauCeti.glBlockSucc R n : GL (Fin n) R →* GL (Fin (n + 1)) R` is continuous
(`TauCeti.continuous_glBlockSucc`), and the block unipotent matrix `[[1, X], [0, 1]]` depends
continuously on `X` (`TauCeti.continuous_upperBlockGL`).
-/

public section

open Matrix

namespace TauCeti

/-- The block diagonal homomorphism `(a, b) ↦ diag(a, b)` is continuous on `GL m R × GL n R`. -/
@[fun_prop]
theorem continuous_fromBlocksGL {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Ring R] [TopologicalSpace R] :
    Continuous (fromBlocksGL : GL m R × GL n R →* GL (m ⊕ n) R) := by
  refine fromBlocksGL.continuous_iff_continuous_val.2 ?_
  simp only [coe_fromBlocksGL]
  exact (Units.continuous_val.comp continuous_fst).matrix_fromBlocks continuous_const
    continuous_const (Units.continuous_val.comp continuous_snd)

/-- The block-diagonal embedding `(gᵢ) ↦ diag(gᵢ)` is continuous on `∏ᵢ GL (κ i) R`. -/
@[fun_prop]
theorem continuous_blockDiagonal'GL {ι R : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Semiring R] [TopologicalSpace R] :
    Continuous (blockDiagonal'GL R κ) := by
  refine (blockDiagonal'GL R κ).continuous_iff_continuous_val.2 ?_
  simp only [coe_blockDiagonal'GL]
  exact Continuous.matrix_blockDiagonal' <| continuous_pi fun i ↦
    Units.continuous_val.comp (continuous_apply i)

/-- The block-diagonal embedding `(gᵢ) ↦ diag(gᵢ)` of `∏ᵢ GL (κ i) R` into `GL (Σ i, κ i) R` is a
closed embedding if points of `R` are closed. -/
theorem isClosedEmbedding_blockDiagonal'GL {ι R : Type*} {κ : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Semiring R] [TopologicalSpace R]
    [T1Space R] : Topology.IsClosedEmbedding (blockDiagonal'GL R κ) := by
  have h : Topology.IsEmbedding (blockDiagonal'RingHom κ R :
      (∀ i, Matrix (κ i) (κ i) R) →* Matrix (Σ i, κ i) (Σ i, κ i) R) :=
    Function.LeftInverse.isEmbedding (f := blockDiag') blockDiag'_blockDiagonal'
      continuous_id.matrix_blockDiag' continuous_id.matrix_blockDiagonal'
  refine ⟨?_, ?_⟩
  · convert (Topology.IsEmbedding.units_map h).comp
      (ContinuousMulEquiv.piUnits (M := fun i ↦ Matrix (κ i) (κ i) R)).symm.isEmbedding using 1
    ext g : 2
    simp [ContinuousMulEquiv.val_piUnits_symm_apply]
  · have hr : ((blockDiagonal'GL R κ).range : Set (GL (Σ i, κ i) R)) =
        Units.val ⁻¹' {M | ∀ i j, i.1 ≠ j.1 → M i j = (0 : Matrix (Σ i, κ i) (Σ i, κ i) R) i j} :=
      Set.ext fun _ ↦ SetLike.mem_coe.trans mem_range_blockDiagonal'GL_iff
    rw [← MonoidHom.coe_range, hr]
    exact (isClosed_setOfPred_forall_apply_eq (fun i j : Σ i, κ i ↦ i.1 ≠ j.1) 0).preimage
      Units.continuous_val

/-- The block unipotent matrix `[[1, X], [0, 1]]` depends continuously on `X`. -/
@[fun_prop]
theorem continuous_upperBlockGL {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Ring R] [TopologicalSpace R] [ContinuousNeg R] :
    Continuous (upperBlockGL : Matrix m n R → GL (m ⊕ n) R) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simp only [Function.comp_def, coe_upperBlockGL]
    exact continuous_const.matrix_fromBlocks continuous_id continuous_const continuous_const
  · simp only [upperBlockGL_inv, coe_upperBlockGL]
    exact continuous_const.matrix_fromBlocks continuous_neg continuous_const continuous_const

/-- The block inclusion `g ↦ diag(g, 1)` is continuous on `GL (Fin n) R`. -/
@[fun_prop]
theorem continuous_glBlockSucc {R : Type*} [Semiring R] [TopologicalSpace R] {n : ℕ} :
    Continuous (glBlockSucc R n) := by
  refine (glBlockSucc R n).continuous_iff_continuous_val.2 ?_
  simp only [coe_glBlockSucc]
  exact Matrix.continuous_blockSucc.comp Units.continuous_val

end TauCeti
