/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.Group.Units

/-!
# Continuity of block diagonal and block unipotent invertible matrices

The homomorphism `TauCeti.fromBlocksGL : GL m R × GL n R →* GL (m ⊕ n) R`, `(a, b) ↦ diag(a, b)`,
is continuous (`TauCeti.continuous_fromBlocksGL`). The same holds for the block-diagonal embedding
`TauCeti.blockDiagonal'GL R κ : (∀ i, GL (κ i) R) →* GL (Σ i, κ i) R` of a finite family
(`TauCeti.continuous_blockDiagonal'GL`), and this embedding is a closed embedding if
points of `R` are closed (`TauCeti.isClosedEmbedding_blockDiagonal'GL`). The block unipotent matrix
`[[1, X], [0, 1]]` depends continuously on `X` (`TauCeti.continuous_upperBlockGL`).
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

/-- The image of the block-diagonal embedding `(gᵢ) ↦ diag(gᵢ)` consists of the invertible matrices
which are block diagonal together with their inverse. -/
private theorem range_blockDiagonal'GL {ι R : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Semiring R] :
    Set.range (blockDiagonal'GL R κ) =
      {u | ∀ i j, i.1 ≠ j.1 → u.val i j = 0 ∧ u⁻¹.val i j = 0} := by
  ext u
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨g, rfl⟩ i j hij
    rw [← map_inv, coe_blockDiagonal'GL, coe_blockDiagonal'GL]
    exact ⟨blockDiagonal'_apply_ne _ _ _ hij, blockDiagonal'_apply_ne _ _ _ hij⟩
  · have h (A : Matrix (Σ i, κ i) (Σ i, κ i) R) (hA : ∀ i j, i.1 ≠ j.1 → A i j = 0) :
        blockDiagonal' (blockDiag' A) = A := by
      ext ⟨i, a⟩ ⟨j, b⟩
      obtain rfl | hij := eq_or_ne i j
      · simp [blockDiag'_apply]
      · rw [blockDiagonal'_apply_ne _ _ _ hij, hA _ _ hij]
    have h₁ := h u.val fun i j hij ↦ (hu i j hij).1
    have h₂ := h u⁻¹.val fun i j hij ↦ (hu i j hij).2
    refine ⟨fun k ↦ ⟨blockDiag' u.val k, blockDiag' u⁻¹.val k, congrFun (?_ :
      (fun k ↦ blockDiag' u.val k * blockDiag' u⁻¹.val k) = 1) k, congrFun (?_ :
      (fun k ↦ blockDiag' u⁻¹.val k * blockDiag' u.val k) = 1) k⟩, Units.ext ?_⟩
    · exact blockDiagonal'_injective (by rw [blockDiagonal'_mul, h₁, h₂, u.mul_inv,
        blockDiagonal'_one])
    · exact blockDiagonal'_injective (by rw [blockDiagonal'_mul, h₁, h₂, u.inv_mul,
        blockDiagonal'_one])
    · rw [coe_blockDiagonal'GL]
      exact h₁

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
    exact coe_blockDiagonal'GL g
  · rw [range_blockDiagonal'GL]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      (isClosed_singleton.preimage (Units.continuous_val.matrix_elem i j)).inter
        (isClosed_singleton.preimage (Units.continuous_coe_inv.matrix_elem i j))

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

end TauCeti
