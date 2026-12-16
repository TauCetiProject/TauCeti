/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.NormalForm
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# The block subgroups `O(1)^a × SO(2)^b` of the orthogonal group

For finite index types `ι` and `κ`, the group `O(1)^ι × SO(2)^κ` acts on `ℝ^(ι ⊕ 2κ)`
block-diagonally: the factor `u j ∈ O(1) = {±1}` acts on the `j`-th coordinate line and the factor
`R k ∈ SO(2)` rotates the `k`-th coordinate plane. Composing with a reindexing
`e : ι ⊕ Fin 2 × κ ≃ n` of the coordinates gives a continuous injective homomorphism of topological
groups

`TauCeti.orthogonalBlockHom e : O(1)^ι × SO(2)^κ →ₜ* O(n)`,

whose image is a *block subgroup* of `O(n)`. Its value is the block matrix
`diag(u 1, …, u a, R 1, …, R b)`, and its determinant is the product of the signs `u j`
(`TauCeti.det_orthogonalBlockHom`), so the block subgroups detect the determinant, which the
connected subgroup `SO(n)` cannot.

The real normal form of an orthogonal matrix
(`Matrix.exists_mem_orthogonalGroup_transpose_mul_mul_eq_reindex_diagonalRotationBlockMatrix`)
says that the block subgroups meet every conjugacy class of `O(n)`: every orthogonal matrix is
conjugate in `O(n)` to an element of some block subgroup
(`TauCeti.exists_mul_orthogonalBlockHom_mul_inv_eq`). Since characters are class functions, this
is what makes restriction to the block subgroups detect the representation ring of `O(n)`, the
reduction Atiyah and Singer use to compute the `O(n)`-equivariant index of the Bott class.

## Main definitions

* `TauCeti.orthogonalBlockHom e`: the block embedding `O(1)^ι × SO(2)^κ →ₜ* O(n)` along the
  reindexing `e : ι ⊕ Fin 2 × κ ≃ n`.

## Main results

* `TauCeti.coe_orthogonalBlockHom_apply`: its value is the reindexed block-diagonal matrix.
* `TauCeti.orthogonalBlockHom_injective`: it is injective.
* `TauCeti.det_orthogonalBlockHom`: its determinant is the product of the `O(1)` factors.
* `TauCeti.exists_mul_orthogonalBlockHom_mul_inv_eq`: every element of `O(n)` is conjugate to an
  element of a block subgroup.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §4, for the reduction from `O(n)` to the subgroups `O(1)^a × SO(2)^b`.
-/

public section

open Matrix

namespace TauCeti

variable {ι κ n : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n]
  [DecidableEq n]

variable (ι) in
/-- The diagonal embedding `O(1)^ι →ₜ* O(ι)` of a family of signs. -/
private def signDiagonalHom : (ι → orthogonalGroup (Fin 1) ℝ) →ₜ* orthogonalGroup ι ℝ where
  toFun u := ⟨diagonal fun j ↦ (u j : Matrix (Fin 1) (Fin 1) ℝ) 0 0,
    diagonal_mem_unitary.2 <| Pi.mem_unitary_iff.2 fun j ↦ by
      -- The entry of a `1 × 1` orthogonal matrix is a sign.
      simpa using (unitaryUniqueContinuousMulEquiv (Fin 1) ℝ (u j)).property⟩
  map_one' := Subtype.ext <| by simp
  map_mul' u v := Subtype.ext <| by simp [diagonal_mul_diagonal, Matrix.mul_apply]
  continuous_toFun := continuous_induced_rng.2 <| by
    simp only [Function.comp_def]
    exact Continuous.matrix_diagonal <| continuous_pi fun j ↦
      Continuous.matrix_elem (by fun_prop) 0 0

/-- The value of the sign embedding is the diagonal matrix of the signs. -/
private theorem coe_signDiagonalHom_apply (u : ι → orthogonalGroup (Fin 1) ℝ) :
    (signDiagonalHom ι u : Matrix ι ι ℝ) =
      diagonal fun j ↦ (u j : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
  rfl

/-- The sign embedding is injective. -/
private theorem signDiagonalHom_injective : Function.Injective (signDiagonalHom ι) := by
  intro u v h
  have h' := congrArg Subtype.val h
  simp only [coe_signDiagonalHom_apply, diagonal_eq_diagonal_iff] at h'
  refine funext fun j ↦ Subtype.ext ?_
  ext a b
  simpa [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b] using h' j

variable (κ) in
/-- The block-diagonal embedding `SO(2)^κ →ₜ* O(2κ)` of a family of rotations. -/
private def rotationBlockDiagonalHom :
    (κ → specialOrthogonalGroup (Fin 2) ℝ) →ₜ* orthogonalGroup (Fin 2 × κ) ℝ where
  toFun R := ⟨blockDiagonal fun k ↦ (R k : Matrix (Fin 2) (Fin 2) ℝ),
    blockDiagonal_mem_unitary_iff.2 fun k ↦ (R k).property.1⟩
  map_one' := Subtype.ext blockDiagonal_one
  map_mul' R S := Subtype.ext <| by simp [blockDiagonal_mul]
  continuous_toFun := continuous_induced_rng.2 <| by
    simp only [Function.comp_def]
    exact Continuous.matrix_blockDiagonal <| continuous_pi fun k ↦ by fun_prop

/-- The value of the rotation embedding is the block-diagonal matrix of the rotations. -/
private theorem coe_rotationBlockDiagonalHom_apply (R : κ → specialOrthogonalGroup (Fin 2) ℝ) :
    (rotationBlockDiagonalHom κ R : Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ) =
      blockDiagonal fun k ↦ (R k : Matrix (Fin 2) (Fin 2) ℝ) :=
  rfl

/-- The rotation embedding is injective. -/
private theorem rotationBlockDiagonalHom_injective :
    Function.Injective (rotationBlockDiagonalHom κ) := fun R S h ↦ by
  have h' := congrArg Subtype.val h
  rw [coe_rotationBlockDiagonalHom_apply, coe_rotationBlockDiagonalHom_apply,
    blockDiagonal_inj] at h'
  exact funext fun k ↦ Subtype.ext <| congrFun h' k

variable (ι κ) in
/-- The block-diagonal embedding `O(1)^ι × SO(2)^κ →ₜ* O(ι ⊕ 2κ)`, before reindexing: the
block-diagonal sum of the sign and rotation embeddings. -/
private def orthogonalBlockHomAux :
    (ι → orthogonalGroup (Fin 1) ℝ) × (κ → specialOrthogonalGroup (Fin 2) ℝ) →ₜ*
      orthogonalGroup (ι ⊕ Fin 2 × κ) ℝ :=
  ⟨UnitaryGroup.sum.comp ((signDiagonalHom ι).toMonoidHom.prodMap
    (rotationBlockDiagonalHom κ).toMonoidHom),
    UnitaryGroup.continuous_sum.comp <|
      (signDiagonalHom ι).continuous.prodMap (rotationBlockDiagonalHom κ).continuous⟩

/-- The unreindexed block embedding is the block-diagonal sum of its two factors. -/
private theorem orthogonalBlockHomAux_apply
    (p : (ι → orthogonalGroup (Fin 1) ℝ) × (κ → specialOrthogonalGroup (Fin 2) ℝ)) :
    orthogonalBlockHomAux ι κ p =
      UnitaryGroup.sum (signDiagonalHom ι p.1, rotationBlockDiagonalHom κ p.2) :=
  rfl

/-- **The block embedding** `O(1)^ι × SO(2)^κ →ₜ* O(n)` along a reindexing
`e : ι ⊕ Fin 2 × κ ≃ n` of the coordinates: the pair `(u, R)` goes to the orthogonal matrix that
multiplies the coordinate `e (inl j)` by the sign `u j` and rotates the coordinate plane of
`e (inr (0, k))` and `e (inr (1, k))` by `R k`. Its image is a block subgroup of `O(n)`. -/
noncomputable def orthogonalBlockHom (e : ι ⊕ Fin 2 × κ ≃ n) :
    (ι → orthogonalGroup (Fin 1) ℝ) × (κ → specialOrthogonalGroup (Fin 2) ℝ) →ₜ*
      orthogonalGroup n ℝ :=
  (unitaryReindexContinuousMulEquiv ℝ e).toContinuousMonoidHom.comp (orthogonalBlockHomAux ι κ)

/-- The value of the block embedding is the reindexed block-diagonal matrix with the signs `u j`
on the diagonal and the rotations `R k` as `2 × 2` blocks. -/
@[simp]
theorem coe_orthogonalBlockHom_apply (e : ι ⊕ Fin 2 × κ ≃ n)
    (p : (ι → orthogonalGroup (Fin 1) ℝ) × (κ → specialOrthogonalGroup (Fin 2) ℝ)) :
    (orthogonalBlockHom e p : Matrix n n ℝ) =
      reindex e e (fromBlocks (diagonal fun j ↦ (p.1 j : Matrix (Fin 1) (Fin 1) ℝ) 0 0) 0 0
        (blockDiagonal fun k ↦ (p.2 k : Matrix (Fin 2) (Fin 2) ℝ))) := by
  simp [orthogonalBlockHom, orthogonalBlockHomAux_apply, coe_signDiagonalHom_apply,
    coe_rotationBlockDiagonalHom_apply]

/-- The block embedding is injective, so `O(1)^ι × SO(2)^κ` is isomorphic to its image. -/
theorem orthogonalBlockHom_injective (e : ι ⊕ Fin 2 × κ ≃ n) :
    Function.Injective (orthogonalBlockHom e) :=
  (unitaryReindexContinuousMulEquiv ℝ e).injective.comp <| UnitaryGroup.sum_injective.comp <|
    signDiagonalHom_injective.prodMap rotationBlockDiagonalHom_injective

/-- The determinant of an element of a block subgroup is the product of its `O(1)` factors: the
rotation blocks have determinant `1`. -/
theorem det_orthogonalBlockHom (e : ι ⊕ Fin 2 × κ ≃ n)
    (p : (ι → orthogonalGroup (Fin 1) ℝ) × (κ → specialOrthogonalGroup (Fin 2) ℝ)) :
    (orthogonalBlockHom e p : Matrix n n ℝ).det =
      ∏ j, (p.1 j : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
  have h (k : κ) := (mem_specialOrthogonalGroup_iff.1 (p.2 k).property).2
  simp [det_fromBlocks_zero₂₁, det_blockDiagonal, h]

/-- The `1 × 1` orthogonal matrix of a sign `ε = ±1`. -/
private def signOrthogonal {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : orthogonalGroup (Fin 1) ℝ :=
  ⟨diagonal fun _ ↦ ε, by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    rcases hε with rfl | rfl <;> norm_num⟩

/-- The block subgroup element with signs `ε j` and rotation angles `θ k` is the block matrix
`TauCeti.diagonalRotationBlockMatrix ε θ` of the real normal form, reindexed along `e`. -/
private theorem coe_orthogonalBlockHom_signOrthogonal_planeRotation (e : ι ⊕ Fin 2 × κ ≃ n)
    {ε : ι → ℝ} (hε : ∀ j, ε j = 1 ∨ ε j = -1) (θ : κ → ℝ) :
    (orthogonalBlockHom e (fun j ↦ signOrthogonal (hε j),
        fun k ↦ SpecialOrthogonalGroup.planeRotation (θ k)) : Matrix n n ℝ) =
      reindex e e (diagonalRotationBlockMatrix ε θ) := by
  simp [diagonalRotationBlockMatrix_def, signOrthogonal]

/-- **Every orthogonal matrix is conjugate into a block subgroup.** For every `g ∈ O(n)` there
are `s` signs and `r` rotations, a reindexing `e : Fin s ⊕ Fin 2 × Fin r ≃ n` and `c ∈ O(n)` such
that `g = c · orthogonalBlockHom e p · c⁻¹` for some `p ∈ O(1)^s × SO(2)^r`. This is the real
normal form of an orthogonal matrix read in the group `O(n)`. -/
theorem exists_mul_orthogonalBlockHom_mul_inv_eq (g : orthogonalGroup n ℝ) :
    ∃ (s r : ℕ) (e : Fin s ⊕ Fin 2 × Fin r ≃ n)
      (p : (Fin s → orthogonalGroup (Fin 1) ℝ) × (Fin r → specialOrthogonalGroup (Fin 2) ℝ))
      (c : orthogonalGroup n ℝ), c * orthogonalBlockHom e p * c⁻¹ = g := by
  obtain ⟨s, r, e, ε, θ, hε, -, P, hP, hPg⟩ :=
    exists_mem_orthogonalGroup_transpose_mul_mul_eq_reindex_diagonalRotationBlockMatrix g.property
  refine ⟨s, r, e, (fun j ↦ signOrthogonal (hε j),
    fun k ↦ SpecialOrthogonalGroup.planeRotation (θ k)), ⟨P, hP⟩, Subtype.ext ?_⟩
  -- `P` is orthogonal, so conjugating `Pᵀ g P` back by `P` recovers `g`.
  have hPt : P * Pᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hP
  simp only [Submonoid.coe_mul, coe_orthogonalBlockHom_signOrthogonal_planeRotation e hε θ, ← hPg,
    UnitaryGroup.inv_val, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPt, Matrix.one_mul, Matrix.mul_assoc, hPt,
    Matrix.mul_one]

end TauCeti
