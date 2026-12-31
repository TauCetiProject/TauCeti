/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.BigCell
public import TauCeti.Topology.Algebra.Group.Conjugacy
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Field

/-!
# The Weyl element and the open big cell of `GL₂`

Let `F` be a topological field, `B` the subgroup of upper triangular matrices of `GL₂(F)`, `N` the
subgroup of upper unitriangular matrices and `w` the Weyl element. The complement of `B` is the open
big cell `B w N`, and multiplication `B × N → B w N` is a homeomorphism. Its inverse reads off
`n = !![1, d / c; 0, 1]` from the second row `(c, d)` of a matrix. The Weyl element normalizes the
group of diagonal matrices, on which its conjugation exchanges the two entries.

## Main definitions

* `TauCeti.gl2WeylConj F`: conjugation by the Weyl element on the diagonal matrices.

## Main results

* `TauCeti.isBigCell_gl2WeylElement`: the open big cell of `GL₂(F)`.
-/

public section

open Matrix Topology

namespace TauCeti

section BigCell

variable {F : Type*} [Field F]

private theorem mem_blockTriangularGroup_id_iff {g : GL (Fin 2) F} :
    g ∈ blockTriangularGroup F (id : Fin 2 → Fin 2) ↔ g 1 0 = 0 := by
  rw [show blockTriangularGroup F (id : Fin 2 → Fin 2) = GL2Borel F from
    blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id, GL2Borel.mem_iff]

private theorem mem_unitriangularSubgroup_id_iff {g : GL (Fin 2) F} :
    g ∈ unitriangularSubgroup (id : Fin 2 → Fin 2) F ↔ g 1 0 = 0 ∧ g 0 0 = 1 ∧ g 1 1 = 1 := by
  rw [mem_unitriangularSubgroup, blockUnitriangular_iff]
  simp [BlockTriangular, Fin.forall_fin_two]

/-- The factor `n = !![1, d / c; 0, 1]` of a matrix in the big cell `B w N` with second row
`(c, d)`. -/
private def unipotentPart (g : GL (Fin 2) F) : unitriangularSubgroup (id : Fin 2 → Fin 2) F :=
  ⟨GeneralLinearGroup.upperRightHom (g 1 1 / g 1 0),
    mem_unitriangularSubgroup_id_iff.2 (by simp)⟩

private theorem apply_one_one_ne_zero (p : blockTriangularGroup F (id : Fin 2 → Fin 2)) :
    (p : GL (Fin 2) F) 1 1 ≠ 0 := fun h ↦ by
  have := (Matrix.isUnit_iff_isUnit_det _).1 (p : GL (Fin 2) F).isUnit
  rw [Matrix.det_fin_two, mem_blockTriangularGroup_id_iff.1 p.property, h] at this
  simp at this

private theorem mul_weyl_mul_apply_one_zero (p : blockTriangularGroup F (id : Fin 2 → Fin 2))
    (n : unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
    (p * GL2WeylElement F * n : GL (Fin 2) F) 1 0 = (p : GL (Fin 2) F) 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, mem_blockTriangularGroup_id_iff.1 p.property,
    mem_unitriangularSubgroup_id_iff.1 n.property]

private theorem unipotentPart_mul_weyl_mul (p : blockTriangularGroup F (id : Fin 2 → Fin 2))
    (n : unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
    unipotentPart (p * GL2WeylElement F * n : GL (Fin 2) F) = n := by
  have hp := mem_blockTriangularGroup_id_iff.1 p.property
  have hn := mem_unitriangularSubgroup_id_iff.1 n.property
  have h : (p * GL2WeylElement F * n : GL (Fin 2) F) 1 1 =
      (p : GL (Fin 2) F) 1 1 * (n : GL (Fin 2) F) 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hn]
  refine Subtype.ext (Units.ext ?_)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipotentPart, mul_weyl_mul_apply_one_zero, h, apply_one_one_ne_zero, hn,
      -Units.val_mul]

private theorem mul_inv_weyl_mul_unipotentPart_mem {g : GL (Fin 2) F} (hg : g 1 0 ≠ 0) :
    g * (GL2WeylElement F * unipotentPart g)⁻¹ ∈
      blockTriangularGroup F (id : Fin 2 → Fin 2) := by
  have hi : (GL2WeylElement F * unipotentPart g : GL (Fin 2) F)⁻¹ =
      GeneralLinearGroup.upperRightHom (-(g 1 1 / g 1 0)) * GL2WeylElement F := by
    rw [_root_.mul_inv_rev, gl2WeylElement_inv, AddChar.map_neg_eq_inv, unipotentPart]
  rw [hi, mem_blockTriangularGroup_id_iff]
  simp [Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel₀ _ hg]

variable [TopologicalSpace F] [IsTopologicalDivisionRing F] [T1Space F]

/-- **The open big cell of `GL₂`** over a topological field: the complement of the subgroup `B` of
upper triangular matrices is `B w N`, for the Weyl element `w` and the subgroup `N` of upper
unitriangular matrices, and `(b, n) ↦ b * w * n` is an open embedding. -/
theorem isBigCell_gl2WeylElement :
    (blockTriangularGroup F (id : Fin 2 → Fin 2)).IsBigCell
      (unitriangularSubgroup (id : Fin 2 → Fin 2) F) (GL2WeylElement F) := by
  set P := blockTriangularGroup F (id : Fin 2 → Fin 2)
  set N := unitriangularSubgroup (id : Fin 2 → Fin 2) F
  set w := GL2WeylElement F
  have hcont (i j : Fin 2) : Continuous fun g : GL (Fin 2) F ↦ g i j :=
    Units.continuous_val.matrix_elem i j
  have hc : Continuous fun g : {g : GL (Fin 2) F | g 1 0 ≠ 0} ↦ unipotentPart g.val :=
    (GeneralLinearGroup.continuous_upperRightHom.comp <|
      ((hcont 1 1).comp continuous_subtypeVal).div₀ ((hcont 1 0).comp continuous_subtypeVal)
        Subtype.property).subtype_mk _
  -- The inverse of `(p, n) ↦ p * w * n` on the big cell.
  let e : P × N ≃ₜ {g : GL (Fin 2) F | g 1 0 ≠ 0} :=
    { toFun x := ⟨x.1 * w * x.2,
        (mul_weyl_mul_apply_one_zero x.1 x.2).trans_ne (apply_one_one_ne_zero x.1)⟩
      invFun g := (⟨g * (w * unipotentPart g.val)⁻¹,
        mul_inv_weyl_mul_unipotentPart_mem g.property⟩, unipotentPart g.val)
      left_inv x := Prod.ext (Subtype.ext <| by
        rw [Subgroup.coe_mk, unipotentPart_mul_weyl_mul, mul_inv_eq_iff_eq_mul, ← mul_assoc])
          (unipotentPart_mul_weyl_mul x.1 x.2)
      right_inv g := Subtype.ext <| by simp [mul_assoc]
      continuous_toFun := by fun_prop
      continuous_invFun := (Continuous.subtype_mk (continuous_subtypeVal.mul
        (continuous_const.mul (continuous_subtypeVal.comp hc)).inv) _).prodMk hc }
  refine ⟨unitriangularSubgroup_le_blockTriangularGroup _,
    (isOpen_ne.preimage (hcont 1 0)).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_⟩
  refine (e.surjective.range_comp Subtype.val).trans (Subtype.range_val.trans ?_)
  exact Set.ext fun _ ↦ mem_blockTriangularGroup_id_iff.not.symm

end BigCell

section WeylConj

variable (F : Type*) [Field F]

/-- The Weyl element of `GL₂` normalizes the diagonal matrices. -/
theorem gl2WeylElement_mem_normalizer_leviSubgroup : GL2WeylElement F ∈
    Subgroup.normalizer (leviSubgroup (id : Fin 2 → Fin 2) F : Set (GL (Fin 2) F)) := by
  refine Subgroup.mem_normalizer_iff.2 fun g ↦ ?_
  simpa [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, vecHead, vecTail]
    using and_comm

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- **Conjugation by the Weyl element** on the diagonal matrices of `GL₂`, `t ↦ w t w⁻¹`. It
exchanges the two diagonal entries. -/
noncomputable def gl2WeylConj :
    leviSubgroup (id : Fin 2 → Fin 2) F →ₜ* leviSubgroup (id : Fin 2 → Fin 2) F :=
  ((leviSubgroup (id : Fin 2 → Fin 2) F).normalizerConj
    ⟨GL2WeylElement F, gl2WeylElement_mem_normalizer_leviSubgroup F⟩).toContinuousMonoidHom

variable {F}

/-- The matrix of `gl2WeylConj F t` is `w * t * w⁻¹`. -/
theorem coe_gl2WeylConj_apply (t : leviSubgroup (id : Fin 2 → Fin 2) F) :
    (gl2WeylConj F t : GL (Fin 2) F) = GL2WeylElement F * t * (GL2WeylElement F)⁻¹ :=
  Subgroup.coe_normalizerConj_apply _ _ t

/-- The first diagonal entry of `w t w⁻¹` is the second one of `t`. -/
@[simp]
theorem gl2WeylConj_apply_zero_zero (t : leviSubgroup (id : Fin 2 → Fin 2) F) :
    (gl2WeylConj F t : GL (Fin 2) F) 0 0 = (t : GL (Fin 2) F) 1 1 := by
  simp [coe_gl2WeylConj_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, vecHead, vecTail]

/-- The second diagonal entry of `w t w⁻¹` is the first one of `t`. -/
@[simp]
theorem gl2WeylConj_apply_one_one (t : leviSubgroup (id : Fin 2 → Fin 2) F) :
    (gl2WeylConj F t : GL (Fin 2) F) 1 1 = (t : GL (Fin 2) F) 0 0 := by
  simp [coe_gl2WeylConj_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, vecHead, vecTail]

end WeylConj

end TauCeti
