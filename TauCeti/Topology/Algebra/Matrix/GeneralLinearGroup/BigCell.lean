/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.BigCell
public import TauCeti.Topology.Algebra.Group.Conjugacy
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# The Weyl element and the open big cell of `GL₂`

Let `F` be a topological field whose points are closed, `B` the subgroup of upper triangular
matrices of `GL₂(F)`, `N` the subgroup of upper unitriangular matrices and `w` the Weyl element. The
complement of `B` is the open big cell `B w N`, and multiplication `B × N → B w N` is a
homeomorphism, the topological version of the bijection `TauCeti.gl2BigCellEquiv`.

Over a commutative topological ring, the Weyl element normalizes the group of diagonal matrices, on
which its conjugation exchanges the two entries.

## Main definitions

* `TauCeti.gl2WeylConj R`: conjugation by the Weyl element on the diagonal matrices.

## Main results

* `TauCeti.hasOpenBigCell_gl2WeylElement`: the open big cell of `GL₂(F)`, and
  `TauCeti.hasOpenBigCell_glTitsSystem_one_standardParabolic_empty`, the same for `B` as the
  standard parabolic subgroup `P_∅` of the Tits system.
* `TauCeti.isClosed_glTitsSystem_one_standardParabolic_empty`: the instance that `P_∅` is closed.
* `TauCeti.gl2WeylConj_gl2WeylConj`: conjugation by the Weyl element is an involution.
-/

public section

open Matrix Topology

namespace TauCeti

section BigCell

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T1Space F]

/-- **The open big cell of `GL₂`** over a topological field whose points are closed: the complement
of the subgroup `B` of upper triangular matrices is `B w N`, for the Weyl element `w` and the
subgroup `N` of upper unitriangular matrices, and `(b, n) ↦ b * w * n` is an open embedding. -/
theorem hasOpenBigCell_gl2WeylElement :
    (blockTriangularGroup F (id : Fin 2 → Fin 2)).HasOpenBigCell
      (unitriangularSubgroup (id : Fin 2 → Fin 2) F) (GL2WeylElement F) := by
  have hcont (i j : Fin 2) : Continuous fun g : GL (Fin 2) F ↦ g i j :=
    Units.continuous_val.matrix_elem i j
  have hc : Continuous fun g : {g : GL (Fin 2) F // IsUnit (g 1 0)} ↦
      (((gl2BigCellEquiv F).symm g).2 : GL (Fin 2) F) := by
    simp only [coe_gl2BigCellEquiv_symm_apply_snd, Ring.inverse_eq_inv']
    exact GeneralLinearGroup.continuous_upperRightHom.comp <|
      (((hcont 1 0).comp continuous_subtypeVal).inv₀ fun g ↦ g.property.ne_zero).mul
        ((hcont 1 1).comp continuous_subtypeVal)
  let e : blockTriangularGroup F (id : Fin 2 → Fin 2) ×
      unitriangularSubgroup (id : Fin 2 → Fin 2) F ≃ₜ {g : GL (Fin 2) F // IsUnit (g 1 0)} :=
    { gl2BigCellEquiv F with
      continuous_toFun := continuous_induced_rng.2 <|
        (by fun_prop : Continuous fun x : blockTriangularGroup F (id : Fin 2 → Fin 2) ×
          unitriangularSubgroup (id : Fin 2 → Fin 2) F ↦
            (x.1 : GL (Fin 2) F) * GL2WeylElement F * x.2).congr fun x ↦
              (coe_gl2BigCellEquiv_apply x).symm
      continuous_invFun := .prodMk
        (continuous_induced_rng.2 <| (continuous_subtypeVal.mul (continuous_const.mul hc).inv).congr
          fun g ↦ (coe_gl2BigCellEquiv_symm_apply_fst g).symm)
        (continuous_induced_rng.2 hc) }
  have ho : IsOpen {g : GL (Fin 2) F | IsUnit (g 1 0)} := by
    simp only [isUnit_iff_ne_zero]
    exact isOpen_ne.preimage (hcont 1 0)
  have he : (fun x : blockTriangularGroup F (id : Fin 2 → Fin 2) ×
      unitriangularSubgroup (id : Fin 2 → Fin 2) F ↦
        (x.1 : GL (Fin 2) F) * GL2WeylElement F * x.2) = fun x ↦ (e x : GL (Fin 2) F) :=
    funext fun x ↦ (coe_gl2BigCellEquiv_apply x).symm
  refine ⟨he ▸ ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_⟩
  rw [he]
  refine (e.surjective.range_comp Subtype.val).trans (Set.ext fun g ↦ ?_)
  simp [mem_blockTriangularGroup_iff]

/-- The open big cell of `GL₂(F)` for the subgroup of upper triangular matrices, seen as the
standard parabolic subgroup `P_∅` of the Tits system. -/
theorem hasOpenBigCell_glTitsSystem_one_standardParabolic_empty :
    ((glTitsSystem F 1).standardParabolic ∅).HasOpenBigCell
      (unitriangularSubgroup (id : Fin 2 → Fin 2) F) (GL2WeylElement F) := by
  have h := hasOpenBigCell_gl2WeylElement (F := F)
  rw [blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id] at h
  rwa [glTitsSystem_one_standardParabolic_empty]

end BigCell

/-- The upper triangular subgroup of `GL₂(F)`, as the standard parabolic subgroup `P_∅` of the Tits
system, is closed. So the projective line `GL₂(F) ⧸ P_∅` is Hausdorff. -/
instance isClosed_glTitsSystem_one_standardParabolic_empty (F : Type*) [Field F]
    [TopologicalSpace F] [T1Space F] :
    IsClosed ((glTitsSystem F 1).standardParabolic ∅ : Set (GL (Fin 2) F)) := by
  rw [glTitsSystem_one_standardParabolic_empty]
  exact isClosed_upperTriangularGroup (Fin 2) F

section WeylConj

variable (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- **Conjugation by the Weyl element** on the diagonal matrices of `GL₂`, `t ↦ w t w⁻¹`. It
exchanges the two diagonal entries. -/
noncomputable def gl2WeylConj :
    leviSubgroup (id : Fin 2 → Fin 2) R →ₜ* leviSubgroup (id : Fin 2 → Fin 2) R :=
  ((leviSubgroup (id : Fin 2 → Fin 2) R).normalizerConj
    ⟨GL2WeylElement R, gl2WeylElement_mem_normalizer_leviSubgroup R⟩).toContinuousMonoidHom

variable {R}

/-- The matrix of `gl2WeylConj R t` is `w * t * w⁻¹`. -/
theorem coe_gl2WeylConj_apply (t : leviSubgroup (id : Fin 2 → Fin 2) R) :
    (gl2WeylConj R t : GL (Fin 2) R) = GL2WeylElement R * t * (GL2WeylElement R)⁻¹ :=
  Subgroup.coe_normalizerConj_apply _ _ t

/-- Moving a diagonal matrix past the Weyl element replaces it by its conjugate. -/
theorem gl2WeylElement_mul_eq_gl2WeylConj_mul (t : leviSubgroup (id : Fin 2 → Fin 2) R) :
    GL2WeylElement R * (t : GL (Fin 2) R) = gl2WeylConj R t * GL2WeylElement R := by
  rw [coe_gl2WeylConj_apply, inv_mul_cancel_right]

/-- Conjugation by the Weyl element is an involution. -/
@[simp]
theorem gl2WeylConj_gl2WeylConj (t : leviSubgroup (id : Fin 2 → Fin 2) R) :
    gl2WeylConj R (gl2WeylConj R t) = t :=
  Subtype.ext <| by simp [coe_gl2WeylConj_apply, ← mul_assoc, mul_assoc _ (GL2WeylElement R)]

/-- The first diagonal entry of `w t w⁻¹` is the second one of `t`. -/
@[simp]
theorem gl2WeylConj_apply_zero_zero (t : leviSubgroup (id : Fin 2 → Fin 2) R) :
    (gl2WeylConj R t : GL (Fin 2) R) 0 0 = (t : GL (Fin 2) R) 1 1 := by
  rw [coe_gl2WeylConj_apply, gl2WeylElement_eq_permutationGL_swap, permutationGL_mul_mul_inv,
    Equiv.coe_reindexGL]
  simp

/-- The second diagonal entry of `w t w⁻¹` is the first one of `t`. -/
@[simp]
theorem gl2WeylConj_apply_one_one (t : leviSubgroup (id : Fin 2 → Fin 2) R) :
    (gl2WeylConj R t : GL (Fin 2) R) 1 1 = (t : GL (Fin 2) R) 0 0 := by
  rw [coe_gl2WeylConj_apply, gl2WeylElement_eq_permutationGL_swap, permutationGL_mul_mul_inv,
    Equiv.coe_reindexGL]
  simp

end WeylConj

end TauCeti
