/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# The big cell of the projective line is open

Let `F` be a Hausdorff topological field, `B` the upper triangular subgroup of `GL₂(F)`, `N` the
upper unitriangular subgroup and `w` the Weyl element. By the Bruhat decomposition the flag variety
`GL₂(F) ⧸ B`, which is the projective line over `F`, is the disjoint union of the base point `B`
and of the orbit `N w B`, on which `N` acts simply transitively
(`TauCeti.GL2Borel.range_quotientMk_mul_gl2WeylElement`,
`TauCeti.GL2Borel.injective_quotientMk_mul_gl2WeylElement`). This file shows that the orbit map
`n ↦ n w B` is an open embedding of `N` into `GL₂(F) ⧸ B`.

## Main results

* `TauCeti.GL2Borel.isOpenEmbedding_quotientMk_mul_gl2WeylElement`: `n ↦ n w B` is an open
  embedding.
* `TauCeti.isClosed_glTitsSystem_one_standardParabolic_empty`: the instance that `B`, as a standard
  parabolic subgroup of the Tits system, is closed.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §5.2 and §9.
-/

public section

open Matrix Topology

namespace TauCeti

/-- The upper triangular subgroup of `GL₂(F)`, as the standard parabolic subgroup `P_∅` of the Tits
system, is closed. So the projective line `GL₂(F) ⧸ P_∅` is Hausdorff. -/
instance isClosed_glTitsSystem_one_standardParabolic_empty (F : Type*) [Field F]
    [TopologicalSpace F] [T1Space F] :
    IsClosed ((glTitsSystem F 1).standardParabolic ∅ : Set (GL (Fin 2) F)) := by
  rw [glTitsSystem_one_standardParabolic_empty]
  exact isClosed_upperTriangularGroup (Fin 2) F

namespace GL2Borel

/-- **The big cell of the projective line** over a Hausdorff topological field **is open**, and
`n ↦ n w B` is a homeomorphism of the upper unitriangular subgroup onto it. -/
theorem isOpenEmbedding_quotientMk_mul_gl2WeylElement {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] [T1Space F] :
    IsOpenEmbedding fun n : unitriangularSubgroup (id : Fin 2 → Fin 2) F ↦
      ((n * GL2WeylElement F : GL (Fin 2) F) : GL (Fin 2) F ⧸ GL2Borel F) := by
  classical
  -- The inverse of the coordinate `n ↦ n₀₁` on the upper unitriangular subgroup.
  let c (t : F) : unitriangularSubgroup (id : Fin 2 → Fin 2) F :=
    ⟨GeneralLinearGroup.upperRightHom t, upperRightHom_mem_unitriangularSubgroup t⟩
  have hc : Continuous c := GeneralLinearGroup.continuous_upperRightHom.subtype_mk _
  have hmk (t : F) : ((c t * GL2WeylElement F : GL (Fin 2) F) : GL (Fin 2) F ⧸ GL2Borel F) =
      (quotientEquivOnePoint F).symm t := (quotientEquivOnePoint_symm_coe F t).symm
  refine .of_continuous_injective_isOpenMap (by fun_prop)
    injective_quotientMk_mul_gl2WeylElement fun U hU ↦ ?_
  -- The preimage of the image of `U` in `GL₂(F)` consists of the `g` with `g₁₀ ≠ 0` for which the
  -- unitriangular matrix with entry `g₀₀ / g₁₀` lies in `U`.
  have hentry (i j : Fin 2) : Continuous fun g : GL (Fin 2) F ↦ g i j :=
    Units.continuous_val.matrix_elem i j
  refine QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.1 ?_
  convert ContinuousOn.isOpen_inter_preimage (f := fun g : GL (Fin 2) F ↦ g 0 0 / g 1 0)
    ((hentry 0 0).continuousOn.div (hentry 1 0).continuousOn fun _ hg ↦ hg)
    (isOpen_ne.preimage (hentry 1 0)) (hU.preimage hc) using 1
  ext g
  have hg : (g : GL (Fin 2) F ⧸ GL2Borel F) = (quotientEquivOnePoint F).symm
      (if g 1 0 = 0 then OnePoint.infty else ((g 0 0 / g 1 0 : F) : OnePoint F)) := by
    rw [Equiv.eq_symm_apply, quotientEquivOnePoint_mk, OnePoint.smul_infty_eq_ite]
  refine ⟨fun ⟨n, hn, h⟩ ↦ ?_, fun ⟨h0, hU⟩ ↦ ⟨_, hU, ?_⟩⟩
  · simp only [hg, quotientMk_mul_gl2WeylElement, EmbeddingLike.apply_eq_iff_eq] at h
    split_ifs at h with h0
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have hcn : c ((n : GL (Fin 2) F) 0 1) = n :=
        Subtype.ext (upperRightHom_unitriangularSubgroup_apply_zero_one n)
      have hU : c (g 0 0 / g 1 0) ∈ U := by rwa [← OnePoint.coe_eq_coe.1 h, hcn]
      exact ⟨h0, hU⟩
  · exact (hmk _).trans (by rw [hg, ite_eq_right h0])

end GL2Borel

end TauCeti
