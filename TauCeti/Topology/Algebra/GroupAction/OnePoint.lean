/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Parabolic
public import TauCeti.Topology.Compactification.OnePoint.Action
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Properly discontinuous actions and the point at infinity

Let a group `G` act on a space `X`, and on its one-point compactification with the point `∞` fixed.
If `G` is infinite, `∞` is a parabolic point exactly when `G` acts properly discontinuously on `X`,
and it is a bounded parabolic point exactly when moreover the orbit space of `X` is compact. For
example, `∞` is a bounded parabolic point for the translations of `ℝ` by integers.

## Main declarations

* `TauCeti.isParabolicPoint_infty_iff`, `TauCeti.isBoundedParabolicPoint_infty_iff`: when the point
  at infinity is parabolic or bounded parabolic.

## References

* B. H. Bowditch, *Relatively hyperbolic groups*, Internat. J. Algebra Comput. 22 (2012), 1250016,
  §6.
-/

public section

open Function MulAction Set Topology
open scoped OnePoint

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- The inclusion of `X` as the complement of the point at infinity, as an equivariant map. -/
private def toOfStabilizerInfty :
    MulActionHom (fun g : G ↦ (⟨g, OnePoint.smul_infty g⟩ : stabilizer G (∞ : OnePoint X))) X
      (SubMulAction.ofStabilizer G (∞ : OnePoint X)) where
  toFun x := ⟨x, (SubMulAction.mem_ofStabilizer_iff G _).2 (OnePoint.coe_ne_infty x)⟩
  map_smul' g x := Subtype.ext (OnePoint.coe_smul g x)

private theorem isHomeomorph_toOfStabilizerInfty :
    IsHomeomorph (toOfStabilizerInfty (G := G) (X := X)) := by
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · exact .of_comp (OnePoint.continuous_coe.subtype_mk _) continuous_subtypeVal
      OnePoint.isOpenEmbedding_coe.isEmbedding
  · obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy
    exact ⟨x, rfl⟩

/-- The complement of the point at infinity is `X`, as an equivariant map. -/
private noncomputable def ofOfStabilizerInfty :
    MulActionHom (Subtype.val : stabilizer G (∞ : OnePoint X) → G)
      (SubMulAction.ofStabilizer G (∞ : OnePoint X)) X where
  toFun := (isHomeomorph_toOfStabilizerInfty (G := G) (X := X)).homeomorph.symm
  map_smul' g y := (Homeomorph.symm_apply_eq _).2 <| by
    obtain ⟨x, rfl⟩ := (isHomeomorph_toOfStabilizerInfty (G := G) (X := X)).homeomorph.surjective y
    rw [Homeomorph.symm_apply_apply]
    exact (map_smulₛₗ toOfStabilizerInfty (g : G) x).symm

/-- The point at infinity is parabolic exactly when the group is infinite and acts properly
discontinuously on `X`. -/
theorem isParabolicPoint_infty_iff :
    IsParabolicPoint G (∞ : OnePoint X) ↔ Infinite G ∧ ProperlyDiscontinuousSMul G X := by
  have hstab : (stabilizer G (∞ : OnePoint X) : Set G) = univ :=
    eq_univ_of_forall OnePoint.smul_infty
  rw [isParabolicPoint_def, hstab, infinite_univ_iff]
  refine and_congr_right fun _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact (toOfStabilizerInfty (G := G) (X := X)).properlyDiscontinuousSMul
      (fun g h hgh ↦ congrArg Subtype.val hgh) isHomeomorph_toOfStabilizerInfty.continuous
  · exact (ofOfStabilizerInfty (G := G) (X := X)).properlyDiscontinuousSMul Subtype.val_injective
      (Homeomorph.continuous _)

/-- The point at infinity is bounded parabolic exactly when the group is infinite and acts properly
discontinuously on `X`, with compact orbit space. -/
theorem isBoundedParabolicPoint_infty_iff :
    IsBoundedParabolicPoint G (∞ : OnePoint X) ↔
      Infinite G ∧ ProperlyDiscontinuousSMul G X ∧ CompactSpace (orbitRel.Quotient G X) := by
  rw [isBoundedParabolicPoint_def, isParabolicPoint_infty_iff, and_assoc]
  let F := toOfStabilizerInfty (G := G) (X := X)
  let F' := ofOfStabilizerInfty (G := G) (X := X)
  have hF : IsHomeomorph F := isHomeomorph_toOfStabilizerInfty
  have hF' : Surjective F'.orbitRelQuotientMap := .of_comp
    (F'.orbitRelQuotientMap_comp_mk ▸ Quotient.mk_surjective.comp hF.homeomorph.symm.surjective)
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun _ ↦ hF'.compactSpace (F'.continuous_orbitRelQuotientMap hF.homeomorph.symm.continuous),
      fun _ ↦ (Surjective.of_comp (F.orbitRelQuotientMap_comp_mk ▸
        Quotient.mk_surjective.comp hF.surjective)).compactSpace
          (F.continuous_orbitRelQuotientMap hF.continuous)⟩

end TauCeti
