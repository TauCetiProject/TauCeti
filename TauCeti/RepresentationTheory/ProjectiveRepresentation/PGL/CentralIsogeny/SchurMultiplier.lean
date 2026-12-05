/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Cohomology.Map
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL.CentralIsogeny
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL.SchurMultiplier

/-!
# The lifting obstruction through `G_D` in the Schur multiplier

Let `q : G →* PGL_ι(R)`, with `ι` nonempty and every unit of `R` having all roots. The obstruction
`o_D(q) ∈ H²(G, μ_D)` to lifting `q` to `G_D = {A | det A ∈ D}` (`TauCeti.detLiftObstruction`)
maps, under the inclusion `μ_D → Rˣ` (`TauCeti.detSubgroupKernelInclusion`), to the class in the
Schur multiplier `H²(G, Rˣ)` of any projective representation `ρ` with factor set `α` on a module
`V` with basis `b` whose image in `PGL_ι(R)` is `q`
(`TauCeti.map_detLiftObstruction_eq_cohomologyClass`).

The proof reads a normalized section of the pullback of `G_D → PGL_ι(R)` along `q` as a projective
representation on `V` through `b` (`TauCeti.IsProjectiveRep.of_toGL_symm`): its factor set is the
factor set of the section, included into `Rˣ`, and its image in `PGL_ι(R)` is `q`. Two projective
representations with the same image in `PGL_ι(R)` have the same class
(`TauCeti.IsProjectiveRep.cohomologyClass_eq_of_toPGL_eq`).

## Main definitions

* `TauCeti.detSubgroupKernelInclusion ι D G`: the inclusion `μ_D → Rˣ`, equivariant for the trivial
  actions of `G`.

## Main results

* `TauCeti.map_detLiftObstruction_eq_cohomologyClass`: **the image of `o_D(q)` in `H²(G, Rˣ)` is
  the class of a projective representation lifting `q`.**

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), proof of Proposition 2.3.4.
-/

public section

open CategoryTheory Matrix groupCohomology
open scoped MatrixGroups

namespace TauCeti

attribute [local instance] trivialMulDistribMulAction

section Obstruction

variable (ι : Type*) [Fintype ι] {R : Type} [CommRing R] (D : Subgroup Rˣ) (G : Type) [Group G]

/-- The inclusion `μ_D → Rˣ`, equivariant for the trivial actions of `G`. -/
def detSubgroupKernelInclusion : detSubgroupKernel ι D →*[G] Rˣ :=
  { (detSubgroupKernel ι D).subtype with map_smul' := fun _ _ => rfl }

@[simp]
theorem detSubgroupKernelInclusion_apply (ζ : detSubgroupKernel ι D) :
    detSubgroupKernelInclusion ι D G ζ = ζ :=
  (rfl)

variable {ι D G} [DecidableEq ι] [Nonempty ι] [RootableBy Rˣ ℕ]

/-- **The image of `o_D(q)` in the Schur multiplier.** For a projective representation `ρ` on a
module with basis `b` whose image in `PGL_ι(R)` is `q`, the inclusion `μ_D → Rˣ` carries the
lifting obstruction `o_D(q) ∈ H²(G, μ_D)` to the class of `ρ` in `H²(G, Rˣ)`. -/
theorem map_detLiftObstruction_eq_cohomologyClass (q : G →* PGL(ι, R)) {V : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) {ρ : G → V ≃ₗ[R] V}
    {α : G → G → Rˣ} (h : IsProjectiveRep ρ α) (hq : h.toPGL b = q) :
    groupCohomology.map (MonoidHom.id G)
        (detSubgroupKernelInclusion ι D G).toRepHom 2 (detLiftObstruction ι D q) =
      h.cohomologyClass := by
  let : FaithfulSMul R V := .of_injective _ b.equivFun.symm.injective
  have hS := range_detSubgroupExtension_inl_le_center ι D
  set S := detSubgroupExtension ι D
  set σ := GroupExtension.normalizeSection (S.pullback q).surjInvRightHom
  have hσ : σ 1 = 1 := GroupExtension.normalizeSection_one _
  set c := GroupExtension.factorSet σ hσ (S.inducesAction_pullback hS q)
  -- The matrices of the section, and how they multiply.
  set A : G → GL ι R := fun g => (S.pullbackSnd q (σ g) : GL ι R)
  have hA (g g' : G) :
      A g * A g' = GeneralLinearGroup.scalar ι (c (g, g') : Rˣ) * A (g * g') := by
    have h₁ := congrArg (fun x => (S.pullbackSnd q x : GL ι R))
      (GroupExtension.inl_factorSet σ hσ (S.inducesAction_pullback hS q) g g')
    simp only [← MonoidHom.comp_apply, GroupExtension.pullbackSnd_comp_inl] at h₁
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] at h₁
    rw [detSubgroupExtension_inl, coe_detSubgroupKernelToDetSubgroup] at h₁
    rw [h₁, inv_mul_cancel_right]
  -- The section, read through `b`, is a projective representation lifting `q`.
  have hρσ := IsProjectiveRep.of_toGL_symm b (A := A) (by simp [A, hσ]) hA
  have htoPGL : hρσ.toPGL b = q := MonoidHom.ext fun g => by
    rw [IsProjectiveRep.toPGL_toGL_symm_apply]
    have hg := DFunLike.congr_fun (S.rightHom_comp_pullbackSnd q) (σ g)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, GroupExtension.pullback_rightHom_apply,
      detSubgroupExtension_rightHom, detSubgroupToPGL_apply] at hg
    rw [hg]
    exact congrArg q ((S.pullback_rightHom_apply q (σ g)).symm.trans (σ.rightHom_section g))
  rw [hρσ.cohomologyClass_eq_of_toPGL_eq h b (hq.trans htoPGL.symm),
    IsProjectiveRep.cohomologyClass_def, detLiftObstruction_def,
    GroupExtension.liftObstruction_eq_cohomologyClass_factorSet S hS q σ hσ,
    ← FactorSet.cohomologyClass_map]
  congr 1
  ext p
  simp [c]

end Obstruction

end TauCeti
