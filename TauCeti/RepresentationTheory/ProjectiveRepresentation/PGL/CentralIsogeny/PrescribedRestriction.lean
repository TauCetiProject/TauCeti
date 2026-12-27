/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.PrescribedRestriction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.DetSubgroup

/-!
# Lifting through `G_D` with a prescribed restriction

Let `q : G →* PGL_ι(R)`, `N` a normal subgroup of `G` and `ρ_N : N →* G_D` a lift of `q` on `N`
with `A ρ_N(n) A⁻¹ = ρ_N(γ n γ⁻¹)` for every `γ ∈ G`, every `A ∈ G_D` over `q γ` and every
`n ∈ N`. If `o_D(q) = 0`, then `q` has a lift `ρ : G →* G_D`
(`TauCeti.detLiftObstruction_eq_zero_iff`), and for every such lift `ρ|_N = χ · ρ_N` for a unique
character `χ : N →* μ_D`; this `χ` is invariant under conjugation by `G`, and some lift of `q`
restricts to `ρ_N` exactly when `χ` extends to a homomorphism `G →* μ_D`
(`TauCeti.existsUnique_detSubgroup_restrictionCharacter`).
For a discrete group `G`, this happens exactly when the transgression of the class of `χ` vanishes
(`TauCeti.exists_detSubgroup_lift_restrict_eq_iff_discreteTransgression_eq_zero`). Both are the
results of `TauCeti.GroupTheory.GroupExtension.PrescribedRestriction` for the extension
`TauCeti.detSubgroupExtension ι D`.

## Main results

* `TauCeti.existsUnique_detSubgroup_restrictionCharacter`: **lifting through `G_D` with a
  prescribed restriction.**
* `TauCeti.exists_detSubgroup_lift_restrict_eq_iff_discreteTransgression_eq_zero`: **for a discrete
  group, the transgression criterion.**

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), proof of Proposition 2.3.4.
-/

public section

open scoped MatrixGroups

namespace TauCeti

variable (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] {R : Type*} [CommRing R]
  [IsRootableBy Rˣ ℕ] (D : Subgroup Rˣ) {G : Type*} [Group G] (q : G →* PGL(ι, R))
  {N : Subgroup G} [N.Normal] {ρN : N →* detSubgroup ι D} {ρ : G →* detSubgroup ι D}

/-- **Lifting through `G_D` with a prescribed restriction.** If `ρN` lifts `q` equivariantly on
`N` and `ρ` lifts `q` (such a lift exists exactly when `o_D(q) = 0`), there is a unique character
`χ : N →* μ_D` with `ρ n = χ n · ρN n`; it is invariant under conjugation by `G`, and some lift of
`q` restricts to `ρN` exactly when `χ` extends to a homomorphism `G →* μ_D`. -/
theorem existsUnique_detSubgroup_restrictionCharacter
    (hρN : (detSubgroupExtension ι D).IsEquivariantLiftOn q ρN)
    (hρ : (detSubgroupToPGL ι D).comp ρ = q) :
    ∃! χ : N →* detSubgroupKernel ι D,
      (∀ n : N, ρ n = detSubgroupKernelToDetSubgroup ι D (χ n) * ρN n) ∧
      (∀ (γ : G) (n : N), χ (MulAut.conjNormal γ n) = χ n) ∧
      ((∃ ρ' : G →* detSubgroup ι D, (detSubgroupToPGL ι D).comp ρ' = q ∧ ρ'.comp N.subtype = ρN) ↔
        ∃ ψ : G →* detSubgroupKernel ι D, ∀ n : N, ψ n = χ n) := by
  have hS := range_detSubgroupExtension_inl_le_center ι D
  rw [← detSubgroupExtension_rightHom] at hρ ⊢
  rw [← detSubgroupExtension_inl]
  refine ⟨_, ⟨GroupExtension.restrictionCharacter_spec hS hρN.rightHom_comp hρ,
    GroupExtension.restrictionCharacter_conjNormal hS hρ hρN,
    GroupExtension.exists_lift_restrict_eq_iff hS hρN.rightHom_comp hρ⟩, fun χ hχ => ?_⟩
  exact GroupExtension.restrictionCharacter_unique hS hρN.rightHom_comp hρ hχ.1

/-- **For a discrete group `G`, some lift of `q` to `G_D` restricts to `ρN` exactly when the
transgression of the class of the character `χ` of
`TauCeti.existsUnique_detSubgroup_restrictionCharacter` vanishes.** -/
theorem exists_detSubgroup_lift_restrict_eq_iff_discreteTransgression_eq_zero
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace (Additive (detSubgroupKernel ι D))]
    [IsTopologicalAddGroup (Additive (detSubgroupKernel ι D))]
    [DistribMulAction G (Additive (detSubgroupKernel ι D))]
    [ContinuousSMul G (Additive (detSubgroupKernel ι D))]
    (htriv : ∀ (g : G) (m : Additive (detSubgroupKernel ι D)), g • m = m)
    (hρN : (detSubgroupExtension ι D).IsEquivariantLiftOn q ρN)
    (hρ : (detSubgroupToPGL ι D).comp ρ = q) :
    (∃ ρ' : G →* detSubgroup ι D, (detSubgroupToPGL ι D).comp ρ' = q ∧ ρ'.comp N.subtype = ρN) ↔
      ContCohomology.discreteTransgression G (Additive (detSubgroupKernel ι D)) N
        (GroupExtension.restrictionCharacterClass (range_detSubgroupExtension_inl_le_center ι D)
          (ℓ := ρ) (by rwa [detSubgroupExtension_rightHom]) htriv hρN) = 0 := by
  rw [← detSubgroupExtension_rightHom] at hρ ⊢
  exact GroupExtension.exists_lift_restrict_eq_iff_discreteTransgression_eq_zero _ hρ htriv hρN

end TauCeti
