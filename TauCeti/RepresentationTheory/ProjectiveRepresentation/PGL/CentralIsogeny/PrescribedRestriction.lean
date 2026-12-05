/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.PrescribedRestriction
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL.CentralIsogeny

/-!
# Lifting through `G_D` with a prescribed restriction

Let `q : G →* PGL_ι(R)` with `o_D(q) = 0`, `N` a normal subgroup of `G` and `ρ_N : N →* G_D` a lift
of `q` on `N` with `A ρ_N(n) A⁻¹ = ρ_N(γ n γ⁻¹)` for every `γ ∈ G`, every `A ∈ G_D` over `q γ` and
every `n ∈ N`. Then some lift `ρ̃` of `q` restricts on `N` to `χ · ρ_N` for a character
`χ : N →* μ_D` invariant under conjugation by `G`, and some lift of `q` restricts to `ρ_N` exactly
when `χ` extends to a homomorphism `G →* μ_D`
(`TauCeti.exists_restrictionCharacter_of_detLiftObstruction_eq_zero`). This is
`GroupExtension.exists_lift_restrict_eq_iff` for the extension `TauCeti.detSubgroupExtension ι D`;
for a discrete group `G`, `GroupExtension.exists_lift_restrict_eq_iff_discreteTransgression_eq_zero`
reads the extension condition as the vanishing of the transgression of `χ`.

## Main results

* `TauCeti.exists_restrictionCharacter_of_detLiftObstruction_eq_zero`: **lifting through `G_D`
  with a prescribed restriction.**

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), proof of Proposition 2.3.4.
-/

public section

open scoped MatrixGroups

namespace TauCeti

variable (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] {R : Type} [CommRing R]
  [RootableBy Rˣ ℕ] (D : Subgroup Rˣ) {G : Type} [Group G] (q : G →* PGL(ι, R))
  {N : Subgroup G} [N.Normal] {ρN : N →* detSubgroup ι D}

/-- **Lifting through `G_D` with a prescribed restriction.** If `o_D(q) = 0` and `ρN` lifts `q`
equivariantly on `N`, there are a lift `ρ̃` of `q` and a character `χ : N →* μ_D`, invariant under
conjugation by `G`, with `ρ̃ n = χ n · ρN n`, and some lift of `q` restricts to `ρN` exactly when
`χ` extends to a homomorphism `G →* μ_D`. -/
theorem exists_restrictionCharacter_of_detLiftObstruction_eq_zero
    (hρN : (detSubgroupExtension ι D).IsEquivariantLiftOn q ρN)
    (h0 : detLiftObstruction ι D q = 0) :
    ∃ (ρ : G →* detSubgroup ι D) (χ : N →* detSubgroupKernel ι D),
      (detSubgroupToPGL ι D).comp ρ = q ∧
      (∀ n : N, ρ n = detSubgroupKernelToDetSubgroup ι D (χ n) * ρN n) ∧
      (∀ (γ : G) (n : N), χ (MulAut.conjNormal γ n) = χ n) ∧
      ((∃ ρ' : G →* detSubgroup ι D, (detSubgroupToPGL ι D).comp ρ' = q ∧ ρ'.comp N.subtype = ρN) ↔
        ∃ ψ : G →* detSubgroupKernel ι D, ∀ n : N, ψ n = χ n) := by
  obtain ⟨ρ, hρ⟩ := (detLiftObstruction_eq_zero_iff ι D q).1 h0
  have hS := range_detSubgroupExtension_inl_le_center ι D
  rw [← detSubgroupExtension_rightHom] at hρ ⊢
  refine ⟨ρ, _, hρ, fun n => ?_, GroupExtension.restrictionCharacter_conjNormal hS hρ hρN, ?_⟩
  · rw [← detSubgroupExtension_inl]
    exact GroupExtension.restrictionCharacter_spec hS hρN.rightHom_comp hρ n
  exact GroupExtension.exists_lift_restrict_eq_iff hS hρN.rightHom_comp hρ

end TauCeti
