/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.DiscreteTransgression

/-!
# Extending characters through the transgression

Let `N` be a normal subgroup of a topological group `G` and `M` a topological `G`-module on which
`G` acts trivially. Then `H¹(N, M)` is the group of continuous homomorphisms `N → M`
(`TauCeti.ContCohomology.H1EquivOfSmulEqSelf`), and restriction from `H¹(G, M)` is restriction
of homomorphisms (`H1EquivOfSmulEqSelf_explicitRes1`). Exactness of the five-term sequence at
`H¹(N, M)^{G ⧸ N}` therefore reads: a conjugation-invariant continuous character `χ : N → M`
extends to a continuous character of `G` exactly when its transgression vanishes
(`transgressionOfLifts_eq_zero_iff_exists_extension`). For a discrete group every homomorphism is
continuous, and the criterion is about abstract characters
(`discreteTransgression_eq_zero_iff_exists_extension`).

## Main results

* `TauCeti.ContCohomology.H1EquivOfSmulEqSelf_explicitRes1`: for trivial coefficients,
  restriction on `H¹` is restriction of continuous homomorphisms.
* `TauCeti.ContCohomology.mem_range_explicitResConj1_iff_exists_extension`: an invariant
  character of `N` is a restriction from `H¹(G, M)` exactly when it extends to `G`.
* `TauCeti.ContCohomology.transgressionOfLifts_eq_zero_iff_exists_extension`: an invariant
  character of `N` has vanishing transgression exactly when it extends to `G`.
* `TauCeti.ContCohomology.discreteTransgression_eq_zero_iff_exists_extension`: the same for a
  discrete group, with abstract characters.
-/

public section

namespace TauCeti.ContCohomology

universe u v

section Restriction

variable {G : Type u} [Group G] [TopologicalSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (htriv : ∀ (g : G) (m : M), g • m = m)

/-- **Restriction of characters.** For trivial coefficients, restricting a class of `H¹(G, M)`
to a subgroup `S` restricts the continuous homomorphism `G → M` it represents. -/
theorem H1EquivOfSmulEqSelf_explicitRes1 (S : Subgroup G) (x : H1 G M) :
    Additive.toMul (H1EquivOfSmulEqSelf (fun (s : S) (m : M) ↦ htriv s m)
        (explicitRes1 G M S x)) =
      (Additive.toMul (H1EquivOfSmulEqSelf htriv x)).comp
        (ContinuousMonoidHom.subgroupSubtype S) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    ext s
    simp [explicitRes1_mk, cocyclesMap1_apply, ContinuousMonoidHom.subgroupSubtype]

end Restriction

section Extension

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]
  (htriv : ∀ (g : G) (m : M), g • m = m)

/-- **Restrictions are the extendable characters.** For trivial coefficients, a
conjugation-invariant class of `H¹(N, M)`, that is an invariant continuous character
`χ : N → M`, is a restriction from `H¹(G, M)` exactly when `χ` is the restriction of a continuous
character `G → M`. -/
theorem mem_range_explicitResConj1_iff_exists_extension (y : H1ConjInvariants G M N) :
    y ∈ (explicitResConj1 G M N).range ↔
      ∃ ψ : G →ₜ* Multiplicative M, ψ.comp (ContinuousMonoidHom.subgroupSubtype N) =
        Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) (y : H1 N M)) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Additive.toMul (H1EquivOfSmulEqSelf htriv x), by
      rw [coe_explicitResConj1, H1EquivOfSmulEqSelf_explicitRes1 htriv]⟩
  · rintro ⟨ψ, hψ⟩
    refine ⟨(H1EquivOfSmulEqSelf htriv).symm (Additive.ofMul ψ), Subtype.ext ?_⟩
    apply (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m)).injective
    apply Additive.toMul.injective
    rw [coe_explicitResConj1, H1EquivOfSmulEqSelf_explicitRes1 htriv, AddEquiv.apply_symm_apply]
    exact hψ

variable [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
  (hlift : ∀ c : Z1 N M, (c : H1 N M) ∈ H1ConjInvariants G M N →
    ∃ f : G → M, IsTransgressionLift (c : N → M) f)

/-- **Characters extend exactly when their transgression vanishes.** For trivial coefficients, a
conjugation-invariant class of `H¹(N, M)`, that is an invariant continuous character
`χ : N → M`, has vanishing transgression exactly when `χ` is the restriction of a continuous
character `G → M`. -/
theorem transgressionOfLifts_eq_zero_iff_exists_extension (y : H1ConjInvariants G M N) :
    transgressionOfLifts G M N hlift y = 0 ↔
      ∃ ψ : G →ₜ* Multiplicative M, ψ.comp (ContinuousMonoidHom.subgroupSubtype N) =
        Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) (y : H1 N M)) := by
  rw [← AddMonoidHom.mem_ker, ← fiveTerm_exact_H1N_transgressionOfLifts G M N hlift,
    mem_range_explicitResConj1_iff_exists_extension htriv]

end Extension

section Discrete

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]
  (htriv : ∀ (g : G) (m : M), g • m = m)

/-- **Characters of a discrete group extend exactly when their transgression vanishes.** For a
discrete group `G` and trivial coefficients, a conjugation-invariant class of `H¹(N, M)`, that is
an invariant character `χ : N → M`, has vanishing transgression exactly when `χ` is the
restriction of a character `G → M`. -/
theorem discreteTransgression_eq_zero_iff_exists_extension (y : H1ConjInvariants G M N) :
    discreteTransgression G M N y = 0 ↔
      ∃ ψ : G →* Multiplicative M, ∀ n : N, ψ n =
        Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) (y : H1 N M)) n := by
  rw [← AddMonoidHom.mem_ker, ← fiveTerm_exact_H1N_of_discreteTopology,
    mem_range_explicitResConj1_iff_exists_extension htriv]
  constructor
  · rintro ⟨ψ, hψ⟩
    exact ⟨ψ, fun n ↦ by rw [← hψ]; rfl⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨⟨ψ, continuous_of_discreteTopology⟩, ContinuousMonoidHom.ext fun n ↦ hψ n⟩

end Discrete

end TauCeti.ContCohomology
