/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ConjInvariants
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DiscreteTransgression

/-!
# Extending characters through the transgression

Let `N` be a normal subgroup of a topological group `G` and `M` a topological `G`-module on which
`G` acts trivially. Then `H¹(N, M)` is the group of continuous homomorphisms `N → M`
(`TauCeti.ContCohomology.H1EquivOfSmulEqSelf`), restriction from `H¹(G, M)` is restriction
of homomorphisms (`H1EquivOfSmulEqSelf_explicitRes1`), and the invariant restrictions are the
characters that extend to `G` (`mem_range_explicitResConj1_iff_exists_extension`). Exactness of
the five-term sequence at `H¹(N, M)^{G ⧸ N}` therefore reads: a conjugation-invariant continuous
character `χ : N → M` extends to a continuous character of `G` exactly when its transgression
vanishes (`transgressionOfLifts_eq_zero_iff_exists_extension`), in particular for the
transgression of a closed normal subgroup of a profinite group
(`transgression_eq_zero_iff_exists_extension`). For a discrete group every
homomorphism is continuous, and the criterion is about abstract characters
(`discreteTransgression_eq_zero_iff_exists_extension`). If `N` is a retract of the discrete group
`G`, as for a direct factor, every character of `N` extends through the retraction, and the
transgression vanishes (`discreteTransgression_eq_zero_of_retraction`).

## Main results

* `TauCeti.ContCohomology.transgressionOfLifts_eq_zero_iff_exists_extension`: an invariant
  character of `N` has vanishing transgression exactly when it extends to `G`.
* `TauCeti.ContCohomology.transgression_eq_zero_iff_exists_extension`: the same for a closed
  normal subgroup of a profinite group and a discrete module.
* `TauCeti.ContCohomology.discreteTransgression_eq_zero_iff_exists_extension`: the same for a
  discrete group, with abstract characters.
* `TauCeti.ContCohomology.discreteTransgression_eq_zero_of_retraction`: the transgression with
  trivial coefficients vanishes on a retract.
-/

public section

namespace TauCeti.ContCohomology

universe u v

section Extension

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]
  (htriv : ∀ (g : G) (m : M), g • m = m)
  [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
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

section Profinite

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]
  (htriv : ∀ (g : G) (m : M), g • m = m)
  [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

/-- **Characters of a profinite group extend exactly when their transgression vanishes.** For a
closed normal subgroup `N` of a profinite group `G` and a discrete module `M` with trivial action,
a conjugation-invariant continuous character `χ : N → M` has vanishing transgression exactly when
`χ` is the restriction of a continuous character `G → M`. -/
theorem transgression_eq_zero_iff_exists_extension (hN : IsClosed (N : Set G))
    (y : H1ConjInvariants G M N) :
    transgression G M N hN y = 0 ↔
      ∃ ψ : G →ₜ* Multiplicative M, ψ.comp (ContinuousMonoidHom.subgroupSubtype N) =
        Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) (y : H1 N M)) := by
  rw [← AddMonoidHom.mem_ker, ← fiveTerm_exact_H1N G M N hN,
    mem_range_explicitResConj1_iff_exists_extension htriv]

end Profinite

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
    refine ⟨ψ, fun n ↦ ?_⟩
    simpa [ContinuousMonoidHom.subgroupSubtype_apply] using DFunLike.congr_fun hψ n
  · rintro ⟨ψ, hψ⟩
    refine ⟨⟨ψ, continuous_of_discreteTopology⟩, ContinuousMonoidHom.ext fun n ↦ ?_⟩
    simpa [ContinuousMonoidHom.subgroupSubtype_apply] using hψ n

include htriv in
/-- **The transgression vanishes on a retract.** If the normal subgroup `N` of a discrete group `G`
is a retract of `G`, that is `r : G →* N` restricts to the identity on `N`, then every
conjugation-invariant class of `H¹(N, M)` with trivial coefficients has vanishing transgression: the
character it represents extends to `G` through `r`. -/
theorem discreteTransgression_eq_zero_of_retraction (r : G →* N) (hr : ∀ n : N, r n = n)
    (y : H1ConjInvariants G M N) : discreteTransgression G M N y = 0 :=
  (discreteTransgression_eq_zero_iff_exists_extension htriv y).2
    ⟨(Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m)
      (y : H1 N M))).toMonoidHom.comp r, fun n ↦ by simp [hr]⟩

end Discrete

end TauCeti.ContCohomology
