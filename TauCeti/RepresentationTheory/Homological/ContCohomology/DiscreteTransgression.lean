/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression

/-!
# The transgression of a discrete group

Let `N` be a normal subgroup of a group `G` carrying the discrete topology, and `M` a topological
`G`-module. Every cochain on `G` is then continuous, so the explicit low-degree model of continuous
cohomology is the cohomology of the abstract group. This file constructs the **transgression**

```text
tg : H¹(N, M)^{G ⧸ N} → H²(G ⧸ N, M ^ N)
```

for such `G` and proves exactness of the five-term sequence

```text
0 → H¹(G ⧸ N, M ^ N) → H¹(G, M) → H¹(N, M)^{G ⧸ N} → H²(G ⧸ N, M ^ N) → H²(G, M)
```

at `H¹(N, M)^{G ⧸ N}` and at `H²(G ⧸ N, M ^ N)`. The profinite transgression
(`TauCeti.ContCohomology.transgression`) needs compactness to choose the conjugation primitives
continuously; for a discrete group a set-theoretic section of `G → G ⧸ N` and an arbitrary choice
of primitives give a transgression lift (`exists_isTransgressionLift_of_discreteTopology`). The
transgression and its exactness are then those of
`TauCeti.ContCohomology.transgressionOfLifts`, which is built from any supply of lifts.

## Main definitions

* `TauCeti.ContCohomology.discreteTransgression`: the transgression of a discrete group.

## Main statements

* `TauCeti.ContCohomology.exists_isTransgressionLift_of_discreteTopology`: every `1`-cocycle on `N`
  with conjugation-invariant class has a transgression lift.
* `TauCeti.ContCohomology.discreteTransgression_eq_mk_cocycle`: the transgression is the class of
  the descended coboundary of any transgression lift of any representative.
* `TauCeti.ContCohomology.fiveTerm_exact_H1N_of_discreteTopology` and
  `TauCeti.ContCohomology.fiveTerm_exact_H2Q_of_discreteTopology`: exactness of the five-term
  sequence at `H¹(N, M)^{G ⧸ N}` and at `H²(G ⧸ N, M ^ N)`.
* `TauCeti.ContCohomology.explicitResConj1_top_bijective` and
  `TauCeti.ContCohomology.explicitInfl1_bot_bijective`: for `N = G` restriction, and for `N = 1`
  inflation, is an isomorphism in degree one.
-/

public section

namespace TauCeti.ContCohomology

universe u v

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

variable {G M N} in
/-- **Transgression lifts exist for a discrete group.** A `1`-cocycle on a normal subgroup of a
discrete group whose class is conjugation-invariant has a transgression lift: the lift through a
set-theoretic section of `G → G ⧸ N` and an arbitrary choice of conjugation primitives, both
continuous because `G` and `G ⧸ N` are discrete. -/
theorem exists_isTransgressionLift_of_discreteTopology {c : Z1 N M}
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) :
    ∃ f : G → M, IsTransgressionLift (c : N → M) f := by
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology (isOpen_discrete _)
  choose F hF using exists_smul_conj_sub_eq_d0_of_mem_H1ConjInvariants hc
  exact exists_isTransgressionLift_of_section (fun q : G ⧸ N => q.out) (fun q => q.out_eq')
    continuous_of_discreteTopology c.property continuous_of_discreteTopology hF

attribute [local instance] TauCeti.continuousSMul_quotient_fixedPoints_of_discreteTopology

/-- **The transgression of a discrete group** `tg : H¹(N, M)^{G ⧸ N} → H²(G ⧸ N, M ^ N)`: lift a
representative cocycle to `G` through a set-theoretic section, differentiate, and descend to
`G ⧸ N`. The class depends neither on the lift nor on the representative
(`discreteTransgression_eq_mk_cocycle`). -/
noncomputable def discreteTransgression :
    H1ConjInvariants G M N →+ H2 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  transgressionOfLifts G M N fun _ => exists_isTransgressionLift_of_discreteTopology

/-- **The transgression through an arbitrary lift.** The transgression of a class is the class of
the descended coboundary of any transgression lift of any representative cocycle. -/
theorem discreteTransgression_eq_mk_cocycle (y : H1ConjInvariants G M N) (c : Z1 N M)
    (hc : (c : H1 N M) = y) {f : G → M} (hf : IsTransgressionLift (c : N → M) f) :
    discreteTransgression G M N y = (hf.cocycle : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :=
  transgressionOfLifts_eq_mk_cocycle G M N _ y c hc hf

/-- **Transgression kills restriction.** The transgression of the restriction of a class in
`H¹(G, M)` vanishes. -/
theorem discreteTransgression_explicitResConj1 (x : H1 G M) :
    discreteTransgression G M N (explicitResConj1 G M N x) = 0 :=
  transgressionOfLifts_explicitResConj1 G M N _ x

/-- **Inflation kills transgression.** The inflation to `H²(G, M)` of a transgressed class
vanishes. -/
theorem explicitInfl2_discreteTransgression (y : H1ConjInvariants G M N) :
    explicitInfl2 G M N (discreteTransgression G M N y) = 0 :=
  explicitInfl2_transgressionOfLifts G M N _ y

/-- **Exactness of the five-term sequence at `H¹(N, M) ^ (G ⧸ N)`** for a discrete group: a
conjugation-invariant class has vanishing transgression exactly when it is the restriction of a
class in `H¹(G, M)`. -/
theorem fiveTerm_exact_H1N_of_discreteTopology :
    (explicitResConj1 G M N).range = (discreteTransgression G M N).ker :=
  fiveTerm_exact_H1N_transgressionOfLifts G M N _

/-- **Exactness of the five-term sequence at `H²(G ⧸ N, M ^ N)`** for a discrete group: a class
inflates to zero in `H²(G, M)` exactly when it is a transgression. -/
theorem fiveTerm_exact_H2Q_of_discreteTopology :
    (discreteTransgression G M N).range = (explicitInfl2 G M N).ker :=
  fiveTerm_exact_H2Q_transgressionOfLifts G M N _

/-! ### The extreme cases `N = G` and `N = 1` -/

/-- **The five-term sequence for `N = G`.** The quotient `G ⧸ G` is trivial, so its cohomology
vanishes in degrees one and two, and restriction `H¹(G, M) → H¹(⊤, M)^{G ⧸ ⊤}` to the subgroup
`⊤` is bijective. -/
theorem explicitResConj1_top_bijective : Function.Bijective (explicitResConj1 G M ⊤) := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := (explicitInfResConj_exact G M ⊤).ge hx
    rw [Subsingleton.elim z 0, map_zero]
  · have hy : y ∈ (discreteTransgression G M ⊤).ker := Subsingleton.elim _ _
    rw [← fiveTerm_exact_H1N_of_discreteTopology] at hy
    exact hy

/-- **The five-term sequence for `N = 1`.** The trivial subgroup has vanishing `H¹`, so inflation
`H¹(G ⧸ 1, M ^ 1) → H¹(G, M)` is bijective. -/
theorem explicitInfl1_bot_bijective : Function.Bijective (explicitInfl1 G M ⊥) :=
  ⟨explicitInfl1_injective G M ⊥, fun x ↦
    (explicitInfRes_exact G M ⊥).ge (Subsingleton.elim (explicitRes1 G M ⊥ x) 0)⟩

end TauCeti.ContCohomology
