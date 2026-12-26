/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Exact
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient.RelativeTrace
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Basic

import TauCeti.RepresentationTheory.Homological.ContCohomology.DeltaNaturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact

/-!
# Vanishing of relative traces on first cohomology

Let `G` be a compact topological group and let all coefficient modules be discrete. Let `V ≤ U` be
subgroups of `G`, with `V` of finite index in `U`. The relative trace of coinduced modules induces
maps

```text
H¹(G, Coind_V^G A) → H¹(G, Coind_U^G A),
H¹(G, Coind_V^G M ⧸ M) → H¹(G, Coind_U^G N ⧸ N),
```

the first of which is corestriction from `V` to `U` under Shapiro's lemma. The first
condition below lifts the image of the second map to `H¹(G, Coind_U^G N)`, and the second makes the
first map zero. Together they make the second map zero along `W ≤ V ≤ U`, for small `V` and `W`.

* On `Coind ⧸ M` the obstruction to lifting a class to `H¹(G, Coind_V^G M)` lies in `H²(G, M)`, and
  the trace multiplies it by the index `[U : V]`. So if this index kills the coefficients, the
  image of the trace comes from `H¹(G, Coind_U^G N)`.
* Let `G` be profinite, let `U` and `V` be closed, and let `0 → A → B → C → 0` be exact with
  `H¹(G, Coind_V^G B) = 0`. Every class of `H¹(G, Coind_V^G A)` is then the connecting image of an
  element of `C^V`. So if all norms from `C^V` to `C^U` come from `B^U`, the trace is zero. For the
  Kummer sequence of a field the condition is that all norms of an extension are `n`-th powers.

## Main results

* `TauCeti.ContCohomology.explicitCoeff1_relativeTrace_mem_range`: the first criterion.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitCoeff1_relativeTrace_eq_zero`: the second.
* `TauCeti.ContCohomology.explicitCoeff1_relativeTrace_comp_eq_zero`: for `W ≤ V ≤ U` with `W` of
  finite index in `U`, the trace `H¹(G, Coind_W^G M ⧸ M) → H¹(G, Coind_U^G P ⧸ P)` is zero if
  `[V : W]` kills the coefficients and the trace `H¹(G, Coind_V^G P) → H¹(G, Coind_U^G P)` is zero.
-/

public section

namespace TauCeti.ContCohomology

open DiscreteCoind

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U V : Subgroup G}

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

section Quotient

variable {M N : Type*} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul G M] [AddCommGroup N] [DistribMulAction G N]
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul G N]

/-- **The trace between quotients of coinduced modules lifts on `H¹` when the index kills the
coefficients**: let `G` be compact, let `V` have finite index in `U`, and let `φ : M → N` be a map
of discrete modules. If `[U : V] • φ m = 0` for all `m`, the image of
`H¹(G, Coind_V^G M ⧸ M) → H¹(G, Coind_U^G N ⧸ N)` lies in the image of `H¹(G, Coind_U^G N)`. -/
theorem explicitCoeff1_relativeTrace_mem_range [CompactSpace G] [(V.subgroupOf U).FiniteIndex]
    (φ : M →+[G] N) (h : ∀ m, V.relIndex U • φ m = 0) (x : H1 G (CoindQuotient G V M)) :
    explicitCoeff1 G _ (CoindQuotient.relativeTrace (U := U) φ) continuous_of_discreteTopology x ∈
      (explicitCoeff1 G _ (coindShortExact G U N).projDistribMulActionHom
        continuous_of_discreteTopology).range := by
  rw [DiscreteShortExact.explicitLongExact_H1C, AddMonoidHom.mem_ker]
  let t : DiscreteCoind G V M →+[G] DiscreteCoind G U N :=
    (relativeTrace U V N (Subgroup.subgroupOf_smul_eq U V N)).comp
      (mapHom (φ : M →+ N) fun u => map_smul φ (u : G))
  -- the trace is part of a map of short exact sequences that is zero on `M → N`
  rw [← (coindShortExact G V M).explicitDelta1_coeffMap (coindShortExact G U N) 0 t _
    (fun m => ?_) (fun f => ?_) x]
  · induction (coindShortExact G V M).explicitDelta1 x using QuotientAddGroup.induction_on with
    | H c =>
      rw [explicitCoeff2_mk, H2pi_eq_zero_iff]
      convert zero_mem (B2 G N)
      ext ⟨g, h⟩
      exact cocyclesMap2_apply _ _ _ _ _ _ _ _ c g h
  · rw [coindShortExact_incl, coindShortExact_incl, DistribMulActionHom.zero_apply, map_zero]
    -- the inclusion of the sequence is the additive homomorphism underlying the unit
    change t (unit G V M m) = 0
    rw [DistribMulActionHom.comp_apply, mapHom_unit, relativeTrace_unit, ← map_nsmul, h, map_zero]
  · rw [coindShortExact_proj, coindShortExact_proj, CoindQuotient.relativeTrace_mk]
    -- `t` is by definition the composite in `CoindQuotient.relativeTrace_mk`
    rfl

/-- **A trace between quotients of coinduced modules that is zero on `H¹`**: let `G` be compact, let
`W ≤ V ≤ U` with `W` of finite index in `U`, and let `φ : M → N` and `ψ : N → P` be maps of discrete
modules. If `[V : W]` kills the image of `φ`, and the trace
`H¹(G, Coind_V^G P) → H¹(G, Coind_U^G P)` is zero, then the map
`H¹(G, Coind_W^G M ⧸ M) → H¹(G, Coind_U^G P ⧸ P)` induced by the trace and `ψ ∘ φ` is zero. -/
theorem explicitCoeff1_relativeTrace_comp_eq_zero [CompactSpace G] {W : Subgroup G} (hWV : W ≤ V)
    (hVU : V ≤ U) [(V.subgroupOf U).FiniteIndex] [(W.subgroupOf U).FiniteIndex]
    {P : Type*} [AddCommGroup P] [DistribMulAction G P] [TopologicalSpace P] [DiscreteTopology P]
    [ContinuousSMul G P] (φ : M →+[G] N) (ψ : N →+[G] P) (h : ∀ m, W.relIndex V • φ m = 0)
    (h0 : ∀ y : H1 G (DiscreteCoind G V P), explicitCoeff1 G _
      (relativeTrace U V P (Subgroup.subgroupOf_smul_eq U V P)) continuous_of_discreteTopology y =
        0) (x : H1 G (CoindQuotient G W M)) :
    explicitCoeff1 G _ (CoindQuotient.relativeTrace (U := U) (V := W) (ψ.comp φ))
      continuous_of_discreteTopology x = 0 := by
  have : W.IsFiniteRelIndex U := Subgroup.isFiniteRelIndex_iff_finiteIndex.2 inferInstance
  have : W.IsFiniteRelIndex V := Subgroup.isFiniteRelIndex_of_le_right W hVU
  obtain ⟨y, hy⟩ := explicitCoeff1_relativeTrace_mem_range (U := V) φ h x
  let q := (coindShortExact G V N).projDistribMulActionHom
  let q' := (coindShortExact G U P).projDistribMulActionHom
  let r := CoindQuotient.relativeTrace (U := U) (V := V) ψ
  let m : DiscreteCoind G V N →+[G] DiscreteCoind G V P :=
    mapHom (ψ : N →+ P) fun u => map_smul ψ (u : G)
  let t := relativeTrace U V P (Subgroup.subgroupOf_smul_eq U V P)
  have hq' : Continuous q' := continuous_of_discreteTopology
  have hr : Continuous r := continuous_of_discreteTopology
  have ht : Continuous t := continuous_of_discreteTopology
  -- the trace of the class of `f` is the class of the trace of `ψ ∘ f`
  have hrq (f : DiscreteCoind G V N) : q' (t.comp m f) = r.comp q f := by
    rw [DistribMulActionHom.comp_apply, DistribMulActionHom.comp_apply,
      DiscreteShortExact.projDistribMulActionHom_apply,
      DiscreteShortExact.projDistribMulActionHom_apply, coindShortExact_proj, coindShortExact_proj]
    exact (CoindQuotient.relativeTrace_mk ψ f).symm
  -- the trace in question factors through `r`, by `hy` it suffices to look at classes from
  -- `Coind_V^G N`, and there `r` factors through the trace `t`, which is zero on `H¹`
  rw [← explicitCoeff1_explicitCoeff1 G _ _ r _ continuous_of_discreteTopology hr _
      (CoindQuotient.relativeTrace_relativeTrace hWV hVU φ ψ), ← hy,
    explicitCoeff1_explicitCoeff1 G _ q r (r.comp q) _ _ continuous_of_discreteTopology
      fun f => (DistribMulActionHom.comp_apply r q f).symm,
    ← explicitCoeff1_explicitCoeff1 G _ (t.comp m) q' _ continuous_of_discreteTopology hq' _ hrq,
    ← explicitCoeff1_explicitCoeff1 G _ m t _ continuous_of_discreteTopology ht _
      fun f => (DistribMulActionHom.comp_apply t m f).symm,
    h0, map_zero]

end Quotient

namespace DiscreteShortExact

variable {A B C : Type*} [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A]
  [DiscreteTopology A] [ContinuousSMul G A] [AddCommGroup B] [DistribMulAction G B]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B] [AddCommGroup C]
  [DistribMulAction G C] [TopologicalSpace C] [DiscreteTopology C] [ContinuousSMul G C]

omit [ContinuousSMul G A] [ContinuousSMul G C] in
/-- **The relative trace on `H¹` vanishes when all norms lift**: let `G` be profinite, let `U`
and `V` be closed subgroups with `V` of finite index in `U`, let `0 → A → B → C → 0` be an exact
sequence of discrete modules, and suppose that `H¹(G, Coind_V^G B) = 0`. If the norm from `V` to `U`
of every element of `C^V` is the image of an element of `B^U`, then
`H¹(G, Coind_V^G A) → H¹(G, Coind_U^G A)` is zero. -/
theorem explicitCoeff1_relativeTrace_eq_zero [CompactSpace G] [TotallyDisconnectedSpace G]
    (S : DiscreteShortExact G A B C) (hU : IsClosed (U : Set G)) (hV : IsClosed (V : Set G))
    [(V.subgroupOf U).FiniteIndex] [Subsingleton (H1 G (DiscreteCoind G V B))]
    (h : ∀ c ∈ H0 V C, ∃ b ∈ H0 U B, S.proj b = ∑ q : U ⧸ V.subgroupOf U, q.out • c)
    (x : H1 G (DiscreteCoind G V A)) :
    explicitCoeff1 G _ (relativeTrace U V A (Subgroup.subgroupOf_smul_eq U V A))
      continuous_of_discreteTopology x = 0 := by
  obtain ⟨c, rfl⟩ := (coind V hV (S.restrict V)).explicitDelta0_surjective_of_subsingleton x
  rw [(coind V hV (S.restrict V)).explicitDelta0_coeffMap (coind U hU (S.restrict U)) _
    (relativeTrace U V B (Subgroup.subgroupOf_smul_eq U V B))
    (relativeTrace U V C (Subgroup.subgroupOf_smul_eq U V C)) (fun a => ?_) (fun b => ?_) c,
    ← AddMonoidHom.mem_ker, ← explicitLongExact_H0C]
  · obtain ⟨b, hb, hbc⟩ := h _ (explicitShapiro0 G V C c).property
    refine ⟨(explicitShapiro0 G U B).symm ⟨b, hb⟩, Subtype.ext <| DiscreteCoind.ext fun g => ?_⟩
    rw [coe_explicitCoeff0, coe_explicitCoeff0, projDistribMulActionHom_apply, coind_proj_apply,
      explicitShapiro0_symm_apply, constCoind_apply, relativeTrace_apply_eq_sum]
    simpa only [apply_eq_apply_one_of_mem_H0, explicitShapiro0_apply, restrict_proj] using hbc
  · ext g
    simp only [relativeTrace_apply_eq_sum, coind_incl_apply, restrict_incl, map_sum]
    exact Finset.sum_congr rfl fun q _ => (S.incl_equivariant (q.out : G) _).symm
  · ext g
    simp only [relativeTrace_apply_eq_sum, coind_proj_apply, restrict_proj, map_sum]
    exact Finset.sum_congr rfl fun q _ => (S.proj_equivariant (q.out : G) _).symm

end DiscreteShortExact

end TauCeti.ContCohomology
