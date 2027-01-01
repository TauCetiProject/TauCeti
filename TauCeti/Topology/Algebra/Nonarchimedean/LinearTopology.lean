/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.OpenSubgroupBasis

/-!
# A linear topology is nonarchimedean and compatible with the algebraic operations

If the neighbourhoods of zero of a topological module `M` over `R` have a basis of submodules
(`IsLinearTopology R M`) and the translations of `M` are continuous, then `M` is a topological
additive group, because submodules are closed under addition and negation. Every element of `R` acts
continuously on `M`, because submodules are closed under the scalar action. Every neighbourhood of
zero then contains an open additive subgroup, namely the underlying subgroup of an open submodule.
So `M` is a nonarchimedean additive group, and a linearly topologized ring is a nonarchimedean
ring. A ring that is linearly topologized on both sides, with continuous translations, is a
topological ring, because open ideals absorb multiplication.

Conversely, the topology of a nonarchimedean additive commutative group is `ℤ`-linear, because its
open subgroups are the open `ℤ`-submodules.

The results on topological groups and rings are theorems rather than instances, because each would
form an instance loop. The topological group and topological ring results assume continuous
translations, which their own conclusions supply, since `IsTopologicalAddGroup M` gives
`ContinuousConstVAdd M M`. The nonarchimedean results would loop with the converse instances,
`IsLinearTopology.int` over `ℤ` and `TauCeti.NonarchimedeanAddGroup.isLinearTopology` over a compact
ring. The continuity of the scalar action is a theorem so that a search for
`ContinuousConstSMul R M` does not look for a linear topology.

## Main results

* `IsLinearTopology.isTopologicalAddGroup`: a linearly topologized module with continuous
  translations is a topological additive group.
* `IsLinearTopology.continuousConstSMul`: on a linearly topologized module with continuous
  translations, every scalar acts continuously.
* `IsLinearTopology.continuousConstSMul_of_isScalarTower`: so does every scalar of a type which acts
  on the module through the ring.
* `IsLinearTopology.continuousSMul_of_discreteTopology`: if the ring is discrete, its action on such
  a module is jointly continuous.
* `IsLinearTopology.nonarchimedeanAddGroup`: a linearly topologized module with continuous
  translations is a nonarchimedean additive group.
* `IsLinearTopology.isTopologicalRing`: a two-sided linearly topologized ring with continuous
  translations is a topological ring.
* `IsLinearTopology.nonarchimedeanRing`: a linearly topologized ring is a nonarchimedean ring.
* `IsLinearTopology.int`: the topology of a nonarchimedean additive commutative group is `ℤ`-linear.
-/

public section

open Topology

namespace IsLinearTopology

/-- **A linearly topologized module with continuous translations is a topological additive
group**: addition and negation are continuous at zero because submodules are closed under them, and
continuous translations carry this to every point. Not an instance, since `IsTopologicalAddGroup M`
itself supplies continuous translations. -/
theorem isTopologicalAddGroup (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [ContinuousConstVAdd M M] [IsLinearTopology R M] :
    IsTopologicalAddGroup M := by
  have hb := hasBasis_submodule R (M := M)
  refine .of_comm_of_nhds_zero ?_ ?_ fun x ↦ ?_
  · exact (hb.prod_self.tendsto_iff hb).2 fun N hN ↦ ⟨N, hN, fun _ h ↦ N.add_mem h.1 h.2⟩
  · exact (hb.tendsto_iff hb).2 fun N hN ↦ ⟨N, hN, fun _ ↦ N.neg_mem⟩
  · have hx := (Homeomorph.vadd x).map_nhds_eq (0 : M)
    simp only [Homeomorph.vadd_apply, vadd_eq_add, add_zero] at hx
    exact hx.symm

/-- On a linearly topologized module with continuous translations, every scalar acts continuously.
No topology on the scalars is involved. -/
theorem continuousConstSMul (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [ContinuousConstVAdd M M] [IsLinearTopology R M] :
    ContinuousConstSMul R M where
  continuous_const_smul r := by
    have := isTopologicalAddGroup R (M := M)
    refine continuous_of_continuousAt_zero (DistribSMul.toAddMonoidHom M r) ?_
    rw [ContinuousAt, map_zero]
    exact (tendsto_smul_zero R (fun _ ↦ r) id Filter.tendsto_id).congr fun x ↦ by simp

/-- Let `M` be a linearly topologized module over `R` with continuous translations, and let `S` act
on `M` through `R`, for example `M = R` an algebra over `S`. Then every element of `S` acts
continuously on `M`. -/
theorem continuousConstSMul_of_isScalarTower (S R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [SMul S R] [SMul S M] [IsScalarTower S R M] [TopologicalSpace M] [ContinuousConstVAdd M M]
    [IsLinearTopology R M] : ContinuousConstSMul S M :=
  have := continuousConstSMul R M
  IsScalarTower.continuousConstSMul S R M

/-- The action of a discrete ring on a linearly topologized module with continuous translations is
jointly continuous. -/
theorem continuousSMul_of_discreteTopology (R M : Type*) [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [ContinuousConstVAdd M M] [IsLinearTopology R M] : ContinuousSMul R M :=
  have := continuousConstSMul R M
  ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩

/-- **A two-sided linearly topologised ring is a topological ring**, as soon as its translations
are continuous. For a commutative ring the `Rᵐᵒᵖ` hypothesis is supplied automatically. -/
theorem isTopologicalRing {R : Type*} [Ring R] [TopologicalSpace R] [ContinuousConstVAdd R R]
    [IsLinearTopology R R] [IsLinearTopology Rᵐᵒᵖ R] : IsTopologicalRing R :=
  have := isTopologicalAddGroup R (M := R)
  .of_addGroup_of_nhds_zero
    (tendsto_mul_zero_of_right (R := R) (f := 𝓝 0 ×ˢ 𝓝 0) Prod.fst Prod.snd Filter.tendsto_snd)
    (fun x₀ ↦ tendsto_mul_zero_of_right (R := R) (f := 𝓝 0) (fun _ ↦ x₀) id Filter.tendsto_id)
    fun x₀ ↦ tendsto_mul_zero_of_left (R := R) (f := 𝓝 0) id (fun _ ↦ x₀) Filter.tendsto_id

/-- A linearly topologized module with continuous translations is a nonarchimedean additive group:
each open submodule inside a neighbourhood of zero is an open additive subgroup. -/
theorem nonarchimedeanAddGroup (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [ContinuousConstVAdd M M] [IsLinearTopology R M] :
    NonarchimedeanAddGroup M :=
  have := isTopologicalAddGroup R (M := M)
  { is_nonarchimedean U hU := by
      obtain ⟨N, hN, hNU⟩ := (hasBasis_open_submodule R).mem_iff.1 hU
      exact ⟨⟨N.toAddSubgroup, hN⟩, hNU⟩ }

/-- A linearly topologized ring is a nonarchimedean ring: each open ideal inside a neighbourhood of
zero is an open additive subgroup. -/
theorem nonarchimedeanRing (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsLinearTopology R R] : NonarchimedeanRing R where
  is_nonarchimedean := (nonarchimedeanAddGroup R (M := R)).is_nonarchimedean

/-- The topology of a nonarchimedean additive commutative group is `ℤ`-linear: its open subgroups
are the open `ℤ`-submodules. -/
instance (priority := 100) int {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [NonarchimedeanAddGroup M] : IsLinearTopology ℤ M :=
  .mk_of_hasBasis' ℤ (NonarchimedeanAddGroup.nhds_zero_hasBasis_openAddSubgroup M)
    fun _ k _ hm ↦ zsmul_mem hm k

end IsLinearTopology
