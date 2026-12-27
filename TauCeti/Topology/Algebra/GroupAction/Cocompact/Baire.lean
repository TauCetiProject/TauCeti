/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Baire.Lemmas
public import TauCeti.Topology.Algebra.GroupAction.Cocompact.Basic
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.Topology.Algebra.Group.SigmaCompact
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.GroupAction.Minimal

/-!
# Compact orbit spaces without cocompactness

A countable dense subgroup of a non-locally compact Baire group has compact orbit space,
but the translates of any compact set form a meagre union. This applies for example to the
additive group of an infinite-dimensional separable Hilbert space.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G]

variable [IsTopologicalGroup G] [BaireSpace G]

/-- A σ-compact subgroup cannot act cocompactly by translation on a non-locally compact
Baire group. -/
@[to_additive not_isCocompactAddAction_of_isSigmaCompact
  /-- A σ-compact additive subgroup cannot act cocompactly by translation on a non-locally
  compact Baire group. -/]
theorem not_isCocompactAction_of_isSigmaCompact (hG : ¬ LocallyCompactSpace G)
    {H : Subgroup G} (hH : IsSigmaCompact (H : Set G)) : ¬ IsCocompactAction H G := by
  rw [isCocompactAction_def]
  rintro ⟨K, hK, hc⟩
  apply not_isMeagre_of_isOpen isOpen_univ (univ_nonempty (α := G))
  refine ((hH.mul hK.isSigmaCompact).isMeagre_of_group hG).mono ?_
  intro x _
  obtain ⟨g, k, hk, rfl⟩ := hc x
  exact ⟨g, g.property, k, hk, by rw [Subgroup.smul_def, smul_eq_mul]⟩

/-- A separable Baire group that is not locally compact has a countable dense subgroup
whose translation action has compact orbit space but is not cocompact. -/
@[to_additive exists_compactSpace_orbitRelQuotient_not_isCocompactAddAction
  /-- A separable additive Baire group that is not locally compact has a countable dense
  subgroup whose translation action has compact orbit space but is not cocompact. -/]
theorem exists_compactSpace_orbitRelQuotient_not_isCocompactAction
    [TopologicalSpace.SeparableSpace G] (hG : ¬ LocallyCompactSpace G) :
    ∃ H : Subgroup G, Countable H ∧ Dense (H : Set G) ∧
      CompactSpace (MulAction.orbitRel.Quotient H G) ∧ ¬ IsCocompactAction H G := by
  obtain ⟨H, hH, hd⟩ := exists_countable_dense_subgroup G
  have := indiscreteTopology_orbitRelQuotient_of_dense hd
  refine ⟨H, hH, hd, inferInstance, not_isCocompactAction_of_isSigmaCompact hG ?_⟩
  simpa using isSigmaCompact_iUnion_of_isCompact (fun g : H ↦ ({(g : G)} : Set G))
    (fun _ ↦ isCompact_singleton)

end TauCeti
