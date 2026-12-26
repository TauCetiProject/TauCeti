/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Baire.Lemmas
public import TauCeti.Topology.Algebra.GroupAction.Cocompact
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Subgroup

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In a group that is not locally compact, countably many translates of a compact set
form a meagre union. -/
@[to_additive /-- In an additive group that is not locally compact, countably many translates
of a compact set form a meagre union. -/]
theorem isMeagre_mul_of_countable_of_isCompact (hG : ¬ LocallyCompactSpace G)
    {S K : Set G} (hS : S.Countable) (hK : IsCompact K) : IsMeagre (S * K) := by
  have : Countable S := hS.to_subtype
  refine IsMeagre.mono (s := ⋃ g : S, (g.val * ·) '' K) ?_ (isMeagre_iUnion fun g ↦ ?_)
  · rintro _ ⟨g, hg, k, hk, rfl⟩
    exact mem_iUnion.mpr ⟨⟨g, hg⟩, k, hk, rfl⟩
  · apply IsNowhereDense.isMeagre
    rw [isNowhereDense_iff_forall_notMem_nhds]
    have hc := (hK.image (continuous_const_mul g.val)).closure
    exact fun _ _ h ↦ hG (hc.locallyCompactSpace_of_mem_nhds_of_group h)

/-- A countable subgroup cannot act cocompactly by translation on a non-locally compact
Baire group. -/
@[to_additive not_isCocompactAddAction_of_countable
  /-- A countable additive subgroup cannot act cocompactly by translation on a non-locally
  compact Baire group. -/]
theorem not_isCocompactAction_of_countable [BaireSpace G] (hG : ¬ LocallyCompactSpace G)
    (H : Subgroup G) [Countable H] : ¬ IsCocompactAction H G := by
  rw [isCocompactAction_def]
  rintro ⟨K, hK, hc⟩
  apply not_isMeagre_of_isOpen isOpen_univ (univ_nonempty (α := G))
  have hcH : (H : Set G).Countable := Set.countable_coe_iff.mp ‹Countable H›
  refine (isMeagre_mul_of_countable_of_isCompact hG hcH hK).mono ?_
  intro x _
  obtain ⟨g, k, hk, rfl⟩ := hc x
  exact ⟨g, g.property, k, hk, rfl⟩

/-- Local compactness cannot be omitted from the converse relating compact orbit spaces to
cocompact actions, even for translations by countable dense subgroups. -/
theorem exists_compactSpace_orbitRelQuotient_not_isCocompactAction [BaireSpace G]
    [TopologicalSpace.SeparableSpace G] (hG : ¬ LocallyCompactSpace G) :
    ∃ H : Subgroup G, Countable H ∧ Dense (H : Set G) ∧
      CompactSpace (MulAction.orbitRel.Quotient H G) ∧ ¬ IsCocompactAction H G := by
  obtain ⟨H, hH, hd⟩ := exists_countable_dense_subgroup G
  refine ⟨H, hH, hd, ?_, not_isCocompactAction_of_countable hG H⟩
  have : IndiscreteTopology (G ⧸ H) := QuotientGroup.indiscreteTopology_of_dense hd
  exact (compactSpace_quotient_iff_compactSpace_orbitRelQuotient (x₀ := (1 : G))
    (Homeomorph.mulRight (1 : G)).isProperMap (Homeomorph.mulRight (1 : G)).surjective H).mp
    inferInstance

end TauCeti
