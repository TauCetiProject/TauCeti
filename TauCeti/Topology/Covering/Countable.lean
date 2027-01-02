/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Topology.Bases
public import TauCeti.Topology.Covering.Comp

/-!
# Countability properties of covering spaces

Let `p : E → X` be a covering map with `E` connected and `X` second countable. Then `E` is
second countable. No local connectedness, Hausdorff property or countability of the fibres is
assumed: the countability of the fibres is a consequence (`IsCoveringMap.countable_fiber`).

The proof is a chain argument. Countably many evenly covered open sets `U` cover `X`, and the
sheets over them are open subsets of `E`, each homeomorphic to its base `U` and hence second
countable. Two sheets over the same `U` are disjoint, so a given sheet meets only countably many
sheets over each `U`: they cut out pairwise disjoint nonempty open subsets of a separable space.
Thus every sheet has countably many neighbouring sheets, the sheets reachable from a fixed one by
finite chains of overlapping sheets are countably many, and their union is open and closed in `E`.
By connectedness it is all of `E`, a countable union of open second-countable subspaces
(`TauCeti.secondCountableTopology_of_isOpen_cover`).

For a quotient covering map with nonempty Lindelöf total space, the group is countable
(`IsQuotientCoveringMap.countable`): countably many open sets disjoint from their nontrivial
translates cover the total space, and each of them contains at most one point of an orbit.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Proposition 4.40.
* Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

variable {E : Type*} [TopologicalSpace E]

variable {X : Type*} [TopologicalSpace X] {p : E → X}

/-- **Connected coverings of second-countable spaces are second countable.** The total space of
a covering map with connected total space over a second-countable space is second countable. -/
theorem _root_.IsCoveringMap.secondCountableTopology [SecondCountableTopology X]
    [PreconnectedSpace E] (hp : IsCoveringMap p) : SecondCountableTopology E := by
  choose U hxU hU S hSo hSi _ _ hSd hSU using fun x ↦ (hp x).exists_sheets
  refine secondCountableTopology_of_preimage_isOpen_cover p
    (HereditarilyLindelofSpace.isLindelof (range p)) U hU
    (range_subset_iff.mpr fun e ↦ mem_iUnion.mpr ⟨p e, hxU (p e)⟩) S hSo (fun x j ↦ ?_) hSd
    (fun x ↦ (hSU x).subset)
  have hlocal := hp.isLocalHomeomorph.comp (hSo x j).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hemb := hlocal.isOpenEmbedding_of_injective
    (fun e e' h ↦ Subtype.ext (hSi x j e.property e'.property h))
  exact hemb.isEmbedding.secondCountableTopology

/-- The fibres of a covering map with connected total space over a second-countable space are
countable. -/
theorem _root_.IsCoveringMap.countable_fiber [SecondCountableTopology X] [PreconnectedSpace E]
    (hp : IsCoveringMap p) (x : X) : Countable (p ⁻¹' {x}) := by
  have := hp.secondCountableTopology
  have := (hp x).discreteTopology_fiber
  exact separableSpace_iff_countable.mp inferInstance

/-- **The group of a quotient covering map with nonempty Lindelöf total space is countable.** -/
theorem _root_.IsQuotientCoveringMap.countable {G : Type*} [Group G] [MulAction G E]
    [LindelofSpace E] [Nonempty E] (hp : IsQuotientCoveringMap p G) : Countable G := by
  obtain ⟨e⟩ := ‹Nonempty E›
  choose U hU hUdisj using hp.disjoint
  obtain ⟨T, hT, hcover⟩ := LindelofSpace.elim_nhds_subcover U hU
  have := hT.to_subtype
  have hmem (g : G) : ∃ x : T, g • e ∈ U x := by
    have h : g • e ∈ ⋃ x ∈ T, U x := hcover ▸ mem_univ _
    simpa using h
  choose f hf using hmem
  -- If `g • e` and `h • e` lie in the same `U x`, then `g * h⁻¹` maps a point of `U x` into `U x`.
  refine Function.Injective.countable (f := f) fun g h hgh ↦ ?_
  exact mul_inv_eq_one.1 (hUdisj (f g) (g * h⁻¹)
    ⟨g • e, ⟨h • e, hgh ▸ hf h, by simp [mul_smul]⟩, hf g⟩)

end TauCeti
