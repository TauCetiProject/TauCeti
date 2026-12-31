/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Sets.VietorisTopology

/-!
# Interior membership and hitting events for nonempty compact sets

A compact set contains a point in its interior exactly when it contains some member of a
neighbourhood basis at that point. With a countable basis, the union in
`TopologicalSpace.NonemptyCompacts.setOf_mem_interior_eq_biUnion` is countable, which helps
prove measurability of interior membership events.

For a continuous action, the pairs `(g, K)` whose translated compact set `g • K` hits a
closed set form a closed set in the product with the Vietoris topology. This supplies the
topological input for measurable hitting events in germ-grain models.

The hitting-set statements are adapted from B. Braams, `lean-MSSS`,
`MSSS/StochasticGeometry/RandomClosedSets.lean` (<https://github.com/bjbraams/lean-MSSS>),
where the grains are closed sets with the Fell topology.
-/

public section

open Set TopologicalSpace
open scoped Pointwise

namespace TauCeti

variable {M α : Type*} [TopologicalSpace M] [TopologicalSpace α]

/-- For a continuous action of `M` on `α` and a closed set `F` of `α`, the pairs `(g, K)` of an
element of `M` and a nonempty compact set of `α` for which `g • K` hits `F` form a closed set. -/
@[to_additive /-- For a continuous additive action of `M` on `α` and a closed set `F` of `α`, the
pairs `(g, K)` of an element of `M` and a nonempty compact set of `α` for which the translate
`g +ᵥ K` hits `F` form a closed set. -/]
theorem isClosed_setOf_smul_inter_nonempty [SMul M α] [ContinuousSMul M α] {F : Set α}
    (hF : IsClosed F) :
    IsClosed {p : M × NonemptyCompacts α | ((p.1 • (p.2 : Set α)) ∩ F).Nonempty} := by
  have hc : Continuous fun p : M × NonemptyCompacts α ↦
      p.2.map (fun a ↦ p.1 • a) (continuous_const_smul p.1) :=
    Continuous.nonemptyCompacts_map' (f := Prod.snd) (g := fun p a ↦ p.1 • a) continuous_snd
      (by fun_prop)
  -- The set is the preimage of the compact sets hitting `F` under `(g, K) ↦ g • K`,
  -- since the carrier of `K.map (g • ·)` is by definition the image `g • K`.
  exact (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed hF).preimage hc

end TauCeti

open scoped Topology

/-- A compact set has `x` in its interior exactly when it contains a member of the given
neighbourhood basis at `x`. -/
theorem TopologicalSpace.NonemptyCompacts.setOf_mem_interior_eq_biUnion
    {X ι : Type*} [TopologicalSpace X] (x : X) {p : ι → Prop} {s : ι → Set X}
    (h : (𝓝 x).HasBasis p s) :
    {K : NonemptyCompacts X | x ∈ interior (K : Set X)} =
      ⋃ i ∈ {i | p i}, {K : NonemptyCompacts X | s i ⊆ K} := by
  ext K
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop, mem_interior_iff_mem_nhds, h.mem_iff]
