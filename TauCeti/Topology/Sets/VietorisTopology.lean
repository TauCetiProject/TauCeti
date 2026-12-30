/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Sets.VietorisTopology
import TauCeti.Topology.Connected.Compact

/-!
# Closed conditions in the Vietoris topology

For a continuous action, the pairs `(g, K)` whose translated compact set `g • K` hits a
closed set form a closed set in the product with the Vietoris topology
(`TauCeti.isClosed_setOf_smul_inter_nonempty`). This supplies the topological input for measurable
hitting events in germ-grain models.

In an R₁ space, for instance in a Hausdorff space, the preconnected compact sets form a closed set
in the Vietoris topology (`TopologicalSpace.Compacts.isClosed_setOfPred_isPreconnected`): a limit of
preconnected compact sets is preconnected if it is compact.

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

/-- In an R₁ space the preconnected compact sets form a closed set in the Vietoris topology: a
compact set that is a limit of preconnected compact sets is preconnected. This fails in a `T₁`
space: for the cofinite topology on `ℕ`, every neighbourhood of `{0, 1}` contains infinite sets,
which are preconnected. -/
theorem TopologicalSpace.Compacts.isClosed_setOfPred_isPreconnected {X : Type*}
    [TopologicalSpace X] [R1Space X] : IsClosed {K : Compacts X | IsPreconnected (K : Set X)} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun K hK ↦ ?_)
  obtain ⟨U, V, hU, hV, hUV, hKUV, hKU, hKV⟩ :=
    K.isCompact.exists_isOpen_disjoint_of_not_isPreconnected hK
  filter_upwards [(isOpen_subsets_of_isOpen (hU.union hV)).mem_nhds hKUV,
    (isOpen_inter_nonempty_of_isOpen hU).mem_nhds hKU,
    (isOpen_inter_nonempty_of_isOpen hV).mem_nhds hKV] with L hLUV hLU hLV hL
  obtain ⟨z, -, hzU, hzV⟩ := hL U V hU hV hLUV hLU hLV
  exact disjoint_left.1 hUV hzU hzV
