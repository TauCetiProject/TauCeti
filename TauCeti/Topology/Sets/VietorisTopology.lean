/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Sets.VietorisTopology
import TauCeti.Topology.Connected.Basic

/-!
# Closed conditions in the Vietoris topology

For a continuous action, the pairs `(g, K)` whose translated compact set `g • K` hits a
closed set form a closed set in the product with the Vietoris topology
(`TauCeti.isClosed_setOf_smul_inter_nonempty`). This supplies the topological input for measurable
hitting events in germ-grain models.

In an R₁ space, for instance in a Hausdorff space, the preconnected compact sets form a closed set
in the Vietoris topology (`TauCeti.isClosed_setOfPred_isPreconnected`): a limit of preconnected
compact sets is preconnected if it is compact.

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

/-- In an R₁ space the preconnected compact sets form a closed set in the Vietoris topology: a
compact set that is a limit of preconnected compact sets is preconnected. This fails in a `T₁`
space: for the cofinite topology on `ℕ`, every neighbourhood of `{0, 1}` contains infinite sets,
which are preconnected. -/
theorem isClosed_setOfPred_isPreconnected [R1Space α] :
    IsClosed {K : Compacts α | IsPreconnected (K : Set α)} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun K hK ↦ ?_)
  obtain ⟨U, V, hU, hV, hUV, hKUV, hKU, hKV⟩ :=
    K.isCompact.exists_isOpen_disjoint_of_not_isPreconnected hK
  filter_upwards [(Compacts.isOpen_subsets_of_isOpen (hU.union hV)).mem_nhds hKUV,
    (Compacts.isOpen_inter_nonempty_of_isOpen hU).mem_nhds hKU,
    (Compacts.isOpen_inter_nonempty_of_isOpen hV).mem_nhds hKV] with L hLUV hLU hLV hL
  obtain ⟨z, -, hzU, hzV⟩ := hL U V hU hV hLUV hLU hLV
  exact disjoint_left.1 hUV hzU hzV

/-- In a metric space, the pairs `(x, K)` of a point and a nonempty compact set for which `K`
contains the open ball of radius `r` about `x` form a closed set. -/
theorem isClosed_setOfPred_ball_subset {X : Type*} [MetricSpace X] (r : ℝ) :
    IsClosed {p : X × NonemptyCompacts X | Metric.ball p.1 r ⊆ (p.2 : Set X)} := by
  -- The condition is that every `y` is either outside the ball of radius `r` about `x`, or in `K`.
  have h : {p : X × NonemptyCompacts X | Metric.ball p.1 r ⊆ (p.2 : Set X)} =
      ⋂ y : X, ((Prod.fst ⁻¹' Metric.ball y r)ᶜ ∪ {p | y ∈ p.2}) := by
    ext p
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq, subset_def,
      Metric.mem_ball, SetLike.mem_coe, dist_comm p.1, imp_iff_not_or]
  rw [h]
  exact isClosed_iInter fun y ↦
    (Metric.isOpen_ball.preimage continuous_fst).isClosed_compl.union
      (NonemptyCompacts.isClosed_setOfPred_mem.preimage (continuous_const.prodMk continuous_snd))

end TauCeti
