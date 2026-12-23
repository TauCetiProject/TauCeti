/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# The topology of inverse limits

Let `X i` be topological spaces with transition maps `f h : X j → X i` for `i ≤ j`. The inverse
limit is the set of *compatible families* `x : ∀ i, X i`, those with `f h (x j) = x i` for every
`i ≤ j`, with the topology induced by the product. This file shows that it is closed in the
product and describes the neighbourhoods of a point in the limit of discrete spaces. The system is
given by its transition maps, with no functor and no category instance on the index. That
compatible families exist is a matter of compactness, for which see
`TauCeti/Topology/Compactness/InverseSystem.lean`.

## Main statements

* `TauCeti.isClosed_setOf_forall_map_eq`: the compatible families form a closed subset of the
  product.
* `Topology.IsInducing.hasBasis_nhds_of_forall_map_eq`: in the inverse limit of a system of
  discrete spaces over a directed index, a point has a basis of neighbourhoods given by its single
  components.
-/

public section

namespace TauCeti

open Topology

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- The compatible families of a system of Hausdorff spaces with continuous transition maps form a
closed subset of the product. -/
theorem isClosed_setOf_forall_map_eq [LE ι] [∀ i, T2Space (X i)]
    {f : ∀ ⦃i j⦄, i ≤ j → X j → X i} (hf : ∀ ⦃i j⦄ (h : i ≤ j), Continuous (f h)) :
    IsClosed {x : ∀ i, X i | ∀ ⦃i j⦄ (h : i ≤ j), f h (x j) = x i} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun h ↦
    isClosed_eq ((hf h).comp (continuous_apply j)) (continuous_apply i)

/-- Let `X` be a system of discrete spaces over a directed index and let `Y` have the topology
induced by a compatible family of maps `p i : Y → X i`, as for the inverse limit. Then the points
with the same `i`-th projection as `x`, for varying `i`, are a basis of neighbourhoods of `x`. -/
theorem _root_.Topology.IsInducing.hasBasis_nhds_of_forall_map_eq [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] [∀ i, DiscreteTopology (X i)]
    {f : ∀ ⦃i j⦄, i ≤ j → X j → X i} {Y : Type*} [TopologicalSpace Y] {p : ∀ i, Y → X i}
    (hp : IsInducing fun y i ↦ p i y) (hf : ∀ ⦃i j⦄ (h : i ≤ j) (y : Y), f h (p j y) = p i y)
    (x : Y) : (𝓝 x).HasBasis (fun _ : ι ↦ True) fun i ↦ {y | p i y = p i x} := by
  refine ⟨fun t ↦ ⟨fun ht ↦ ?_, fun ⟨i, _, hi⟩ ↦ Filter.mem_of_superset ?_ hi⟩⟩
  -- A neighbourhood contains the points agreeing with `x` on a finite set `I` of indices, hence
  -- those agreeing with `x` at any upper bound of `I`.
  · rw [hp.nhds_eq_comap, nhds_pi, Filter.mem_comap] at ht
    obtain ⟨u, hu, hut⟩ := ht
    obtain ⟨I, hI, v, hv, hvu⟩ := Filter.mem_pi.1 hu
    obtain ⟨j, hj⟩ := hI.bddAbove
    refine ⟨j, trivial, fun y hy ↦ hut (hvu fun i hi ↦ ?_)⟩
    rw [Set.mem_ofPred_eq] at hy
    dsimp only
    rw [← hf (hj hi) y, hy, hf (hj hi) x]
    exact mem_of_mem_nhds (hv i)
  · exact ((isOpen_discrete {p i x}).preimage ((continuous_apply i).comp hp.continuous)).mem_nhds
      (Set.mem_singleton _)

end TauCeti
