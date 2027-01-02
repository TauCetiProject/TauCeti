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
product when the `X i` are Hausdorff and the transition maps are continuous, and describes the
neighbourhoods of a point when the `X i` are discrete and the index is directed. The system is
given by its transition maps, with no functor and no category instance on the index. That
compatible families exist is a matter of compactness, for which see
`TauCeti/Topology/Compactness/InverseSystem.lean`.

## Main statements

* `TauCeti.isClosed_setOf_forall_map_eq`: the compatible families of a system of Hausdorff
  spaces with continuous transition maps form a closed subset of the product.
* `Topology.IsInducing.mem_closure_of_forall_exists_proj_eq`: in an inverse limit over a
  nonempty directed preorder, matching each level separately suffices for closure membership.
* `Topology.IsInducing.hasBasis_nhds_of_forall_map_eq`: in the inverse limit of a system of
  discrete spaces over a directed index, a point has a basis of neighbourhoods given by its single
  components.
-/

public section

namespace TauCeti

open Filter Topology

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- The compatible families of a system of Hausdorff spaces with continuous transition maps form a
closed subset of the product. -/
theorem isClosed_setOf_forall_map_eq [LE ι] [∀ i, T2Space (X i)]
    {f : ∀ ⦃i j⦄, i ≤ j → X j → X i} (hf : ∀ ⦃i j⦄ (h : i ≤ j), Continuous (f h)) :
    IsClosed {x : ∀ i, X i | ∀ ⦃i j⦄ (h : i ≤ j), f h (x j) = x i} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun h ↦
    isClosed_eq ((hf h).comp (continuous_apply j)) (continuous_apply i)

/-- Suppose a family of projections `p i` indexed by a nonempty directed preorder induces the
topology on `Y`, and agreement with `x` at any level implies agreement at all lower levels.
If for each level some point of `s` agrees with `x` at that level, then `x` lies in the
closure of `s`. -/
theorem _root_.Topology.IsInducing.mem_closure_of_forall_exists_proj_eq [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {Y : Type*} [TopologicalSpace Y] {p : ∀ i, Y → X i}
    (hp : IsInducing fun y i ↦ p i y) {s : Set Y} {x : Y}
    (hle : ∀ ⦃i j⦄, i ≤ j → ∀ ⦃y⦄, p j y = p j x → p i y = p i x)
    (h : ∀ i, ∃ y ∈ s, p i y = p i x) : x ∈ closure s := by
  choose y hy he using h
  refine mem_closure_of_tendsto (f := y) (b := atTop) (hp.tendsto_nhds_iff.mpr ?_)
    (Eventually.of_forall hy)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop i] with j hij
  exact (hle hij (he j)).symm

/-- Let `X` be a system of discrete spaces over a directed index and let `Y` have the topology
induced by a compatible family of maps `p i : Y → X i`, as for the inverse limit. Then the points
with the same `i`-th projection as `x`, for varying `i`, are a basis of neighbourhoods of `x`. -/
theorem _root_.Topology.IsInducing.hasBasis_nhds_of_forall_map_eq [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] [∀ i, DiscreteTopology (X i)]
    {f : ∀ ⦃i j⦄, i ≤ j → X j → X i} {Y : Type*} [TopologicalSpace Y] {p : ∀ i, Y → X i}
    (hp : IsInducing fun y i ↦ p i y) (hf : ∀ ⦃i j⦄ (h : i ≤ j) (y : Y), f h (p j y) = p i y)
    (x : Y) : (𝓝 x).HasBasis (fun _ : ι ↦ True) fun i ↦ {y | p i y = p i x} := by
  have h : 𝓝 x = ⨅ i, 𝓟 {y | p i y = p i x} := by
    simp only [hp.nhds_eq_comap, nhds_pi, Filter.pi, comap_iInf, nhds_discrete,
      ← principal_singleton, comap_principal, Set.preimage, Function.eval, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
  rw [h]
  refine hasBasis_iInf_principal fun i j ↦ ?_
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  have hle {i : ι} (hik : i ≤ k) : {y | p k y = p k x} ⊆ {y | p i y = p i x} := fun y hy ↦ by
    rw [Set.mem_ofPred_eq] at hy ⊢
    rw [← hf hik y, hy, hf hik x]
  exact ⟨k, hle hik, hle hjk⟩

end TauCeti
