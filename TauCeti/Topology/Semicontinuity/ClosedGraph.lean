/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Closed graphs and upper hemicontinuity

A correspondence `φ : α → Set β` has the graph `{p : α × β | p.2 ∈ φ p.1}`. This file relates
closedness of this graph to upper hemicontinuity of `φ` (Mathlib's `UpperHemicontinuous`, in its
topological form, under which empty values are allowed).

* `TauCeti.upperHemicontinuousAt_of_forall_mem_closure_graph`: a correspondence whose graph is
  closed over the single point `x`, and whose values at the points other than `x` near `x` lie in a
  fixed compact set, is upper hemicontinuous at `x`.
* `TauCeti.upperHemicontinuousAt_of_isClosed_graph`: the same for a correspondence with a closed
  graph.
* `TauCeti.upperHemicontinuous_of_isClosed_graph`: into a compact space, a correspondence with a
  closed graph is upper hemicontinuous.
* `UpperHemicontinuous.isClosed_graph`: into a regular space, an upper hemicontinuous
  correspondence with closed values has a closed graph.
* `TauCeti.isClosed_graph_iff_upperHemicontinuous`: the **closed graph theorem for
  correspondences**. Into a compact regular space, in particular into a compact Hausdorff space,
  a correspondence has a closed graph if and only if it is upper hemicontinuous with closed
  values.

These are the set-valued analogues of Mathlib's `continuous_of_isClosed_graph` and
`continuous_iff_isClosed_graph`. They let a closed-graph hypothesis, which is how the
hypothesis of Kakutani's fixed-point theorem is usually stated, be read as upper
hemicontinuity, which is how Berge's maximum theorem produces it.

Both directions need a hypothesis on `β`. Without compactness a closed graph does not give upper
hemicontinuity: on `ℝ`, the correspondence `φ 0 = {0}`, `φ x = {1 / x}` for `x ≠ 0` has a closed
graph, but no `φ x` with `0 < |x| < 1` lies in the open set `(-1, 1) ⊇ φ 0`. Without regularity
the converse fails: in `ℕ` with the cofinite topology, which is compact and `T1` but not
Hausdorff, the correspondence `1 / n ↦ {n}`, `0 ↦ {0}` on `{0} ∪ {1 / n | n ≥ 1} ⊆ ℝ` is upper
hemicontinuous with finite, hence closed, values, while `(1 / n, n) → (0, 1)` and `1 ∉ φ 0`.

## References

* Kim C. Border, *Introduction to Correspondences*, lecture notes, Caltech, 2016: Proposition 19
  and Corollary 22, stated there for metric spaces, and Example 18.
-/

public section

open Set Filter Topology

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {φ : α → Set β}

namespace TauCeti

/-- A correspondence `φ` whose graph is closed over `x`, in the sense that `y ∈ φ x` for every
`(x, y)` in the closure of the graph, is upper hemicontinuous at `x` when its values at the points
other than `x` near `x` lie in a fixed compact set. The value at `x` itself need not lie in that
set, and no separation axiom is needed. -/
theorem upperHemicontinuousAt_of_forall_mem_closure_graph {K : Set β} {x : α}
    (hφ : ∀ y, (x, y) ∈ closure {p : α × β | p.2 ∈ φ p.1} → y ∈ φ x) (hK : IsCompact K)
    (hφK : ∀ᶠ x' in 𝓝[≠] x, φ x' ⊆ K) : UpperHemicontinuousAt φ x := by
  refine upperHemicontinuousAt_iff_forall_isOpen.2 fun G hG hφG ↦ ?_
  -- The compact set `{x} ×ˢ (K \ G)` misses the closure of the graph, so a product of open sets
  -- around it does.
  obtain ⟨U, V, hU, -, hxU, hKV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    (hK.diff hG) isClosed_closure.isOpen_compl
    fun p ⟨hp, _, hpG⟩ hpφ ↦ hpG (hφG (hφ _ (mem_singleton_iff.1 hp ▸ hpφ)))
  rw [← nhdsNE_sup_pure x, eventually_sup, eventually_pure]
  refine ⟨?_, hφG⟩
  filter_upwards [hφK, nhdsWithin_le_nhds (hU.mem_nhds (hxU rfl))] with x' hx'K hx'U y hy
  by_contra hyG
  exact hUV (mk_mem_prod hx'U (hKV ⟨hx'K hy, hyG⟩)) (subset_closure hy)

/-- A correspondence with a closed graph is upper hemicontinuous at `x` when its values at the
points other than `x` near `x` lie in a fixed compact set. No separation axiom is needed. -/
theorem upperHemicontinuousAt_of_isClosed_graph {K : Set β} {x : α}
    (hφ : IsClosed {p : α × β | p.2 ∈ φ p.1}) (hK : IsCompact K)
    (hφK : ∀ᶠ x' in 𝓝[≠] x, φ x' ⊆ K) : UpperHemicontinuousAt φ x :=
  upperHemicontinuousAt_of_forall_mem_closure_graph (fun y hy ↦ by rwa [hφ.closure_eq] at hy) hK hφK

/-- Into a compact space, a correspondence with a closed graph is upper hemicontinuous. This is the
set-valued analogue of `continuous_of_isClosed_graph`. -/
theorem upperHemicontinuous_of_isClosed_graph [CompactSpace β]
    (hφ : IsClosed {p : α × β | p.2 ∈ φ p.1}) : UpperHemicontinuous φ :=
  fun _ ↦ upperHemicontinuousAt_of_isClosed_graph hφ isCompact_univ
    (.of_forall fun _ ↦ subset_univ _)

end TauCeti

/-- Into a regular space, an upper hemicontinuous correspondence with closed values has a closed
graph. -/
theorem UpperHemicontinuous.isClosed_graph [RegularSpace β] (hφ : UpperHemicontinuous φ)
    (hcl : ∀ x, IsClosed (φ x)) : IsClosed {p : α × β | p.2 ∈ φ p.1} :=
  isClosed_iff_frequently.2 fun p hp ↦
    (upperHemicontinuous_iff.1 hφ p.1).mem_of_tendsto (hcl p.1) continuous_fst.continuousAt hp
      continuous_snd.continuousAt

namespace TauCeti

/-- **Closed graph theorem for correspondences.** Into a compact regular space, in particular
into a compact Hausdorff space, a correspondence has a closed graph if and only if it is upper
hemicontinuous and all its values are closed. This is the set-valued analogue of
`continuous_iff_isClosed_graph`. -/
theorem isClosed_graph_iff_upperHemicontinuous [CompactSpace β] [RegularSpace β] :
    IsClosed {p : α × β | p.2 ∈ φ p.1} ↔ UpperHemicontinuous φ ∧ ∀ x, IsClosed (φ x) :=
  ⟨fun h ↦ ⟨upperHemicontinuous_of_isClosed_graph h, fun x ↦ h.preimage (.prodMk_right x)⟩,
    fun h ↦ h.1.isClosed_graph h.2⟩

end TauCeti
