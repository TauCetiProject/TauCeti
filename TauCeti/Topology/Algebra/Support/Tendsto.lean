/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Topological support of a pointwise limit

## Main results

* `TauCeti.tsupport_subset_of_tendsto`: a pointwise limit of functions vanishing off a closed set
  has topological support in that set.
-/

public section

open Filter Topology

namespace TauCeti

/-- A pointwise limit of functions that vanish off a closed set `s` has topological support in `s`.
-/
theorem tsupport_subset_of_tendsto {ι X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [T2Space M] [Zero M] {l : Filter ι} [l.NeBot] {s : Set X} (hs : IsClosed s) {f : ι → X → M}
    {g : X → M} (hf : ∀ i, ∀ x ∉ s, f i x = 0) (hg : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    tsupport g ⊆ s :=
  closure_minimal (fun x hx ↦ by_contra fun hxs ↦ hx (tendsto_nhds_unique (hg x)
    (tendsto_const_nhds.congr fun i ↦ (hf i x hxs).symm))) hs

end TauCeti
