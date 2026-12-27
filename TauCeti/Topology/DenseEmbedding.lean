/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.DenseEmbedding

/-!
# Dense inducing maps and preimages of closed sets

Let `i : α → β` be a dense inducing map, for example the map from a uniform space to its
completion, and let `g : β → γ` be continuous. Whether the preimage under `g` of a closed set is a
neighborhood of `i a` can be checked on `α`: it suffices that its preimage under `g ∘ i` is a
neighborhood of `a`. For a linear map `g` and a compact set, this transfers compactness of an
operator to its extension to a completion.

## Main results

* `IsDenseInducing.preimage_mem_nhds_of_isClosed`: if `g ∘ i` maps a neighborhood of `a` into a
  closed set, then `g` maps a neighborhood of `i a` into it.
-/

public section

open Topology

/-- Let `i` be a dense inducing map and `g` a continuous map. If `g ∘ i` maps a neighborhood of `a`
into a closed set, then `g` maps a neighborhood of `i a` into it. -/
theorem IsDenseInducing.preimage_mem_nhds_of_isClosed {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {i : α → β} (hi : IsDenseInducing i) {g : β → γ}
    (hg : Continuous g) {K : Set γ} (hK : IsClosed K) {a : α} (h : (g ∘ i) ⁻¹' K ∈ 𝓝 a) :
    g ⁻¹' K ∈ 𝓝 (i a) :=
  Filter.mem_of_superset (hi.closure_image_mem_nhds h)
    (closure_minimal (Set.image_subset_iff.2 subset_rfl) (hK.preimage hg))
