/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Regular

/-!
# Continuity of limits along sample filters

The filter `comap p (𝓝 x)` follows samples whose parameters under `p` approach `x`.
A closed neighbourhood of the limit at `x` contains all sample values over some neighbourhood
of `x`. It then contains the limits at nearby points of the domain, where the sample filters
are nontrivial by closure of the parameter range.

## Attribution

The sample filter is motivated by `exists_fricke_remainder_scaled_limit` in
`LowDimensionalTopology/Geometry/Teichmuller/FrickeRemainderScaling.lean` at `32410dd4a6d2`.
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors, released under Apache 2.0.
[Source revision][fricke] and [license][license].

[fricke]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/tree/32410dd4a6d2
[license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d2/LICENSE
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- If the sample values `f` tend to `g x` along `comap p (𝓝 x)` for every `x ∈ s`, then `g`
is continuous on `s`, provided `s ⊆ closure (range p)` and the target is regular. -/
theorem continuousOn_of_tendsto_comap {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace Y] {p : ι → X} {f : ι → Y} {g : X → Y} {s : Set X}
    (hs : s ⊆ closure (range p))
    (hlim : ∀ x ∈ s, Tendsto f (comap p (𝓝 x)) (𝓝 (g x))) : ContinuousOn g s := by
  intro x hx
  refine (closed_nhds_basis (g x)).tendsto_right_iff.2 fun C ⟨hC, hClosed⟩ ↦ ?_
  obtain ⟨U, hU, hUC⟩ := mem_comap.1 ((hlim x hx).eventually hC)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_mem_nhds_iff.2 hU),
    self_mem_nhdsWithin] with y hyU hy
  have : (comap p (𝓝 y)).NeBot :=
    comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 (hs hy))
  exact hClosed.mem_of_tendsto (hlim y hy) (mem_comap.2 ⟨U, hyU, hUC⟩)

end TauCeti
