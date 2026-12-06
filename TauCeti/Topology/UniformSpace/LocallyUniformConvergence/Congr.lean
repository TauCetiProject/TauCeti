/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Locally uniform convergence of sequences that eventually agree locally

Locally uniform convergence on `s` is a condition near each point of `s`, so it passes to a family
`G` which, near every point `x` of `s`, eventually agrees with the given family `F`: on the
product filter `p ×ˢ 𝓝[s] x` of the index filter and the neighbourhoods of `x` within `s`
(`TendstoLocallyUniformlyOn.congr_eventually`). The families need not agree at any single index
on the whole of `s`, as for the translates `uₙ(· + Rₙ)` of maps `uₙ` modified far out, with
`Rₙ → ∞`, whose germs at a given point eventually agree. Mathlib's
`TendstoLocallyUniformlyOn.congr` asks for agreement on `s` at every index.
-/

public section

open Filter Topology

/-- **Locally uniform convergence passes to a family that eventually agrees near every point.**
If `F` converges to `f` locally uniformly on `s` along `p`, and near every point `x ∈ s` the family
`G` eventually agrees with `F`, on the product filter `p ×ˢ 𝓝[s] x`, then `G` converges to `f`
locally uniformly on `s` along `p`. -/
theorem TendstoLocallyUniformlyOn.congr_eventually {ι α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F G : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α}
    (hF : TendstoLocallyUniformlyOn F f p s)
    (hFG : ∀ x ∈ s, ∀ᶠ q : ι × α in p ×ˢ 𝓝[s] x, F q.1 q.2 = G q.1 q.2) :
    TendstoLocallyUniformlyOn G f p s :=
  tendstoLocallyUniformlyOn_iff_filter.2 fun x hx ↦
    ((tendstoLocallyUniformlyOn_iff_filter.1 hF) x hx).congr (hFG x hx)
