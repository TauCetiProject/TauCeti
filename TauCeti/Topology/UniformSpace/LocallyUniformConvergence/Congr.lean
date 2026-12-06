/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Locally uniform convergence of families that eventually agree near each point

Mathlib's `TendstoLocallyUniformlyOn.congr` replaces a locally uniformly convergent family `F` by
a family `G` with `F i = G i` on the whole set for every index. Limit arguments often only give
agreement near each point, and only eventually: for instance when `G i` is `F i` precomposed with a
truncation that is the identity beyond a height tending to infinity with `i`. This file shows that
such a family converges to the same limit
(`TendstoLocallyUniformlyOn.congr_eventually_eqOn`).
-/

public section

open Filter Set Topology

/-- Locally uniform convergence passes to a family `G` that, near each point of `s`, eventually
agrees with `F`: if every point of `s` has a neighbourhood within `s` on which `F i = G i` for
all `i` eventually along `p`, then `G` converges locally uniformly to the limit of `F`. -/
theorem TendstoLocallyUniformlyOn.congr_eventually_eqOn {ι α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F G : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α}
    (h : TendstoLocallyUniformlyOn F f p s)
    (hFG : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, ∀ᶠ i in p, EqOn (F i) (G i) t) :
    TendstoLocallyUniformlyOn G f p s := by
  intro u hu x hx
  obtain ⟨t, ht, hF⟩ := h u hu x hx
  obtain ⟨t', ht', hFG'⟩ := hFG x hx
  refine ⟨t ∩ t', inter_mem ht ht', ?_⟩
  filter_upwards [hF, hFG'] with i hi hi' y hy
  rw [← hi' hy.2]
  exact hi y hy.1
