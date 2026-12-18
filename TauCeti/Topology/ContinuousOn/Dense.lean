/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Extending local identities from locally dense sets

Two maps into a Hausdorff space that agree near a point `x` within a set `s` whose closure is a
neighbourhood of `x`, and that are continuous within `s` at every point near `x`, agree on a full
neighbourhood of `x`. This is a germ-level analogue of `Set.EqOn.of_subset_closure`. For
example, it extends identities across a coordinate hyperplane whose complement is dense.

Similarly, maps continuous on an open set `U` that agree on `U ∩ interior Δ` agree on `U ∩ Δ`
whenever `Δ` lies in the closure of its interior (`Set.EqOn.of_eqOn_inter_interior`), for example
when `Δ` is a convex set with nonempty interior.
-/

public section

open Topology

/-- Maps into a Hausdorff space that agree near `x` within a set `s` whose closure is a
neighbourhood of `x`, and that are continuous within `s` at every point near `x`, agree on a full
neighbourhood of `x`. -/
theorem Filter.EventuallyEq.eventuallyEq_nhds_of_closure_mem_nhds {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {s : Set X} {x : X} {f g : X → Y}
    (hfg : f =ᶠ[𝓝[s] x] g) (hs : closure s ∈ 𝓝 x)
    (hf : ∀ᶠ z in 𝓝 x, ContinuousWithinAt f s z) (hg : ∀ᶠ z in 𝓝 x, ContinuousWithinAt g s z) :
    f =ᶠ[𝓝 x] g := by
  filter_upwards [hs, hf, hg, (eventually_nhdsWithin_iff.mp hfg).eventually_nhds]
    with z hzs hfz hgz hz
  have := mem_closure_iff_nhdsWithin_neBot.mp hzs
  exact tendsto_nhds_unique_of_eventuallyEq hfz hgz (eventually_nhdsWithin_iff.mpr hz)

/-- Let `Δ` lie in the closure of its interior. Maps into a Hausdorff space that are continuous on
an open set `U` and agree on `U ∩ interior Δ` agree on `U ∩ Δ`. -/
theorem Set.EqOn.of_eqOn_inter_interior {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {U Δ : Set X} {f g : X → Y} (hU : IsOpen U) (hΔ : Δ ⊆ closure (interior Δ))
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (h : Set.EqOn f g (U ∩ interior Δ)) :
    Set.EqOn f g (U ∩ Δ) :=
  h.of_subset_closure (hf.mono Set.inter_subset_left) (hg.mono Set.inter_subset_left)
    (Set.inter_subset_inter_right _ interior_subset) fun _ hx ↦ hU.inter_closure ⟨hx.1, hΔ hx.2⟩
