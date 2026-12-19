/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Coincidence with one of finitely many maps on a closure

Mathlib's `Set.EqOn.of_subset_closure` says that two maps into a Hausdorff space, continuous on `t`,
which agree on a subset `s` of `t` dense in `t`, agree on `t`. This file proves the version for a
finite family: if at every point `x` of `s` the map `f` takes the value of one of finitely many
maps `g i`, the index depending on `x`, then the same holds at every point of `t`
(`TauCeti.exists_eq_of_subset_closure`). The locus where `f` agrees with some `g i` is a finite
union of closed sets, hence closed.

For instance, a continuous selection given at the points of a dense set by one of finitely many
integer matrices is given by one of them at every point, so it sends lattice points to lattice
points.
-/

public section

open Filter Topology

namespace TauCeti

/-- **Coincidence with one of finitely many maps passes to the closure.** Let `f` and finitely many
maps `g i` into a Hausdorff space be continuous on `t`, and let `s ⊆ t ⊆ closure s`. If at every
point of `s` the map `f` agrees with some `g i`, then so it does at every point of `t`. -/
theorem exists_eq_of_subset_closure {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Finite ι] {s t : Set X} {f : X → Y} {g : ι → X → Y}
    (h : ∀ x ∈ s, ∃ i, f x = g i x) (hf : ContinuousOn f t) (hg : ∀ i, ContinuousOn (g i) t)
    (hst : s ⊆ t) (hts : t ⊆ closure s) {x : X} (hx : x ∈ t) : ∃ i, f x = g i x := by
  by_contra! hne
  have : (𝓝[s] x).NeBot := mem_closure_iff_clusterPt.mp (hts hx)
  -- Near `x` within `s`, the map `f` differs from every `g i`, by continuity at `x`.
  have hev : ∀ᶠ y in 𝓝[s] x, ∀ i, f y ≠ g i y := eventually_all.2 fun i ↦
    (((hf x hx).mono_left (nhdsWithin_mono _ hst)).prodMk_nhds
      ((hg i x hx).mono_left (nhdsWithin_mono _ hst))).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hne i))
  obtain ⟨y, hy, hys⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨i, hi⟩ := h y hys
  exact hy i hi

end TauCeti
