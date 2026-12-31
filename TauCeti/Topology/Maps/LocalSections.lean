/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Maps.Basic

/-!
# Open maps from continuous local sections

A map is open if it has a continuous local section through every point of its domain.
The section identity is needed only near the image point; neither global sections nor
continuity of the original map is required. This applies in particular to the source map
of a groupoid with local bisections.

A surjective map with a continuous local section near a point also has a global section which is
continuous at that point: extend the local section by an arbitrary right inverse.
-/

public section

open Filter Topology

namespace IsOpenMap

/-- A map with a continuous local section through every domain point is open.
The local section may be extended arbitrarily outside its neighborhood of definition. -/
theorem of_local_sections {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y}
    (h : ∀ x, ∃ σ : Y → X, ContinuousAt σ (f x) ∧ σ (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (σ y) = y)) : IsOpenMap f := by
  apply of_nhds_le
  intro x
  obtain ⟨σ, hσ, hx, hsec⟩ := h x
  have hmap : map f (map σ (𝓝 (f x))) = 𝓝 (f x) := by
    calc
      _ = map id (𝓝 (f x)) := by rw [map_map]; exact map_congr hsec
      _ = _ := map_id
  rw [ContinuousAt, hx] at hσ
  rw [← hmap]
  exact map_mono hσ

end IsOpenMap

namespace Function.Surjective

/-- A surjective map with a continuous local section on an open neighbourhood of `y` has a
global section which is continuous at `y`. -/
theorem exists_rightInverse_continuousAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Surjective f) {y : Y}
    (h : ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : Y → X, ContinuousOn s U ∧ ∀ z ∈ U, f (s z) = z) :
    ∃ s : Y → X, (∀ z, f (s z) = z) ∧ ContinuousAt s y := by
  classical
  obtain ⟨U, hU, hyU, s, hs, hfs⟩ := h
  refine ⟨U.piecewise s (surjInv hf), fun z ↦ ?_, ?_⟩
  · by_cases hz : z ∈ U
    · rw [Set.piecewise_eq_of_mem _ _ _ hz, hfs z hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz, surjInv_eq hf]
  · refine (hs.continuousAt (hU.mem_nhds hyU)).congr ?_
    filter_upwards [hU.mem_nhds hyU] with z hz using (Set.piecewise_eq_of_mem _ _ _ hz).symm

end Function.Surjective
