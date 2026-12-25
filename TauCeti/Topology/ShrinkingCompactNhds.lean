/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.SmallSets
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Shrinking compact neighborhoods

The filter `TauCeti.shrinkingCompactNhds` allows arbitrary shapes of compact
neighborhoods of a point. A homeomorphism takes the filter to the corresponding
filter at the image point.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {E : Type*} [TopologicalSpace E]

/-- Compact neighborhoods of `x` that shrink to `x`, with no restriction on shape. -/
def shrinkingCompactNhds (x : E) : Filter (Set E) :=
  (𝓝 x).smallSets ⊓ 𝓟 {s | IsCompact s ∧ s ∈ 𝓝 x}

theorem eventually_shrinkingCompactNhds {x : E} {p : Set E → Prop} :
    (∀ᶠ s in shrinkingCompactNhds x, p s) ↔
      ∃ U ∈ 𝓝 x, ∀ s ⊆ U, IsCompact s → s ∈ 𝓝 x → p s := by
  simp only [shrinkingCompactNhds, eventually_inf_principal, eventually_smallSets,
    mem_ofPred_eq, and_imp]

instance [LocallyCompactSpace E] (x : E) : NeBot (shrinkingCompactNhds x) := by
  apply forall_mem_nonempty_iff_neBot.mp
  intro S hS
  obtain ⟨U, hu, h⟩ := eventually_shrinkingCompactNhds.mp (Filter.eventually_mem_set.mpr hS)
  obtain ⟨K, hk, hku, hc⟩ := LocallyCompactSpace.local_compact_nhds x U hu
  exact ⟨K, h K hku hc hk⟩

end TauCeti

open TauCeti

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- The images of shrinking compact neighborhoods shrink at the image point. -/
theorem Homeomorph.tendsto_image_shrinkingCompactNhds (e : E ≃ₜ F) (x : E) :
    Tendsto (image e) (shrinkingCompactNhds x) (shrinkingCompactNhds (e x)) := by
  apply tendsto_def.mpr
  intro S hS
  obtain ⟨V, hv, h⟩ := eventually_shrinkingCompactNhds.mp (Filter.eventually_mem_set.mpr hS)
  exact eventually_shrinkingCompactNhds.mpr ⟨e ⁻¹' V, e.continuous.continuousAt hv,
    fun s hs hc hn ↦ h _ (image_subset_iff.mpr hs) (hc.image e.continuous)
      (e.isOpenMap.image_mem_nhds hn)⟩

/-- Taking images under a homeomorphism transports the full filter of compact neighborhoods. -/
@[simp] theorem Homeomorph.map_shrinkingCompactNhds (e : E ≃ₜ F) (x : E) :
    Filter.map (Set.image e) (shrinkingCompactNhds x) = shrinkingCompactNhds (e x) := by
  refine map_eq_of_inverse (Set.image e.symm) ?_ (e.tendsto_image_shrinkingCompactNhds x) ?_
  · funext s
    simp only [Function.comp_apply, image_image, Homeomorph.apply_symm_apply, image_id', id_eq]
  · simpa only [Homeomorph.symm_apply_apply] using
      e.symm.tendsto_image_shrinkingCompactNhds (e x)
