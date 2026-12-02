/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousOn

/-!
# Local images of graph presentations

When the base sets and heights of two graph presentations agree near a common horizontal
coordinate, the parametrizations have the same image on suitable open neighborhoods.
The base sets themselves may have boundary.
-/

public section

open Filter Set
open scoped Topology

namespace Set

variable {E F A₁ A₂ : Type*} [TopologicalSpace E] [TopologicalSpace A₁] [TopologicalSpace A₂]
  {f₁ : A₁ → E × F} {f₂ : A₂ → E × F}
  {V₁ : Set A₁} {V₂ : Set A₂} {D₁ D₂ : Set E} {u₁ u₂ : E → F}

/-- If two graph presentations agree in base and height near a common horizontal coordinate,
there are open neighborhoods of the marked parameter points with identical images. -/
theorem exists_open_image_eq_of_eventuallyEq_graphOn
    (h₁ : f₁ '' V₁ = graphOn u₁ D₁) (h₂ : f₂ '' V₂ = graphOn u₂ D₂)
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hc₁ : ContinuousOn (fun a ↦ (f₁ a).fst) V₁) (hc₂ : ContinuousOn (fun a ↦ (f₂ a).fst) V₂)
    {a₁ : A₁} {a₂ : A₂} (ha₁ : a₁ ∈ V₁) (ha₂ : a₂ ∈ V₂)
    (hx : (f₁ a₁).fst = (f₂ a₂).fst)
    (hD : ∀ᶠ y in 𝓝 (f₁ a₁).fst, y ∈ D₁ ↔ y ∈ D₂)
    (hu : u₁ =ᶠ[𝓝[D₁] (f₁ a₁).fst] u₂) :
    ∃ W₁ ⊆ V₁, IsOpen W₁ ∧ a₁ ∈ W₁ ∧ ∃ W₂ ⊆ V₂, IsOpen W₂ ∧ a₂ ∈ W₂ ∧ f₁ '' W₁ = f₂ '' W₂ := by
  obtain ⟨O, hO, ho, hxO⟩ := eventually_nhds_iff.mp (hD.and (eventually_nhdsWithin_iff.mp hu))
  refine ⟨V₁ ∩ (fun a ↦ (f₁ a).fst) ⁻¹' O, inter_subset_left, hc₁.isOpen_inter_preimage hV₁ ho,
    ⟨ha₁, hxO⟩, V₂ ∩ (fun a ↦ (f₂ a).fst) ⁻¹' O, inter_subset_left,
    hc₂.isOpen_inter_preimage hV₂ ho, ⟨ha₂, by simpa only [mem_preimage, ← hx] using hxO⟩, ?_⟩
  let P := (Prod.fst : E × F → E) ⁻¹' O
  change f₁ '' (V₁ ∩ f₁ ⁻¹' P) = f₂ '' (V₂ ∩ f₂ ⁻¹' P)
  rw [image_inter_preimage, image_inter_preimage, h₁, h₂, graphOn, graphOn,
    ← image_inter_preimage, ← image_inter_preimage]
  change (fun y ↦ (y, u₁ y)) '' (D₁ ∩ O) =
    (fun y ↦ (y, u₂ y)) '' (D₂ ∩ O)
  have heq : D₁ ∩ O = D₂ ∩ O := by
    ext y
    exact and_congr_left (fun hy ↦ (hO y hy).1)
  rw [← heq]
  exact image_congr (fun y hy ↦ congrArg (fun t ↦ (y, t)) ((hO y hy.2).2 hy.1))

end Set
