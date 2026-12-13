/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs

/-!
# Images of shrinking sublevels under a map injective on a sublevel

Let `p : α → B` be a map to a metric space, `b₀ : B`, and let `f : α → β` be injective on the
closed sublevel `{a | dist (p a) b₀ ≤ ε}` for some `ε > 0`. The images under `f` of the smaller
sublevels `{a | dist (p a) b₀ ≤ δ}` then shrink to the image of the zero level `p⁻¹(b₀)`: a point
lying in all of them is `f a` for a single `a` with `p a = b₀`. Hence, if `f` sends `p⁻¹(b₀)` into
a set `s`, every point outside `s` avoids the image of some small sublevel
(`TauCeti.exists_notMem_image_preimage_closedBall`). Applied to the radius function of a
family of tori over a disc, this keeps the points of a manifold away from the image of a small
neighbourhood of the central fibre, which is what the Hausdorffness of a regluing needs.
-/

public section

open Set Metric

namespace TauCeti

variable {α β B : Type*} [MetricSpace B] {b₀ : B} {p : α → B} {f : α → β}

/-- If `f` is injective on the closed sublevel `{dist (p a) b₀ ≤ ε}`, `ε > 0`, and sends the
zeros of `p` into `s`, then every `x ∉ s` has some `0 < δ ≤ ε` with
`x ∉ f {dist (p a) b₀ ≤ δ}`. -/
theorem exists_notMem_image_preimage_closedBall {s : Set β} (hs : ∀ a, p a = b₀ → f a ∈ s)
    {ε : ℝ} (hε : 0 < ε) (hf : InjOn f (p ⁻¹' closedBall b₀ ε)) {x : β} (hx : x ∉ s) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ x ∉ f '' (p ⁻¹' closedBall b₀ δ) := by
  by_contra! h
  -- `x = f a₀` with `a₀` in the `ε`-sublevel; injectivity puts `a₀` in every smaller sublevel.
  obtain ⟨a₀, ha₀, rfl⟩ := h ε hε le_rfl
  refine hx (hs a₀ (dist_le_zero.1 (le_of_forall_pos_le_add fun δ hδ ↦ ?_)))
  obtain ⟨a, ha, hax⟩ := h (min δ ε) (lt_min hδ hε) (min_le_right _ _)
  have haε : a ∈ p ⁻¹' closedBall b₀ ε :=
    closedBall_subset_closedBall (min_le_right _ _) ha
  rw [← hf haε ha₀ hax, zero_add]
  exact (mem_closedBall.1 ha).trans (min_le_left _ _)

end TauCeti
