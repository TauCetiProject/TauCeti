/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# Images of shrinking compact sublevels

Let `p : α → B` be a continuous map to a metric space, `b₀ : B`, and suppose that the closed
sublevel `{a | dist (p a) b₀ ≤ ε}` is compact for some `ε > 0`. If a continuous map `f : α → β` to
a T1 space sends the zeros `p⁻¹(b₀)` into a set `s`, then every point `x` outside `s` avoids the
image under `f` of some small sublevel `{a | dist (p a) b₀ ≤ δ}`
(`TauCeti.exists_notMem_image_preimage_closedBall`): on the compact set of points of the
`ε`-sublevel over `x`, which misses `p⁻¹(b₀)`, the distance `dist (p a) b₀` has a positive minimum.
Applied to the radius function of a family of tori over a disc, this keeps the points of a manifold
away from the image of a small neighbourhood of the central fibre, which is what the Hausdorffness
of a regluing needs.
-/

public section

open Set Metric

namespace TauCeti

variable {α β B : Type*} [TopologicalSpace α] [TopologicalSpace β] [MetricSpace B] {b₀ : B}
  {p : α → B} {f : α → β}

/-- If `p` and `f` are continuous, the closed sublevel `{dist (p a) b₀ ≤ ε}`, `ε > 0`, is compact,
and `f` sends the zeros of `p` into `s`, then every `x ∉ s` has some `0 < δ ≤ ε` with
`x ∉ f {dist (p a) b₀ ≤ δ}`. -/
theorem exists_notMem_image_preimage_closedBall [T1Space β] (hp : Continuous p)
    (hf : Continuous f) {s : Set β} (hs : ∀ a, p a = b₀ → f a ∈ s) {ε : ℝ} (hε : 0 < ε)
    (hK : IsCompact (p ⁻¹' closedBall b₀ ε)) {x : β} (hx : x ∉ s) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ x ∉ f '' (p ⁻¹' closedBall b₀ δ) := by
  by_contra! h
  -- On the nonempty compact set of points of the `ε`-sublevel over `x`, `dist (p a) b₀` attains
  -- a minimum, which is positive because `x ∉ s`; the smaller sublevels over `x` cannot go below.
  obtain ⟨a, ha, hax⟩ := h ε hε le_rfl
  obtain ⟨a₀, ⟨-, ha₀x⟩, hmin⟩ := (hK.inter_right (isClosed_singleton.preimage hf)).exists_isMinOn
    ⟨a, ha, hax⟩ (hp.dist continuous_const).continuousOn
  have hpos : 0 < dist (p a₀) b₀ := dist_pos.2 fun h₀ ↦ hx (ha₀x ▸ hs a₀ h₀)
  obtain ⟨a', ha', ha'x⟩ := h (min (dist (p a₀) b₀ / 2) ε) (lt_min (half_pos hpos) hε)
    (min_le_right _ _)
  have hle : dist (p a₀) b₀ ≤ dist (p a') b₀ :=
    hmin ⟨closedBall_subset_closedBall (min_le_right _ _) ha', ha'x⟩
  linarith [mem_closedBall.1 ha', min_le_left (dist (p a₀) b₀ / 2) ε]

end TauCeti
