/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Metric exhaustions of open sets

In pseudometric spaces, nested exhaustions `D` of `s` and `C` of `Ω` with each stage in the
interior of the next yield open balls around any `(x₀, y₀) ∈ s ×ˢ Ω` inside a common stage
interior `interior (D (m + 1)) ×ˢ interior (C (m + 1))`
(`TauCeti.exists_ball_subset_interior_exhaustion_pair`).
-/

public section

open Metric Set

namespace TauCeti

/-- Given nested exhaustions `D` of `s` and `C` of `Ω` in pseudometric spaces with
`D j ⊆ interior (D (j + 1))` and `C j ⊆ interior (C (j + 1))`, every `(x₀, y₀) ∈ s ×ˢ Ω`
admits positive radii `ρ, R` and a common index `m` such that
`ball x₀ ρ ⊆ interior (D (m + 1))` and `ball y₀ R ⊆ interior (C (m + 1))`. -/
theorem exists_ball_subset_interior_exhaustion_pair {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {s : Set X} {Ω : Set Y} {D : ℕ → Set X} {C : ℕ → Set Y}
    (hD_step : ∀ j, D j ⊆ interior (D (j + 1))) (hD_uni : ⋃ j, D j = s)
    (hC_step : ∀ j, C j ⊆ interior (C (j + 1))) (hC_uni : ⋃ j, C j = Ω)
    {x₀ : X} (hx₀ : x₀ ∈ s) {y₀ : Y} (hy₀ : y₀ ∈ Ω) :
    ∃ (m : ℕ) (ρ R : ℝ), 0 < ρ ∧ 0 < R ∧
      ball x₀ ρ ⊆ interior (D (m + 1)) ∧ ball y₀ R ⊆ interior (C (m + 1)) := by
  obtain ⟨m, hx', hy'⟩ :=
    exists_mem_interior_exhaustion_pair hD_step hD_uni hC_step hC_uni hx₀ hy₀
  obtain ⟨ρ, hρ, hball_x⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx'
  obtain ⟨R, hR, hball_y⟩ := Metric.isOpen_iff.1 isOpen_interior y₀ hy'
  exact ⟨m, ρ, R, hρ, hR, hball_x, hball_y⟩

end TauCeti
