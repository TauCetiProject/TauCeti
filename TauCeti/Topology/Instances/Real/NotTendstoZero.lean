/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Push

/-!
# Subsequences separated from zero

A real sequence that fails to tend to zero has a subsequence, indexed by a strictly increasing
map, whose terms all lie above some positive threshold or below its negative. Applied to
evaluations of a functional, this gives a subsequence separated from zero on one side.
-/

public section

open Filter Topology

/-- A real sequence that fails to tend to zero has a subsequence bounded away from zero
on one side. -/
theorem TauCeti.exists_strictMono_le_or_le_neg_of_not_tendsto_zero {a : ℕ → ℝ}
    (h : ¬Tendsto a atTop (𝓝 0)) :
    ∃ ε > 0, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∀ k, ε ≤ a (σ k)) ∨ (∀ k, a (σ k) ≤ -ε)) := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  have hfr : ∃ᶠ n in atTop, ε ≤ a n ∨ a n ≤ -ε := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero] at hdist
    exact ⟨n, hn, (le_abs'.1 hdist).symm⟩
  rcases frequently_or_distrib.1 hfr with h | h
  · obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop h
    exact ⟨ε, hε, σ, hσ, Or.inl hσ'⟩
  · obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop h
    exact ⟨ε, hε, σ, hσ, Or.inr hσ'⟩
