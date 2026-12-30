/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UrysohnsLemma

/-!
# Urysohn functions constant near the two closed sets

Urysohn's lemma (`exists_continuous_zero_one_of_isClosed`) gives, for disjoint closed sets `s` and
`t` of a normal space, a continuous function `X → [0, 1]` equal to `0` on `s` and to `1` on `t`.
Clamping `3 f - 1` to `[0, 1]` makes it constant on a neighbourhood of each point of `s` and of `t`
(`TauCeti.exists_continuous_eventually_zero_one_of_isClosed`). Such cutoffs are needed when a
construction must leave a map unchanged near a closed set, not only on it.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **Urysohn's lemma with neighbourhoods.** In a normal space, two disjoint closed sets `s` and `t`
carry a continuous function `f : X → [0, 1]` which is `0` near every point of `s` and `1` near every
point of `t`. -/
theorem exists_continuous_eventually_zero_one_of_isClosed {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {s t : Set X} (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ f : C(X, ℝ), (∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y = 0) ∧ (∀ x ∈ t, ∀ᶠ y in 𝓝 x, f y = 1) ∧
      ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨u, hu₀, hu₁, -⟩ := exists_continuous_zero_one_of_isClosed hs ht hd
  refine ⟨⟨fun y ↦ max 0 (min 1 (3 * u y - 1)), by fun_prop⟩, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun y ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  · have : ∀ᶠ y in 𝓝 x, u y < 1 / 3 :=
      u.continuous.continuousAt.eventually_lt_const (by rw [hu₀ hx]; norm_num)
    filter_upwards [this] with y hy
    simp only [ContinuousMap.coe_mk]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  · have : ∀ᶠ y in 𝓝 x, 2 / 3 < u y :=
      u.continuous.continuousAt.eventually_const_lt (by rw [hu₁ hx]; norm_num)
    filter_upwards [this] with y hy
    simp only [ContinuousMap.coe_mk]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]

end TauCeti
