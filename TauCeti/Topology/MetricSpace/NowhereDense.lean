/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Uniform holes of nowhere dense sets

Every ball contains a ball missing a given nowhere dense set `s`. If `s` is totally bounded, the
radius of the second ball can be chosen to depend only on the radius of the first, and not on its
centre (`TotallyBounded.exists_pos_forall_exists_ball_subset_ball_diff`). In particular this
applies to a compact set with empty interior in a metric space.

Applied to rescaled copies of a fixed set, this gives holes of size comparable to the scale, which
is the porosity needed to show with Lebesgue's density theorem that a set is null.
-/

public section

open Metric Set Topology

/-- **A totally bounded nowhere dense set has uniform holes.** If `s` is totally bounded and nowhere
dense, then for every `ε > 0` there is `δ > 0` such that every ball of radius `ε` contains a ball of
radius `δ` that misses `s`. -/
theorem TotallyBounded.exists_pos_forall_exists_ball_subset_ball_diff {X : Type*}
    [PseudoMetricSpace X] {s : Set X} (hs : TotallyBounded s) (hs₀ : IsNowhereDense s) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ x, ∃ y, ball y δ ⊆ ball x ε \ s := by
  -- Around every point there is some hole, of a radius depending on the point.
  have h (x : X) : ∃ y, ∃ r > 0, ball y r ⊆ ball x (ε / 2) \ s := by
    obtain ⟨y, hyx, hys⟩ : (ball x (ε / 2) ∩ (_root_.closure s)ᶜ).Nonempty :=
      (interior_eq_empty_iff_dense_compl.1 hs₀).inter_open_nonempty _ isOpen_ball
        ⟨x, mem_ball_self (half_pos hε)⟩
    obtain ⟨r, hr, hy⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter isClosed_closure.isOpen_compl) y
      ⟨hyx, hys⟩
    exact ⟨y, r, hr, hy.trans fun z hz ↦ ⟨hz.1, fun h ↦ hz.2 (subset_closure h)⟩⟩
  choose y r hr hy using h
  -- Finitely many of them serve all the balls whose centre is close to `s`.
  obtain ⟨t, ht, hst⟩ := Metric.totallyBounded_iff.1 hs (ε / 4) (by positivity)
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ x ∈ t, δ ≤ r x := by
    have := (Filter.eventually_all_finite ht).2 fun x _ ↦ Ioc_mem_nhdsGT (hr x)
    obtain ⟨δ, h, hδ⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, fun x hx ↦ (h x hx).2⟩
  refine ⟨min δ (ε / 4), by positivity, fun x ↦ ?_⟩
  by_cases hx : Disjoint (ball x (ε / 4)) s
  · exact ⟨x, subset_sdiff.2 ⟨ball_subset_ball ((min_le_right _ _).trans (by linarith)),
      hx.mono_left (ball_subset_ball (min_le_right _ _))⟩⟩
  · obtain ⟨z, hzx, hzs⟩ := not_disjoint_iff.1 hx
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 (hst hzs)
    refine ⟨y a, (ball_subset_ball ((min_le_left _ _).trans (hδt a ha))).trans
      ((hy a).trans (sdiff_subset_sdiff_left (ball_subset_ball' ?_)))⟩
    have := dist_triangle_left a x z
    rw [mem_ball] at hzx hza
    linarith
