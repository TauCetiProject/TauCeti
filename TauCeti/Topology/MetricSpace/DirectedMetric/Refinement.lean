/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Basic
import TauCeti.Algebra.Order.BigOperators.Fin

/-!
# Refining directed path partitions

Under the reverse triangle inequality, retaining all old nodes and adding new ones
decreases the partition sum weakly. Along any family of partitions eventually
containing each time, the sums therefore converge to the directed path length.
This includes infinite lengths and requires no continuity of the path.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {X : Type*} {e : X × ℝ → X × ℝ → EReal}

/-- The sum along a finer partition is bounded by the sum along a coarser one
with the same endpoints. Only the reverse triangle inequality is required. -/
theorem directedPathSum_le_of_range_subset (h : ∀ x y z, e x y + e y z ≤ e x z)
    (γ : ℝ → X) {m n : ℕ} {σ : Fin (m + 2) → ℝ} {τ : Fin (n + 2) → ℝ}
    (hσ : StrictMono σ) (hτ : StrictMono τ) (h₀ : σ 0 = τ 0)
    (hl : σ (Fin.last (m + 1)) = τ (Fin.last (n + 1))) (hr : range τ ⊆ range σ) :
    ∑ i : Fin (m + 1), e (γ (σ i.castSucc), σ i.castSucc) (γ (σ i.succ), σ i.succ) ≤
      ∑ j : Fin (n + 1), e (γ (τ j.castSucc), τ j.castSucc) (γ (τ j.succ), τ j.succ) :=
  Fin.sum_le_sum_of_range_subset_of_reverse_triangle h (fun r ↦ (γ r, r)) hσ hτ h₀ hl hr

/-- Partition sums converge to the directed path length if every time in the
interval eventually belongs to the partition. The partitions need not be nested. -/
theorem tendsto_sum_directedPathLength (h : ∀ x y z, e x y + e y z ≤ e x z)
    (γ : ℝ → X) {s t : ℝ} {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {σ : (i : ι) → Fin (n i + 2) → ℝ} (hm : ∀ᶠ i in l, StrictMono (σ i))
    (hs : ∀ᶠ i in l, σ i 0 = s) (ht : ∀ᶠ i in l, σ i (Fin.last (n i + 1)) = t)
    (hr : ∀ r ∈ Icc s t, ∀ᶠ i in l, r ∈ range (σ i)) :
    Tendsto (fun i ↦ ∑ j : Fin (n i + 1),
      e (γ (σ i j.castSucc), σ i j.castSucc) (γ (σ i j.succ), σ i j.succ))
      l (𝓝 (directedPathLength e γ s t)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hm, hs, ht] with i hi h₀ hl
    exact ha.trans_le (directedPathLength_le_sum hi h₀ hl)
  intro b hb
  have H := mt le_directedPathLength_iff.mpr (not_le.mpr hb)
  push Not at H
  obtain ⟨m, τ, hτ, h₀, hl, hlt⟩ := H
  have hall : ∀ᶠ i in l, ∀ j, τ j ∈ range (σ i) :=
    eventually_all.mpr fun j ↦ hr _ ⟨h₀.ge.trans (hτ.monotone (Fin.zero_le j)),
      (hτ.monotone (Fin.le_last j)).trans hl.le⟩
  filter_upwards [hall, hm, hs, ht] with i hi hmi hsi hti
  exact (directedPathSum_le_of_range_subset h γ hmi hτ (hsi.trans h₀.symm)
    (hti.trans hl.symm) (range_subset_iff.mpr hi)).trans_lt hlt

end TauCeti
