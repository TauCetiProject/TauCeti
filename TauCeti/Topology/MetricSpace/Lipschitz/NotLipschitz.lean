/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Maps that are not Lipschitz near a point

If a map between pseudometric spaces is Lipschitz on no neighbourhood of a point, there are pairs of
points converging to it whose images are much further apart than they are
(`TauCeti.exists_seq_tendsto_lt_dist_of_forall_not_lipschitzOnWith`). Arguments by contradiction for
a Lipschitz bound, such as blow-up arguments, start from such pairs.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- If `f` is Lipschitz on no neighbourhood of `x₀`, there are pairs of points `x n`, `x' n` in any
given neighbourhood of `x₀`, both converging to `x₀`, whose images are more than `n` times as far
apart as they are. -/
theorem exists_seq_tendsto_lt_dist_of_forall_not_lipschitzOnWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {x₀ : X} (hf : ∀ K, ∀ t ∈ 𝓝 x₀, ¬LipschitzOnWith K f t)
    {s : Set X} (hs : s ∈ 𝓝 x₀) :
    ∃ x x' : ℕ → X, (∀ n, x n ∈ s) ∧ (∀ n, x' n ∈ s) ∧ Tendsto x atTop (𝓝 x₀) ∧
      Tendsto x' atTop (𝓝 x₀) ∧ ∀ n : ℕ, n * dist (x n) (x' n) < dist (f (x n)) (f (x' n)) := by
  have key (n : ℕ) : ∃ x ∈ s ∩ Metric.ball x₀ (1 / (n + 1)),
      ∃ x' ∈ s ∩ Metric.ball x₀ (1 / (n + 1)), n * dist x x' < dist (f x) (f x') := by
    have h := hf n _ (inter_mem hs (Metric.ball_mem_nhds x₀ (Nat.one_div_pos_of_nat (n := n))))
    rw [lipschitzOnWith_iff_dist_le_mul] at h
    push Not at h
    simpa only [NNReal.coe_natCast] using h
  choose x hx x' hx' hlt using key
  have hlim {u : ℕ → X} (hu : ∀ n : ℕ, u n ∈ s ∩ Metric.ball x₀ (1 / (n + 1))) :
      Tendsto u atTop (𝓝 x₀) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hu n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ⟨x, x', fun n ↦ (hx n).1, fun n ↦ (hx' n).1, hlim hx, hlim hx', hlt⟩

end TauCeti
