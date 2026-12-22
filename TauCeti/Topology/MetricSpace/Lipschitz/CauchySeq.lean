/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Pointwise Cauchy sequences of Lipschitz maps

A sequence of `K`-Lipschitz maps that is Cauchy at every point of a dense set is Cauchy at every
point.
-/

public section

namespace TauCeti

/-- A sequence of maps with a common Lipschitz constant that is pointwise Cauchy on a dense set is
pointwise Cauchy. -/
theorem cauchySeq_apply_of_dense_of_lipschitzWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : NNReal} {f : ℕ → X → Y} (hf : ∀ n, LipschitzWith K (f n)) {S : Set X}
    (hS : Dense S) (h : ∀ a ∈ S, CauchySeq fun n => f n a) (x : X) : CauchySeq fun n => f n x := by
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨a, ha, hxa⟩ := hS.exists_dist_lt x (ε := ε / (3 * (K + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp (h a ha) (ε / 3) (by positivity)
  have hc (m : ℕ) : dist (f m x) (f m a) ≤ ε / 3 := by
    refine ((hf m).dist_le_mul x a).trans ?_
    rw [lt_div_iff₀ (by positivity)] at hxa
    nlinarith [dist_nonneg (x := x) (y := a)]
  refine ⟨N, fun n hn => ?_⟩
  linarith [dist_triangle4 (f n x) (f n a) (f N a) (f N x), hc n, hc N, hN n hn,
    dist_comm (f N x) (f N a)]

end TauCeti
