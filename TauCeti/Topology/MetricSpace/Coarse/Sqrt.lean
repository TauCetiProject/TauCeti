/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Topology.MetricSpace.Coarse.Embedding
import Mathlib.Topology.Bornology.Real
import TauCeti.Analysis.Real.Sqrt

/-!
# Square root and coarse embeddings

The square root on the nonnegative half-line separates two ways of reflecting boundedness.
Every bounded set has bounded preimage, but no single bound works for the diameters of
preimages of all unit intervals.
-/

public section

namespace NNReal

open scoped NNReal

/-- The square root sends pairs at distance at most `R` to pairs at distance at most `√R`. -/
theorem bornologous_sqrt : Metric.Bornologous sqrt := by
  rw [Metric.bornologous_iff]
  refine fun R => ⟨Real.sqrt R, fun x y h => ?_⟩
  rw [dist_eq, Real.coe_sqrt, Real.coe_sqrt]
  exact (Real.abs_sqrt_sub_sqrt_le x y).trans (Real.sqrt_le_sqrt h)

/-- The preimage of a bounded set under the square root is bounded by the square of
any upper bound for the set. -/
theorem isBounded_preimage_sqrt {s : Set ℝ≥0} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (sqrt ⁻¹' s) := by
  obtain ⟨b, hb⟩ := hs.bddAbove
  exact (OrderBot.bddBelow _).isBounded ⟨b ^ 2, fun _ hx => sqrt_le_iff_le_sq.mp (hb hx)⟩

/-- Consecutive squares have square roots one unit apart, yet their own separation
is unbounded. Thus the square root fails to be a coarse embedding. -/
theorem not_isCoarseEmbedding_sqrt : ¬ Metric.IsCoarseEmbedding sqrt := by
  intro h
  obtain ⟨R, hR⟩ := h.exists_dist_le 1
  let k := R.toNNReal
  have hk := hR ((k + 1) ^ 2) (k ^ 2) (by simp [dist_eq])
  simp only [dist_eq, coe_pow] at hk
  push_cast at hk
  have hle : R ≤ (k : ℝ) := Real.le_coe_toNNReal R
  have hzero : (0 : ℝ) ≤ k := k.val_nonneg
  linarith only [hzero, hle, (abs_le.mp hk).2]

end NNReal
