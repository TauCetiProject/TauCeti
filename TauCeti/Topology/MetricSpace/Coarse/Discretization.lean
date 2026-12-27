/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Linarith

/-!
# Discretizing quasi-geodesics

Sampling a real quasi-geodesic at integer times preserves both constants. Conversely,
extending a discrete quasi-geodesic constantly across each half-open unit interval adds
at most the multiplicative constant to its additive error. Using preimages for the time
domains handles segments, rays and lines uniformly.
-/

public section

namespace Metric

/-- Rounding down changes distances by at most one. For the lower bound it matters that
both rounding errors lie on the same side of zero. -/
theorem quasiIsometricEmbeddingWith_floor :
    QuasiIsometricEmbeddingWith 1 1 (Int.floor : ℝ → ℤ) := by
  refine ⟨coarseLipschitzWith_floor, fun x y ↦ ?_⟩
  rw [inv_one, one_mul, sub_le_iff_le_add, Real.dist_eq, Int.dist_eq, abs_le]
  constructor <;>
    linarith [le_abs_self ((⌊x⌋ : ℝ) - ⌊y⌋), neg_abs_le ((⌊x⌋ : ℝ) - ⌊y⌋),
      Int.floor_le x, Int.lt_floor_add_one x, Int.floor_le y, Int.lt_floor_add_one y]

namespace QuasiIsometricEmbeddingWith

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {L C : ℝ}

/-- Restrict a quasi-isometric embedding to the preimage of a target set, with values
in that set and unchanged constants. -/
theorem restrictPreimage {f : X → Y} (hf : QuasiIsometricEmbeddingWith L C f) (s : Set Y) :
    QuasiIsometricEmbeddingWith L C (fun x : f ⁻¹' s ↦ (⟨f x, x.property⟩ : s)) :=
  ⟨⟨hf.one_le, hf.nonneg, fun x y ↦ hf.dist_le x y⟩, fun x y ↦ hf.le_dist x y⟩

/-- Sampling a quasi-geodesic on its integer times gives a discrete quasi-geodesic
with the same constants. -/
theorem comp_intCast {s : Set ℝ} {γ : s → Z} (hγ : QuasiIsometricEmbeddingWith L C γ) :
    QuasiIsometricEmbeddingWith L C
      (fun n : (Int.cast : ℤ → ℝ) ⁻¹' s ↦ γ ⟨n, n.property⟩) := by
  simpa only [mul_one, mul_zero, zero_add, Function.comp_def] using
    hγ.comp (Real.isometry_intCast.quasiIsometricEmbeddingWith.restrictPreimage s)

/-- Extend a discrete quasi-geodesic by the value at time `n` throughout `[n, n + 1)`.
The extra additive error is at most `L`, including at the ends of finite segments. -/
theorem comp_floor {s : Set ℤ} {γ : s → Z} (hγ : QuasiIsometricEmbeddingWith L C γ) :
    QuasiIsometricEmbeddingWith L (C + L)
      (fun t : (Int.floor : ℝ → ℤ) ⁻¹' s ↦ γ ⟨⌊(t : ℝ)⌋, t.property⟩) := by
  simpa only [mul_one, add_comm L C, Function.comp_def] using
    hγ.comp (quasiIsometricEmbeddingWith_floor.restrictPreimage s)

end QuasiIsometricEmbeddingWith

end Metric
