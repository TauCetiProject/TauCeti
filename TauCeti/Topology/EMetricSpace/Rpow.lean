/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Power bounds for extended distances

For nonnegative real exponents, the triangle inequality gives a split upper bound for a power
of the extended distance in terms of powers of the distances from any fixed basepoint.
Lipschitz maps control inverse powers of the distance for nonnegative exponents, and bi-Lipschitz
charts for any real exponent.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X]

/-- **The split bound for a power of the distance.** For a nonnegative exponent `r`, the cost
`edist x y ^ r` is bounded by `K * edist x₀ x ^ r + K * edist x₀ y ^ r` about any basepoint `x₀`,
with the finite constant `K = ENNReal.LpAddConst (ENNReal.ofReal r)⁻¹`. -/
theorem edist_rpow_le_mul_edist_rpow_add_mul_edist_rpow {r : ℝ} (hr : 0 ≤ r) (x₀ x y : X) :
    edist x y ^ r ≤ ENNReal.LpAddConst (ENNReal.ofReal r)⁻¹ * edist x₀ x ^ r +
      ENNReal.LpAddConst (ENNReal.ofReal r)⁻¹ * edist x₀ y ^ r :=
  calc edist x y ^ r ≤ (edist x₀ x + edist x₀ y) ^ r :=
        ENNReal.rpow_le_rpow (edist_triangle_left _ _ _) hr
    _ ≤ ENNReal.LpAddConst (ENNReal.ofReal r)⁻¹ * (edist x₀ x ^ r + edist x₀ y ^ r) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow' _ _ hr
    _ = _ := mul_add _ _ _

end TauCeti

/-- A `K`-Lipschitz map distorts the inverse distance kernel of a nonnegative order `q` by at most
`(max K 1) ^ q`, including on the diagonal. -/
theorem LipschitzOnWith.inv_edist_rpow_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {K : ℝ≥0} {s : Set X} (hf : LipschitzOnWith K f s)
    {q : ℝ} (hq : 0 ≤ q) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    (edist x y ^ q)⁻¹ ≤ (↑(max K 1) : ℝ≥0∞) ^ q * (edist (f x) (f y) ^ q)⁻¹ := by
  have h := ENNReal.rpow_le_rpow ((hf.weaken (le_max_left K 1)) hx hy) hq
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq] at h
  have h₀ : 0 < (↑(max K 1) : ℝ≥0∞) ^ q := ENNReal.rpow_pos_of_nonneg (by positivity) hq
  have ht : (↑(max K 1) : ℝ≥0∞) ^ q ≠ ∞ := by finiteness
  have hiq := ENNReal.inv_le_inv.mpr h
  rw [ENNReal.mul_inv (.inl h₀.ne') (.inl ht)] at hiq
  exact (ENNReal.mul_inv_cancel_left h₀.ne' ht).symm.le.trans (mul_le_mul_right hiq _)

/-- A bi-Lipschitz chart distorts the inverse distance kernel of order `q` by at most
`(max K 1) ^ |q|`, including on the diagonal. -/
theorem OpenPartialHomeomorph.inv_edist_rpow_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (e : OpenPartialHomeomorph X Y) {K : ℝ≥0}
    (he : LipschitzOnWith K e e.source) (hi : LipschitzOnWith K e.symm e.target)
    (q : ℝ) {x y : X} (hx : x ∈ e.source) (hy : y ∈ e.source) :
    (edist x y ^ q)⁻¹ ≤ (↑(max K 1) : ℝ≥0∞) ^ |q| * (edist (e x) (e y) ^ q)⁻¹ := by
  -- Positive kernel exponents use the forward bound, negative ones the inverse bound.
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hq]
    exact he.inv_edist_rpow_le hq hx hy
  · have h := (hi.weaken (le_max_left K 1)) (e.map_source hx) (e.map_source hy)
    rw [e.left_inv hx, e.left_inv hy] at h
    rw [abs_of_nonpos hq, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg,
      ← ENNReal.mul_rpow_of_nonneg _ _ (neg_nonneg.mpr hq)]
    exact ENNReal.rpow_le_rpow h (neg_nonneg.mpr hq)
