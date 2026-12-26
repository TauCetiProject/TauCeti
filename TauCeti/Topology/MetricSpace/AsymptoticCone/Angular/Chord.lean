/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Angular.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Arc and chord comparison on the cone unit slice

The angle is twice the arcsine of half the chord. The chord is bounded by the
angle, and on short chords the ratio of angle to chord tends to one.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X} {hc : RayComparison p}

/-- The angle between two unit directions is twice the arcsine of half their chord distance. -/
theorem asymptoticConeUnitAngle_eq_two_mul_arcsin (x y : AsymptoticConeUnitSlice p hc) :
    asymptoticConeUnitAngle x y = 2 * Real.arcsin (dist x y / 2) := by
  have h0 : -(1 : ℝ) ≤ dist x y / 2 := by linarith [dist_nonneg (x := x) (y := y)]
  have h1 : dist x y / 2 ≤ 1 := by linarith [asymptoticConeUnitSlice_dist_le_two x y]
  have hcos : Real.cos (2 * Real.arcsin (dist x y / 2)) = 1 - dist x y ^ 2 / 2 := by
    rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (Real.arcsin (dist x y / 2)),
      Real.sin_arcsin h0 h1]
    ring
  apply Real.injOn_cos ⟨asymptoticConeUnitAngle_nonneg x y, asymptoticConeUnitAngle_le_pi x y⟩
  · exact ⟨mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (by positivity)),
      by linarith [Real.arcsin_le_pi_div_two (dist x y / 2)]⟩
  · exact (cos_asymptoticConeUnitAngle x y).trans hcos.symm

/-- The angle between two directions bounds their chord distance. -/
theorem dist_le_asymptoticConeUnitAngle (x y : AsymptoticConeUnitSlice p hc) :
    dist x y ≤ asymptoticConeUnitAngle x y := by
  have hlo : -1 ≤ dist x y / 2 := by linarith only [dist_nonneg (x := x) (y := y)]
  have hhi : dist x y / 2 ≤ 1 := by linarith only [asymptoticConeUnitSlice_dist_le_two x y]
  have hs := Real.sin_le (Real.arcsin_nonneg.mpr (div_nonneg (dist_nonneg (x := x) (y := y))
    zero_le_two))
  rw [Real.sin_arcsin hlo hhi] at hs
  rw [asymptoticConeUnitAngle_eq_two_mul_arcsin]
  linarith only [hs]

/-- Any factor greater than one bounds the angle by that factor times the chord for short chords. -/
theorem exists_pos_asymptoticConeUnitAngle_le_mul_dist {c : ℝ} (hc1 : 1 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : AsymptoticConeUnitSlice p hc,
      dist x y < δ → asymptoticConeUnitAngle x y ≤ c * dist x y := by
  let f := fun s : ℝ ↦ 2 * Real.arcsin (s / 2)
  have hd : HasDerivAt f 1 0 := by
    have h0 : HasDerivAt Real.arcsin 1 (0 / 2) := by
      simpa only [zero_pow two_ne_zero, sub_zero, Real.sqrt_one, div_one, zero_div] using
        Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    have hcomp := (h0.comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)).const_mul 2
    convert hcomp using 1 <;> norm_num [f, Function.comp_def]
  have hlim : Tendsto (fun s : ℝ ↦ f s / s) (𝓝[>] 0) (𝓝 1) := by
    have hf0 : f 0 = 0 := by simp only [f, zero_div, Real.arcsin_zero, mul_zero]
    have hquot : (fun s : ℝ ↦ s⁻¹ • (f (0 + s) - f 0)) = fun s ↦ f s / s := by
      funext s
      rw [zero_add, hf0, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
    simpa only [hquot] using hd.tendsto_slope_zero_right
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp
    (hlim.eventually (gt_mem_nhds hc1))
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  by_cases heq : x = y
  · subst y
    simp
  have hpos := dist_pos.mpr heq
  have hh := hsub ⟨hpos, hxy⟩
  rw [asymptoticConeUnitAngle_eq_two_mul_arcsin]
  exact ((div_lt_iff₀ hpos).mp hh).le

/-- Every unit direction has an open neighborhood on which the angle between any two directions
is bounded by a prescribed factor greater than one times their chord distance. -/
theorem exists_open_ofReal_asymptoticConeUnitAngle_le_mul_edist {c : ℝ} (hc₁ : 1 < c)
    (z : AsymptoticConeUnitSlice p hc) :
    ∃ W, IsOpen W ∧ z ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W,
      ENNReal.ofReal (asymptoticConeUnitAngle a b) ≤ ENNReal.ofReal c * edist a b := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_asymptoticConeUnitAngle_le_mul_dist (hc := hc) hc₁
  refine ⟨Metric.ball z (δ / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hδ),
    fun a ha b hb ↦ ?_⟩
  have hab := (dist_triangle_right a b z).trans_lt
    (by linarith [Metric.mem_ball.mp ha, Metric.mem_ball.mp hb])
  rw [edist_dist, ← ENNReal.ofReal_mul (zero_le_one.trans hc₁.le)]
  exact ENNReal.ofReal_le_ofReal (hsmall a b hab)

end TauCeti
