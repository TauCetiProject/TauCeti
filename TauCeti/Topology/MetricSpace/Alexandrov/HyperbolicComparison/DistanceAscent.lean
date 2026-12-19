/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.Alexandrov.HyperbolicComparison.DistanceChord
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Local ascent of distance from an obtuse comparison angle

Hyperbolic distance-chord comparison supplies ascending points arbitrarily
near the initial point of a minimizing segment. The proof differentiates
only the explicit hyperbolic model chord, not the metric distance function.

This is the metric local-ascent implication used in Petrunin (2009),
Section 3.4, author manuscript p. 6.
-/

open Set Filter SignType Topology

public noncomputable section

namespace TauCeti

private theorem eventually_cosh_chord_gt {a l d c : ℝ} (hl : 0 < l)
    (h : 0 < Real.cosh d - Real.cosh a * Real.cosh l - c * Real.sinh a * Real.sinh l) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.cosh (a + c * t * l) * Real.sinh l <
      Real.cosh a * Real.sinh ((1 - t) * l) + Real.cosh d * Real.sinh (t * l) := by
  let F : ℝ → ℝ := fun t =>
    Real.cosh a * Real.sinh ((1 - t) * l) + Real.cosh d * Real.sinh (t * l) -
      Real.cosh (a + c * t * l) * Real.sinh l
  have hF0 : F 0 = 0 := by simp [F]
  have hFderiv : HasDerivAt F
      (l * (Real.cosh d - Real.cosh a * Real.cosh l - c * Real.sinh a * Real.sinh l)) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const l).sinh.const_mul (Real.cosh a)
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const l).sinh.const_mul (Real.cosh d)
    have h3 := ((((hasDerivAt_id (0 : ℝ)).const_mul c).mul_const l).const_add a).cosh.mul_const
      (Real.sinh l)
    convert! (h1.add h2).sub h3 using 1
    simp only [id_eq, sub_zero, one_mul, neg_one_mul, zero_mul, mul_zero, Real.cosh_zero,
      mul_one, add_zero]
    ring
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (show 0 < deriv F 0 by rw [hFderiv.deriv]; exact mul_pos hl h) hF0
  filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
  rw [sub_zero, sign_pos htpos, sign_eq_one_iff] at ht
  exact sub_pos.mp ht

/-- A sufficiently obtuse comparison angle gives strict distance ascent at
arbitrarily small scales along the given minimizing segment. -/
theorem HasHyperbolicFourPointComparison.exists_local_distance_ascent_of_hyperbolicComparisonAngle
    {X : Type*} [MetricSpace X] (hX : HasHyperbolicFourPointComparison X)
    {p y q : X} (hpy : p ≠ y) (hqy : q ≠ y)
    {γ : ℝ → X} (hγ : IsGeodesicSegment γ y q)
    {c : ℝ} (hc : 0 ≤ c)
    (hangle : c < -Real.cos (hyperbolicComparisonAngle (dist y p) (dist y q) (dist p q))) :
    ∀ s : ℝ, 0 < s → ∃ z : X,
      dist y z < s ∧ c * dist y z < dist p z - dist p y := by
  let a := dist p y
  let ell := dist y q
  let d := dist p q
  have ha : 0 < a := dist_pos.mpr hpy
  have hell : 0 < ell := dist_pos.mpr hqy.symm
  have hsinha : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsinhell : 0 < Real.sinh ell := Real.sinh_pos_iff.mpr hell
  have hden : 0 < Real.sinh a * Real.sinh ell := mul_pos hsinha hsinhell
  rw [dist_comm y p] at hangle
  -- Use the side length names from the chord estimate in the cosine-rule calculation.
  change c < -Real.cos (hyperbolicComparisonAngle a ell d) at hangle
  have htriangle : |a - ell| ≤ d := by
    simpa only [a, ell, d, dist_comm q y] using abs_dist_sub_le p q y
  rw [cos_hyperbolicComparisonAngle ha hell dist_nonneg htriangle (dist_triangle p y q),
    ← neg_div, lt_div_iff₀ hden] at hangle
  have hFpos := eventually_cosh_chord_gt (a := a) (d := d) (c := c) hell
    (by nlinarith only [hangle])
  intro s hs
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min 1 (s / ell) :=
    (eventually_lt_nhds (lt_min zero_lt_one (div_pos hs hell))).filter_mono
      nhdsWithin_le_nhds
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, htF, ht0, htsmall⟩ :=
    (hFpos.and (hpositive.and hsmall)).exists
  have ht1 : t < 1 := lt_of_lt_of_le htsmall (min_le_left _ _)
  have hts : t * ell < s :=
    (lt_div_iff₀ hell).mp (lt_of_lt_of_le htsmall (min_le_right _ _))
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have hyz : dist y (γ t) = t * ell := hγ.dist_source_apply htI
  have hzq : dist (γ t) q = (1 - t) * ell := hγ.dist_apply_target htI
  have hyzpos : 0 < dist y (γ t) := by rw [hyz]; positivity
  have hzqpos : 0 < dist (γ t) q := by rw [hzq]; positivity
  have hbetween : dist y q = dist y (γ t) + dist (γ t) q := by
    rw [hyz, hzq]
    dsimp only [ell]
    ring
  have hchord := hX.cosh_distance_chord_lower_bound (p := p) hyzpos hzqpos hbetween
  rw [hyz, hzq] at hchord
  have hcoshlt : Real.cosh (a + c * t * ell) < Real.cosh (dist p (γ t)) := by
    apply (mul_lt_mul_iff_left₀ hsinhell).mp
    nlinarith only [htF, hchord]
  have hincrement : a + c * t * ell < dist p (γ t) := by
    have h := Real.cosh_lt_cosh.mp hcoshlt
    simpa only [abs_of_nonneg (show 0 ≤ a + c * t * ell by positivity),
      abs_of_nonneg dist_nonneg] using h
  refine ⟨γ t, ?_, ?_⟩
  · rw [hyz]
    exact hts
  · rw [hyz]
    dsimp [a] at hincrement
    linarith

end TauCeti
