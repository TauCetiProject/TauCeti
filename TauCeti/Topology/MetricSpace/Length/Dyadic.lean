/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecificLimits.Basic
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Topology.Order.Compact

/-!
# Geodesic segments from midpoints

A complete pseudometric space in which any two points have a metric midpoint is a geodesic space.
Given a choice of midpoints, a geodesic segment from `x` to `y` is first built on the dyadic
times: the point at time `(2k + 1) / 2ⁿ⁺¹` is the chosen midpoint of the points at the neighbouring
times `k / 2ⁿ` and `(k + 1) / 2ⁿ`. Consecutive points of level `n` are then at distance at most
`d(x, y) / 2ⁿ`, and for every `t ∈ [0, 1]` the points at the dyadic truncations `⌊t 2ⁿ⌋ / 2ⁿ`
form a Cauchy sequence, whose limit is the point at time `t`.

Completeness cannot be dropped: in `ℚ` the point `(x + y) / 2` is a midpoint of `x` and `y`, but
no geodesic segment joins `0` and `1`.

## Main results

* `IsCompact.exists_midpoint_of_approximation`: a compact set with arbitrarily good
  approximate midpoints of two points contains an exact midpoint.
* `TauCeti.IsGeodesicSpace.of_exists_midpoint`: a complete pseudometric space in which any two
  points have a metric midpoint is a geodesic space.

## References

* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat
  Kernels and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003),
  357--390; Prop 1.2 and its proof, p. 2 (page numbers of the author's preprint on his web page).
-/

public section

namespace TauCeti

open Filter Set Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- The dyadic points of a curve from `x` to `y` built from a midpoint map `mid`:
`dyadicPoint mid x y n k` is the point at time `k / 2 ^ n`. Level `0` has `x` at index `0` and
`y` at every other index; level `n + 1` keeps the points of level `n` at the even indices and
inserts `mid` of two consecutive points of level `n` at the odd ones. -/
private def dyadicPoint (mid : X → X → X) (x y : X) : ℕ → ℕ → X
  | 0, k => if k = 0 then x else y
  | n + 1, k =>
    if k % 2 = 0 then dyadicPoint mid x y n (k / 2)
    else mid (dyadicPoint mid x y n (k / 2)) (dyadicPoint mid x y n (k / 2 + 1))

section dyadicPoint

variable {mid : X → X → X} {x y : X}

omit [PseudoMetricSpace X] in
private theorem dyadicPoint_zero_right (n : ℕ) : dyadicPoint mid x y n 0 = x := by
  induction n with
  | zero => simp [dyadicPoint]
  | succ n ih => simp [dyadicPoint, ih]

omit [PseudoMetricSpace X] in
private theorem dyadicPoint_two_pow (n : ℕ) : dyadicPoint mid x y n (2 ^ n) = y := by
  induction n with
  | zero => simp [dyadicPoint]
  | succ n ih => simp [dyadicPoint, pow_succ, ih]

variable (hmid : ∀ a b, dist a (mid a b) ≤ dist a b / 2 ∧ dist (mid a b) b ≤ dist a b / 2)
include hmid

/-- Consecutive dyadic points of level `n` are at distance at most `d(x, y) / 2 ^ n`. -/
private theorem dist_dyadicPoint_succ_le (n k : ℕ) :
    dist (dyadicPoint mid x y n k) (dyadicPoint mid x y n (k + 1)) ≤ dist x y / 2 ^ n := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp [dyadicPoint]
  | succ n ih =>
    rw [pow_succ, ← div_div]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · -- The point at the even index `2 j` and the midpoint inserted after it.
      have h₁ : (2 * j + 1) % 2 ≠ 0 := by omega
      have h₂ : (2 * j + 1) / 2 = j := by omega
      simp only [dyadicPoint, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos, h₁, h₂,
        ↓reduceIte]
      exact (hmid _ _).1.trans (div_le_div_of_nonneg_right (ih j) zero_le_two)
    · -- The midpoint inserted at the odd index `2 j + 1` and the point after it.
      have h₁ : (2 * j + 1) % 2 ≠ 0 := by omega
      have h₂ : (2 * j + 1) / 2 = j := by omega
      have h₃ : (2 * j + 1 + 1) % 2 = 0 := by omega
      have h₄ : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      simp only [dyadicPoint, h₁, h₂, h₃, h₄, ↓reduceIte]
      exact (hmid _ _).2.trans (div_le_div_of_nonneg_right (ih j) zero_le_two)

/-- Dyadic points of level `n` that are `i` indices apart are at distance at most
`i d(x, y) / 2 ^ n`. -/
private theorem dist_dyadicPoint_add_le (n j i : ℕ) :
    dist (dyadicPoint mid x y n j) (dyadicPoint mid x y n (j + i)) ≤ i * (dist x y / 2 ^ n) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, Nat.cast_succ, add_one_mul]
    exact (dist_triangle _ _ _).trans (add_le_add ih (dist_dyadicPoint_succ_le hmid n _))

/-- A dyadic point of level `n + 1` is within `d(x, y) / 2 ^ (n + 1)` of the point of level `n`
at the parent index. -/
private theorem dist_dyadicPoint_div_two_le (n k : ℕ) :
    dist (dyadicPoint mid x y n (k / 2)) (dyadicPoint mid x y (n + 1) k) ≤
      dist x y / 2 ^ (n + 1) := by
  have h := div_le_div_of_nonneg_right
    (dist_dyadicPoint_succ_le (x := x) (y := y) hmid n (k / 2)) zero_le_two
  rw [div_div, ← pow_succ] at h
  by_cases hk : k % 2 = 0
  · simp only [dyadicPoint, hk, ↓reduceIte, dist_self]
    positivity
  · simp only [dyadicPoint, hk, ↓reduceIte]
    exact (hmid _ _).1.trans h

/-- The dyadic truncations of a time `t` give a Cauchy sequence of dyadic points. -/
private theorem cauchySeq_dyadicPoint_floor (t : ℝ) :
    CauchySeq fun n => dyadicPoint mid x y n ⌊t * 2 ^ n⌋₊ := by
  refine cauchySeq_of_le_geometric_two (C := dist x y) fun n => ?_
  have h := dist_dyadicPoint_div_two_le (x := x) (y := y) hmid n ⌊t * 2 ^ (n + 1)⌋₊
  have e : t * 2 ^ (n + 1) / 2 = t * 2 ^ n := by ring
  rw [← Nat.floor_div_ofNat, e] at h
  rwa [div_div, ← pow_succ']

/-- For `0 ≤ s ≤ t`, the dyadic points at the truncations of `s` and `t` at level `n` are at
distance at most `(t - s) d(x, y) + d(x, y) / 2 ^ n`. -/
private theorem dist_dyadicPoint_floor_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    dist (dyadicPoint mid x y n ⌊s * 2 ^ n⌋₊) (dyadicPoint mid x y n ⌊t * 2 ^ n⌋₊) ≤
      (t - s) * dist x y + dist x y / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
  have hle : ⌊s * 2 ^ n⌋₊ ≤ ⌊t * 2 ^ n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hst h2.le)
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hle
  have hcast : (i : ℝ) ≤ (t - s) * 2 ^ n + 1 := by
    have ht := Nat.floor_le (mul_nonneg (hs.trans hst) h2.le)
    have hs' := Nat.lt_floor_add_one (s * 2 ^ n)
    rw [hi, Nat.cast_add] at ht
    linarith
  rw [hi]
  calc _ ≤ i * (dist x y / 2 ^ n) := dist_dyadicPoint_add_le hmid n _ i
    _ ≤ ((t - s) * 2 ^ n + 1) * (dist x y / 2 ^ n) :=
      mul_le_mul_of_nonneg_right hcast (div_nonneg dist_nonneg h2.le)
    _ = (t - s) * dist x y + dist x y / 2 ^ n := by field_simp

/-- In a complete space, a midpoint map yields a geodesic segment between any two points. -/
private theorem exists_isGeodesicSegment_of_dist_le_half [CompleteSpace X] (x y : X) :
    ∃ γ : ℝ → X, IsGeodesicSegment γ x y := by
  -- The point at time `t` is a limit of the dyadic points at the truncations of `t`; at the
  -- times `0` and `1` the dyadic points are constantly `x` and `y`, and the limit is chosen so.
  have hlim : ∀ t : ℝ, ∃ p, Tendsto (fun n => dyadicPoint mid x y n ⌊t * 2 ^ n⌋₊) atTop (𝓝 p) ∧
      (t = 0 → p = x) ∧ (t = 1 → p = y) := by
    intro t
    by_cases h₀ : t = 0
    · refine ⟨x, ?_, fun _ => rfl, fun h => absurd (h₀.symm.trans h) zero_ne_one⟩
      simp only [h₀, zero_mul, Nat.floor_zero, dyadicPoint_zero_right]
      exact tendsto_const_nhds
    by_cases h₁ : t = 1
    · refine ⟨y, ?_, fun h => absurd h h₀, fun _ => rfl⟩
      have hfl (n : ℕ) : ⌊(2 : ℝ) ^ n⌋₊ = 2 ^ n := by
        simpa using Nat.floor_natCast (R := ℝ) (2 ^ n)
      simp only [h₁, one_mul, hfl, dyadicPoint_two_pow]
      exact tendsto_const_nhds
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_dyadicPoint_floor hmid t)
    exact ⟨p, hp, fun h => absurd h h₀, fun h => absurd h h₁⟩
  choose γ hγ hγ₀ hγ₁ using hlim
  refine ⟨γ, isGeodesicSegment_of_dist_le (hγ₀ 0 rfl) (hγ₁ 1 rfl) fun s hs t _ hst => ?_⟩
  have hbound : Tendsto (fun n : ℕ => (t - s) * dist x y + dist x y / 2 ^ n) atTop
      (𝓝 ((t - s) * dist x y)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two))
  exact le_of_tendsto_of_tendsto' ((hγ s).dist (hγ t)) hbound
    (dist_dyadicPoint_floor_le hmid hs.1 hst)

end dyadicPoint

/-- If a compact set contains arbitrarily good approximate midpoints of two points, it contains
an exact midpoint.

Adapted from `exact_split_of_compact_approximation` in `Geodesics.lean` in the
[Poincaré formalization](https://github.com/frenzymath/PoincareConjecture), which credits
`GromovHausdorff/LengthLimit.lean`. See also the
[LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions). -/
theorem _root_.IsCompact.exists_midpoint_of_approximation {x y : X} {K : Set X} (hK : IsCompact K)
    (happrox : ∀ ε > (0 : ℝ), ∃ z ∈ K,
      dist x z < dist x y / 2 + ε ∧ dist z y < dist x y / 2 + ε) :
    ∃ z ∈ K, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
  let f : X → ℝ := fun z ↦ max (dist x z) (dist z y)
  have hf : Continuous f := (continuous_const.dist continuous_id).max
    (continuous_id.dist continuous_const)
  obtain ⟨w, hw, _, _⟩ := happrox 1 zero_lt_one
  obtain ⟨z, hzK, hz⟩ := hK.exists_isMinOn ⟨w, hw⟩ hf.continuousOn
  have hmin : f z ≤ dist x y / 2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨w, hw, hxw, hwy⟩ := happrox ε hε
    exact (isMinOn_iff.mp hz w hw).trans (max_lt hxw hwy).le
  have hxz := (le_max_left (dist x z) (dist z y)).trans hmin
  have hzy := (le_max_right (dist x z) (dist z y)).trans hmin
  exact ⟨z, hzK, by linarith [dist_triangle x z y], by linarith [dist_triangle x z y]⟩

/-- **Geodesics from midpoints.** A complete pseudometric space in which any two points `x, y`
have a metric midpoint, a point `m` with `d(x, m) = d(m, y) = d(x, y) / 2`, is a geodesic
space. -/
theorem IsGeodesicSpace.of_exists_midpoint [CompleteSpace X]
    (h : ∀ x y : X, ∃ m, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2) :
    IsGeodesicSpace X where
  exists_isGeodesicSegment := by
    choose mid hmid using h
    exact exists_isGeodesicSegment_of_dist_le_half fun a b => ⟨(hmid a b).1.le, (hmid a b).2.le⟩

end TauCeti
