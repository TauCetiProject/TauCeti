/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Topology.MetricSpace.Length.GeodesicallyConvex

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Cauchy
import TauCeti.Topology.Order.IsLUB
import TauCeti.Topology.Semicontinuity.Sequences

/-!
# Minimizers of midpoint strongly convex functions on geodesic spaces

Let `F` be a geodesically convex set of a geodesic pseudometric space and `c` a real number. A
function `G : X → ℝ` is *midpoint `c`-strongly convex on `F`* when every metric midpoint `m ∈ F` of
two points `q, q' ∈ F` satisfies

`G m ≤ G q / 2 + G q' / 2 - (c / 4) d(q, q')²`.

In a CAT(0) space the squared distance from a point is midpoint `1`-strongly convex on the whole
space; this is the CN inequality of Bruhat and Tits. Weighted sums of squared distances, the
quadratic Fréchet functional of a measure and the square of the circumradius of a bounded set are
midpoint strongly convex too. For such functions the results below give minimizers, and hence
nearest points, barycenters and circumcenters, in complete CAT(0) spaces without any local
compactness.

The condition is stated in this file as an explicit hypothesis on `G`, quantified over the
metric midpoints in `F`, rather than through a named predicate.

## Main results

* `IsMinOn.add_mul_dist_sq_le`: the variance inequality `G b + c d(y, b)² ≤ G y` at a minimizer
  `b` of `G` on `F`, for every `y ∈ F`.
* `TauCeti.bddBelow_image_of_midpoint`: for `c > 0`, a midpoint `c`-strongly convex function is
  bounded below on `F` as soon as it is lower semicontinuous within `F` at one point of `F`.
* `TauCeti.exists_isMinOn_of_midpoint`: for `c > 0`, a lower semicontinuous midpoint
  `c`-strongly convex function attains its infimum on a nonempty complete `F`.
* `TauCeti.existsUnique_isMinOn_of_midpoint`: in a metric space this minimizer is unique.

## References

* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat Kernels
  and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003), 357--390;
  Prop 1.7.
-/

public section

open Filter Set Topology

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] {F : Set X} {G : X → ℝ}
  {c : ℝ}

/-- **The variance inequality.** Let `G` be midpoint `c`-strongly convex on a geodesically convex
set `F` of a geodesic space, for some real `c`. If `b ∈ F` minimizes `G` on `F`, then
`G b + c d(y, b)² ≤ G y` for every `y ∈ F`. -/
theorem IsMinOn.add_mul_dist_sq_le {b : X} (hmin : IsMinOn G F b)
    (hconv : TauCeti.IsGeodesicallyConvexSet F)
    (hmid : ∀ ⦃q⦄, q ∈ F → ∀ ⦃q'⦄, q' ∈ F → ∀ ⦃m⦄, m ∈ F → dist q m = dist q q' / 2 →
      dist m q' = dist q q' / 2 → G m ≤ G q / 2 + G q' / 2 - c / 4 * dist q q' ^ 2)
    (hb : b ∈ F) {y : X} (hy : y ∈ F) :
    G b + c * dist y b ^ 2 ≤ G y := by
  -- Comparing `b` with a midpoint of `b` and `y` improves the constant `c'` in
  -- `G b + c' d(y, b)² ≤ G y` to `(c + c') / 2`; starting from `c' = 0`, `k` steps give
  -- `c' = c (1 - 2⁻ᵏ)`.
  have hk : ∀ k : ℕ, ∀ y ∈ F, G b + c * (1 - 2⁻¹ ^ k) * dist y b ^ 2 ≤ G y := by
    intro k
    induction k with
    | zero => simpa using fun y hy ↦ isMinOn_iff.1 hmin y hy
    | succ k ih =>
      intro y hy
      obtain ⟨m, hm, hbm, hmy⟩ := hconv.exists_dist_eq_half hb hy
      have h₁ := ih m hm
      have h₂ := hmid hb hy hm hbm hmy
      rw [dist_comm m b, hbm] at h₁
      rw [dist_comm y b, pow_succ]
      linear_combination 2 * h₁ + 2 * h₂
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
    (by norm_num)).const_sub 1).const_mul c |>.mul_const (dist y b ^ 2) |>.const_add (G b)
  simp only [sub_zero, mul_one] at h
  exact le_of_tendsto' h fun k ↦ hk k y hy

namespace TauCeti

omit [IsGeodesicSpace X] in
/-- Along a geodesic segment `γ` from `q₀` to `y` inside `F`, a midpoint `c`-strongly convex
function satisfies the convexity bound `G (γ t) ≤ (1 - t) G q₀ + t G y - c t (1 - t) d(q₀, y)²` at
the dyadic times `t = 2⁻ᵏ`: `γ (2⁻ᵏ⁻¹)` is a midpoint of `q₀` and `γ (2⁻ᵏ)`, and the right side
satisfies the midpoint relation with equality. -/
private theorem apply_inv_two_pow_le (hconv : IsGeodesicallyConvexSet F)
    (hmid : ∀ ⦃q⦄, q ∈ F → ∀ ⦃q'⦄, q' ∈ F → ∀ ⦃m⦄, m ∈ F → dist q m = dist q q' / 2 →
      dist m q' = dist q q' / 2 → G m ≤ G q / 2 + G q' / 2 - c / 4 * dist q q' ^ 2)
    {q₀ y : X} (hq₀ : q₀ ∈ F) (hy : y ∈ F) {γ : ℝ → X} (hγ : IsGeodesicSegment γ q₀ y)
    (k : ℕ) :
    G (γ (2⁻¹ ^ k)) ≤ (1 - 2⁻¹ ^ k) * G q₀ + 2⁻¹ ^ k * G y -
      c * 2⁻¹ ^ k * (1 - 2⁻¹ ^ k) * dist q₀ y ^ 2 := by
  have hmem : ∀ j : ℕ, (2⁻¹ : ℝ) ^ j ∈ Icc (0 : ℝ) 1 := fun j ↦
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  induction k with
  | zero => simp [hγ.target]
  | succ k ih =>
    set t : ℝ := 2⁻¹ ^ k with ht
    have ht' : (2⁻¹ : ℝ) ^ (k + 1) = t / 2 := by rw [pow_succ]; ring
    have h₀ : dist q₀ (γ t) = t * dist q₀ y := hγ.dist_source_apply (hmem k)
    have h₁ : dist q₀ (γ (t / 2)) = dist q₀ (γ t) / 2 := by
      rw [← ht', hγ.dist_source_apply (hmem _), h₀, ht']
      ring
    have h₂ : dist (γ (t / 2)) (γ t) = dist q₀ (γ t) / 2 := by
      rw [hγ.dist_eq _ (ht' ▸ hmem _) _ (hmem k), h₀, abs_of_nonpos (by linarith [(hmem k).1])]
      ring
    have h := hmid hq₀ (hconv.apply_mem hq₀ hy hγ (hmem k))
      (hconv.apply_mem hq₀ hy hγ (ht' ▸ hmem _)) h₁ h₂
    rw [h₀, ← ht] at h
    rw [ht']
    linear_combination h + ih / 2

/-- A midpoint `c`-strongly convex function with `c > 0` on a geodesically convex set `F` of a
geodesic space is bounded below on `F` as soon as it is lower semicontinuous within `F` at some
point of `F`. -/
theorem bddBelow_image_of_midpoint (hconv : IsGeodesicallyConvexSet F) {q₀ : X} (hq₀ : q₀ ∈ F)
    (hG : LowerSemicontinuousWithinAt G F q₀) (hc : 0 < c)
    (hmid : ∀ ⦃q⦄, q ∈ F → ∀ ⦃q'⦄, q' ∈ F → ∀ ⦃m⦄, m ∈ F → dist q m = dist q q' / 2 →
      dist m q' = dist q q' / 2 → G m ≤ G q / 2 + G q' / 2 - c / 4 * dist q q' ^ 2) :
    BddBelow (G '' F) := by
  -- Near `q₀` the function exceeds `G q₀ - 1`; far from `q₀`, the convexity bound at the dyadic
  -- point of a geodesic segment towards `y` that falls at distance in `[r / 2, r)` from `q₀`
  -- gives `G y ≥ G q₀ - 2 d / r + c d² / 2 ≥ G q₀ - 2 / (c r²)` with `d = d(q₀, y)`.
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hG (G q₀ - 1) (by linarith))
  have hnear : ∀ z ∈ F, dist z q₀ < r → G q₀ - 1 < G z := fun z hz hzr ↦ hball ⟨hzr, hz⟩
  refine ⟨G q₀ - 1 - 2 / (c * r ^ 2), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hB : 0 ≤ 2 / (c * r ^ 2) := by positivity
  set d := dist q₀ y with hd
  rcases lt_or_ge d r with hdr | hdr
  · linarith [hnear y hy (by rwa [dist_comm])]
  have hd0 : 0 < d := hr.trans_le hdr
  obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hd0)
    ((div_le_one hd0).2 hdr) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment q₀ y
  set t : ℝ := 2⁻¹ ^ (n + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht2 : t ≤ 2⁻¹ := pow_le_of_le_one (by norm_num) (by norm_num) n.succ_ne_zero
  have htmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht2.trans (by norm_num)⟩
  -- `r ≤ 2 t d` and `t d < r`.
  have hlo : r ≤ 2 * t * d := by
    rw [div_le_iff₀ hd0] at hn₂
    rw [ht, pow_succ]
    linarith
  have hhi : t * d < r := by rwa [lt_div_iff₀ hd0] at hn₁
  have hγt : G q₀ - 1 < G (γ t) := hnear _ (hconv.apply_mem hq₀ hy hγ htmem) (by
    rw [dist_comm, hγ.dist_source_apply htmem]
    exact hhi)
  have hconvt := apply_inv_two_pow_le hconv hmid hq₀ hy hγ (n + 1)
  rw [← ht, ← hd] at hconvt
  -- Combine `t (G y - G q₀) > -1 + c t (1 - t) d²` with `r ≤ 2 t d` and `t ≤ 1 / 2`.
  have key : -1 + c * t * d ^ 2 / 2 < t * (G y - G q₀) := by
    nlinarith [mul_pos (mul_pos hc ht0) (pow_pos hd0 2)]
  have hcr : 0 < c * r ^ 2 := by positivity
  have main : 0 ≤ c * r ^ 2 * (t * (G y - G q₀)) + c * r ^ 2 * t + 2 * t := by
    nlinarith [sq_nonneg (c * r * d - 2), mul_le_mul_of_nonneg_left hlo (mul_pos hc hr).le,
      mul_lt_mul_of_pos_left key hcr]
  have e : (c * r ^ 2 * (t * (G y - G q₀)) + c * r ^ 2 * t + 2 * t) / (c * r ^ 2 * t) =
      G y - G q₀ + 1 + 2 / (c * r ^ 2) := by
    field_simp
  linarith [e ▸ div_nonneg main (mul_pos hcr ht0).le]

/-- **Existence of minimizers** (Sturm, Prop 1.7). Let `F` be a nonempty complete geodesically
convex set of a geodesic space and `G` a function that is lower semicontinuous on `F` and
midpoint `c`-strongly convex on `F` with `c > 0`. Then `G` attains its infimum on `F`. No lower
bound on `G` is assumed (see `TauCeti.bddBelow_image_of_midpoint`). -/
theorem exists_isMinOn_of_midpoint (hF : IsComplete F) (hne : F.Nonempty)
    (hconv : IsGeodesicallyConvexSet F) (hG : LowerSemicontinuousOn G F) (hc : 0 < c)
    (hmid : ∀ ⦃q⦄, q ∈ F → ∀ ⦃q'⦄, q' ∈ F → ∀ ⦃m⦄, m ∈ F → dist q m = dist q q' / 2 →
      dist m q' = dist q q' / 2 → G m ≤ G q / 2 + G q' / 2 - c / 4 * dist q q' ^ 2) :
    ∃ b ∈ F, IsMinOn G F b := by
  obtain ⟨q₀, hq₀⟩ := hne
  have hbdd := bddBelow_image_of_midpoint hconv hq₀ (hG q₀ hq₀) hc hmid
  obtain ⟨u, hu, -, hulim⟩ := exists_seq_forall_mem_and_tendsto_sInf ⟨q₀, hq₀⟩ hbdd
  have hlower : ∀ z ∈ F, sInf (G '' F) ≤ G z := fun z hz ↦ csInf_le hbdd ⟨z, hz, rfl⟩
  -- A minimizing sequence is Cauchy: a midpoint of two of its points at distance `≥ ε` lies in
  -- `F`, so the larger of their values is at least `c ε² / 4` above the infimum.
  have hcauchy : CauchySeq u := by
    refine cauchySeq_of_le_max_sub (fun ε hε ↦ ⟨c / 4 * ε ^ 2, by positivity, fun n k hnk ↦ ?_⟩)
      hulim
    obtain ⟨m, hm, h₁, h₂⟩ := hconv.exists_dist_eq_half (hu n) (hu k)
    have hεd : ε ^ 2 ≤ dist (u n) (u k) ^ 2 := pow_le_pow_left₀ hε.le hnk 2
    nlinarith [hlower m hm, hmid (hu n) (hu k) hm h₁ h₂, le_max_left (G (u n)) (G (u k)),
      le_max_right (G (u n)) (G (u k))]
  obtain ⟨b, hb, hub⟩ := cauchySeq_tendsto_of_isComplete hF hu hcauchy
  exact ⟨b, hb, hG.seqLowerSemicontinuousOn.isMinOn_of_tendsto hb hu hub
    fun v hv a ha ↦ hulim.eventually (gt_mem_nhds ((hlower v hv).trans_lt ha))⟩

/-- **Existence and uniqueness of minimizers.** In a geodesic metric space, a function that is
lower semicontinuous and midpoint `c`-strongly convex with `c > 0` on a nonempty complete
geodesically convex set `F` has exactly one minimizer on `F`. -/
theorem existsUnique_isMinOn_of_midpoint {X : Type*} [MetricSpace X] [IsGeodesicSpace X]
    {F : Set X} {G : X → ℝ} {c : ℝ} (hF : IsComplete F) (hne : F.Nonempty)
    (hconv : IsGeodesicallyConvexSet F) (hG : LowerSemicontinuousOn G F) (hc : 0 < c)
    (hmid : ∀ ⦃q⦄, q ∈ F → ∀ ⦃q'⦄, q' ∈ F → ∀ ⦃m⦄, m ∈ F → dist q m = dist q q' / 2 →
      dist m q' = dist q q' / 2 → G m ≤ G q / 2 + G q' / 2 - c / 4 * dist q q' ^ 2) :
    ∃! b, b ∈ F ∧ IsMinOn G F b := by
  obtain ⟨b, hb, hmin⟩ := exists_isMinOn_of_midpoint hF hne hconv hG hc hmid
  refine ⟨b, ⟨hb, hmin⟩, fun b' ⟨hb', hmin'⟩ ↦ ?_⟩
  have h := hmin.add_mul_dist_sq_le hconv hmid hb hb'
  have hle := isMinOn_iff.1 hmin' b hb
  have hsq : dist b' b ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

end TauCeti
