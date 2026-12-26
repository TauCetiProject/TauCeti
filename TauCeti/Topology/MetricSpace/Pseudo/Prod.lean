/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Products of pseudometric spaces: neighborhoods and nested balls

In a product of pseudometric spaces, a property holds eventually for the product filter
`𝓝 x ×ˢ 𝓝[s] t` exactly when it holds on a box of points `(y, τ)` with `dist y x < δ`, `τ ∈ s`
and `dist τ t < δ` (`Metric.eventually_nhds_prod_nhdsWithin_iff`). This is the form of
`Metric.eventually_nhds_prod_iff` in which the second filter is also given by a distance bound,
as used for functions of a space variable and a time variable restricted to an interval.

A map of `X × F` preserving the first coordinate, injective on each product `V i ×ˢ ball c (r i)`
of a set with a ball about a common centre, is injective on their union, since over each point of
`X` these balls are nested (`TauCeti.injOn_biUnion_prod_ball`).

In `ℝ × ℝ` with the sup distance, every point is within `1 / 2` of the integer point obtained by
rounding its coordinates (`Prod.dist_round_le`), so the open unit balls about the integer points
cover the plane. A ball of radius `r` about `w` lies in the half-space `s ≥ σ` once
`σ ≤ w.1 - r` (`Prod.ball_subset_Ici_prod`), which is how balls are kept inside half-cylinders
that exhaust a cylinder: if `σₙ → -∞`, every ball eventually lies in the half-spaces `s ≥ σₙ`
(`Filter.Tendsto.eventually_ball_subset_Ici_prod`). In the same way balls are kept inside bands
`σ ≤ s ≤ τ` (`Prod.ball_subset_Icc_prod`), and if moreover `τₙ → ∞`, every ball eventually lies in
the bands `σₙ ≤ s ≤ τₙ` (`Filter.Tendsto.eventually_ball_subset_Icc_prod`), as for long necks.

A Euclidean bound `dist z.1 z'.1 ^ 2 + dist z.2 z'.2 ^ 2 < c ^ 2` on the components of two points
of a product of pseudometric spaces bounds their sup distance by `c`
(`Prod.dist_lt_of_dist_sq_add_dist_sq_lt`).

A neighbourhood of `(t, x)` in a product contains every point `(s, y)` with `dist s t < r` and
`y ∈ ball x r` for small `r > 0`, and `r` can be chosen so that a function continuous at `x` also
moves by less than a given `δ` on that ball (`TauCeti.exists_pos_forall_mem_of_mem_nhds`).

For compact parameter sets, `IsCompact.eventually_prod_closedBall_subset` gives uniform
containment in a joint neighbourhood as the radius tends to zero.

Over a compact space `S`, a property holds near the zero section `{q | q.2 = 0}` of `S × V`, for a
seminormed group `V`, exactly when it holds on `S × {‖v‖ < δ}` for some uniform radius `δ > 0`
(`TauCeti.eventually_nhdsSet_snd_eq_zero_iff`).
-/

public section

open Set Filter
open scoped Topology

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A property holds eventually near `x` and near `t` within `s` if and only if it holds on a box
`dist y x < δ`, `τ ∈ s`, `dist τ t < δ`. -/
theorem eventually_nhds_prod_nhdsWithin_iff {P : X × Y → Prop} {x : X} {s : Set Y} {t : Y} :
    (∀ᶠ p in 𝓝 x ×ˢ 𝓝[s] t, P p) ↔
      ∃ δ > 0, ∀ y, dist y x < δ → ∀ τ ∈ s, dist τ t < δ → P (y, τ) := by
  rw [← nhdsWithin_univ, ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff, eventually_nhds_iff]
  simp only [Prod.forall, Prod.dist_eq, max_lt_iff, mem_prod, mem_univ, true_and]
  exact exists_congr fun δ ↦ and_congr_right fun _ ↦ ⟨fun h y hy τ hτ hτt ↦ h y τ ⟨hy, hτt⟩ hτ,
    fun h y τ hyτ hτ ↦ h y hyτ.1 τ hτ hyτ.2⟩

end Metric

/-- Every point `y` of `ℝ × ℝ` is within `1 / 2` of the integer point `(round y.1, round y.2)`,
for the sup distance. -/
theorem Prod.dist_round_le (y : ℝ × ℝ) : dist y ((round y.1 : ℝ), (round y.2 : ℝ)) ≤ 1 / 2 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (abs_sub_round _) (abs_sub_round _)

/-- In a product of pseudometric spaces, a Euclidean bound
`dist z.1 z'.1 ^ 2 + dist z.2 z'.2 ^ 2 < c ^ 2` on the components bounds the sup distance:
`dist z z' < c`. -/
theorem Prod.dist_lt_of_dist_sq_add_dist_sq_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {z z' : X × Y} {c : ℝ} (hc : 0 ≤ c)
    (h : dist z.1 z'.1 ^ 2 + dist z.2 z'.2 ^ 2 < c ^ 2) : dist z z' < c := by
  rw [Prod.dist_eq]
  exact max_lt (lt_of_pow_lt_pow_left₀ 2 hc (by nlinarith [sq_nonneg (dist z.2 z'.2)]))
    (lt_of_pow_lt_pow_left₀ 2 hc (by nlinarith [sq_nonneg (dist z.1 z'.1)]))

/-- In `ℝ × Y`, with the sup distance, the ball of radius `r` about `w` lies in the half-space
`[σ, ∞) × Y` as soon as `σ ≤ w.1 - r`. -/
theorem Prod.ball_subset_Ici_prod {Y : Type*} [PseudoMetricSpace Y] {σ r : ℝ} {w : ℝ × Y}
    (h : σ ≤ w.1 - r) : Metric.ball w r ⊆ Ici σ ×ˢ univ := by
  intro y hy
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hy
  exact ⟨mem_Ici.2 (h.trans (sub_lt_comm.1 (abs_sub_lt_iff.1 hy.1).2).le), mem_univ _⟩

/-- If `σ` tends to `-∞` along `l`, then eventually along `l` the ball of radius `r` about `w` in
`ℝ × Y`, with the sup distance, lies in the half-space `[σ n, ∞) × Y`. -/
theorem Filter.Tendsto.eventually_ball_subset_Ici_prod {α Y : Type*} [PseudoMetricSpace Y]
    {l : Filter α} {σ : α → ℝ} (hσ : Tendsto σ l atBot) (w : ℝ × Y) (r : ℝ) :
    ∀ᶠ n in l, Metric.ball w r ⊆ Ici (σ n) ×ˢ univ :=
  (hσ.eventually_le_atBot (w.1 - r)).mono fun _ ↦ Prod.ball_subset_Ici_prod

/-- In `ℝ × Y`, with the sup distance, the ball of radius `r` about `w` lies in the band
`[σ, τ] × Y` as soon as `σ ≤ w.1 - r` and `w.1 + r ≤ τ`. -/
theorem Prod.ball_subset_Icc_prod {Y : Type*} [PseudoMetricSpace Y] {σ τ r : ℝ} {w : ℝ × Y}
    (hσ : σ ≤ w.1 - r) (hτ : w.1 + r ≤ τ) : Metric.ball w r ⊆ Icc σ τ ×ˢ univ := by
  intro y hy
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hy
  obtain ⟨h₁, h₂⟩ := abs_sub_lt_iff.1 hy.1
  exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩

/-- If `σ` tends to `-∞` and `τ` to `∞` along `l`, then eventually along `l` the ball of radius `r`
about `w` in `ℝ × Y`, with the sup distance, lies in the band `[σ n, τ n] × Y`. -/
theorem Filter.Tendsto.eventually_ball_subset_Icc_prod {α Y : Type*} [PseudoMetricSpace Y]
    {l : Filter α} {σ τ : α → ℝ} (hσ : Tendsto σ l atBot) (hτ : Tendsto τ l atTop) (w : ℝ × Y)
    (r : ℝ) : ∀ᶠ n in l, Metric.ball w r ⊆ Icc (σ n) (τ n) ×ˢ univ :=
  ((hσ.eventually_le_atBot (w.1 - r)).and (hτ.eventually_ge_atTop (w.1 + r))).mono
    fun _ h ↦ Prod.ball_subset_Icc_prod h.1 h.2

namespace TauCeti

section Neighbourhood

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- **Small product balls in a neighbourhood.** If `N` is a neighbourhood of `(t, x)` in `X × Y`
and `g : Y → ℝ` is continuous at `x`, then for some `r > 0` every `(s, y)` with `dist s t < r` and
`y ∈ ball x r` lies in `N` and has `g y - g x ∈ (-δ, δ)`. -/
theorem exists_pos_forall_mem_of_mem_nhds {N : Set (X × Y)} {t : X} {x : Y} (hN : N ∈ 𝓝 (t, x))
    {g : Y → ℝ} (hg : ContinuousAt g x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ s y, dist s t < r → y ∈ Metric.ball x r → (s, y) ∈ N ∧ g y - g x ∈ Ioo (-δ) δ := by
  obtain ⟨r₁, hr₁, hr₁N⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨r₂, hr₂, hr₂g⟩ := Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hg δ hδ)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun s y hs hy ↦ ⟨hr₁N ?_, ?_⟩⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hs.trans_le (min_le_left _ _), (Metric.mem_ball.1 hy).trans_le (min_le_left _ _)⟩
  · have := hr₂g ((Metric.mem_ball.1 hy).trans_le (min_le_right _ _))
    rw [Real.dist_eq] at this
    exact mem_Ioo.2 (abs_lt.1 this)

end Neighbourhood

open Metric in
/-- A joint neighbourhood of `K × {z}` contains `K × closedBall z r` for all small radii. -/
theorem _root_.IsCompact.eventually_prod_closedBall_subset {P : Type*} [TopologicalSpace P]
    {X : Type*} [PseudoMetricSpace X] {K : Set P} (hK : IsCompact K) {z : X} {U : Set (P × X)}
    (hU : ∀ p ∈ K, U ∈ 𝓝 (p, z)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), K ×ˢ closedBall z r ⊆ U := by
  have ht : {y : X | ∀ p ∈ K, (p, y) ∈ U} ∈ 𝓝 z :=
    hK.eventually_forall_of_forall_eventually (P := fun y p ↦ (p, y) ∈ U)
      fun p hp ↦ (continuous_swap.tendsto (z, p)).eventually_mem (hU p hp)
  filter_upwards [eventually_closedBall_subset ht] with r hr q hq
  exact hr hq.2 q.1 hq.1

/-- **A uniform normal radius around the zero section.** Over a compact space `S`, a property holds
near the zero section of `S × V` exactly when it holds on `S × {‖v‖ < δ}` for some `δ > 0`. -/
theorem eventually_nhdsSet_snd_eq_zero_iff {S V : Type*} [TopologicalSpace S] [CompactSpace S]
    [SeminormedAddCommGroup V] {P : S × V → Prop} :
    (∀ᶠ q in 𝓝ˢ {q : S × V | q.2 = 0}, P q) ↔ ∃ δ > 0, ∀ x v, ‖v‖ < δ → P (x, v) := by
  refine ⟨fun hP ↦ ?_, fun ⟨δ, hδ, hP⟩ ↦ ?_⟩
  · have hzero : {q : S × V | q.2 = 0} = univ ×ˢ {0} := by ext; simp
    rw [hzero, isCompact_univ.nhdsSet_prod_eq isCompact_singleton, nhdsSet_univ,
      nhdsSet_singleton, Filter.top_prod, Filter.eventually_comap] at hP
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hP
    exact ⟨δ, hδ, fun x v hv ↦ hball (by simpa using hv) (x, v) rfl⟩
  · refine Filter.mem_of_superset ((isOpen_lt continuous_snd.norm continuous_const).mem_nhdsSet.2
      fun q (hq : q.2 = 0) ↦ by simpa [hq] using hδ) fun q hq ↦ hP q.1 q.2 hq

variable {ι X F F' : Type*} [PseudoMetricSpace F] {Φ : X × F → X × F'} {U : Set ι}
  {V : ι → Set X} {c : F} {r : ι → ℝ}

/-- A map of `X × F` preserving the first coordinate on the union of the products
`V i ×ˢ ball c (r i)`, `i ∈ U`, and injective on each of them, is injective on their union: over
each point of `X` the balls are nested, so two points with the same image lie in the product with
the larger ball. -/
theorem injOn_biUnion_prod_ball
    (hΦ : ∀ z ∈ ⋃ i ∈ U, V i ×ˢ Metric.ball c (r i), (Φ z).1 = z.1)
    (hinj : ∀ i ∈ U, InjOn Φ (V i ×ˢ Metric.ball c (r i))) :
    InjOn Φ (⋃ i ∈ U, V i ×ˢ Metric.ball c (r i)) := by
  intro z hz z' hz' h
  have h1 : z.1 = z'.1 := by rw [← hΦ z hz, ← hΦ z' hz', h]
  simp only [mem_iUnion, exists_prop] at hz hz'
  obtain ⟨i, hi, hzi⟩ := hz
  obtain ⟨i', hi', hzi'⟩ := hz'
  wlog hle : r i ≤ r i' generalizing z z' i i'
  · exact (this h.symm h1.symm i' hi' hzi' i hi hzi (le_of_not_ge hle)).symm
  exact hinj i' hi' ⟨h1 ▸ hzi'.1, Metric.ball_subset_ball hle hzi.2⟩ hzi' h

end TauCeti
