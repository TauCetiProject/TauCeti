/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Connected.HausdorffMeasure

/-!
# Hausdorff dimension

This file complements Mathlib's API for the Hausdorff dimension `dimH`.

The dimension of a set is the supremum of the exponents `d ≥ 0` at which its `d`-dimensional
Hausdorff measure is infinite, which is Mathlib's definition, and also of those at which it is
nonzero. For a nonempty set the second family of exponents is never empty, since it contains `0`.

Mathlib's `dimH_image_le_of_locally_holder_on` says that a map which is locally Hölder of one
exponent `γ > 0` on `s` satisfies `dimH (f '' s) ≤ dimH s / γ`. Many natural maps, such as the
paths of Brownian motion, are Hölder of every exponent strictly below a threshold `r` but not of
exponent `r` itself. The bound `dimH s / r` still holds for them.

In a family of maps `f p`, a parameter `p` for which `f p x = y` has a solution `x ∈ K` is
determined by this solution if `f p x` moves at a definite rate with `p`. If the maps are moreover
locally Lipschitz in `x`, these parameters form a set of dimension at most `dimH K`, so in a
parameter space of larger dimension the equation has no solution for generic `p`. No
differentiability in `p` is needed.

A connected set with more than one point has dimension at least `1`, since its one-dimensional
Hausdorff measure is at least its diameter.

Mathlib computes the dimension of a set with nonempty interior in a finite-dimensional real normed
space (`Real.dimH_of_nonempty_interior`). The half-line `ℝ≥0`, the usual time set of a stochastic
process, is not such a space, but its subsets with nonempty interior have dimension `1` too.

## Main results

* `TauCeti.dimH_eq_iSup_hausdorffMeasure_ne_zero`: the dimension as the supremum of the exponents
  of nonzero Hausdorff measure.
* `TauCeti.dimH_image_le_of_locally_holder_on_of_lt`: if `f` is locally Hölder on `s` of every
  exponent `γ` with `0 < γ < r`, then `dimH (f '' s) ≤ dimH s / r`.
* `TauCeti.dimH_setOf_exists_mem_eq_le`: the parameters for which an equation has a solution in `K`
  form a set of dimension at most `dimH K`.
* `HolderOnWith.dimH_mul_le_of_subset_image`: if `f` is Hölder of exponent `r` on `s` and
  `t ⊆ f '' s`, then `dimH t * r ≤ dimH s`.
* `IsPreconnected.one_le_dimH`: a preconnected set with two distinct points has dimension at least
  `1`.
* `Set.Nonempty.dimH_eq_one_of_interior`: a subset of `ℝ≥0` with nonempty interior has dimension
  `1`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace TauCeti

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- The Hausdorff dimension of a set is the supremum of the exponents `d ≥ 0` for which its
`d`-dimensional Hausdorff measure is nonzero. -/
theorem dimH_eq_iSup_hausdorffMeasure_ne_zero [MeasurableSpace X] [BorelSpace X] (s : Set X) :
    dimH s = ⨆ (d : ℝ≥0) (_ : μH[d] s ≠ 0), (d : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup₂_le fun d hd => le_dimH_of_hausdorffMeasure_ne_zero hd)
  rw [dimH_def]
  exact biSup_mono fun d hd => hd.trans_ne ENNReal.top_ne_zero

/-- If `f : X → Y` is locally Hölder on `s` of every exponent `γ` with `0 < γ < r`, with
coefficients that may depend on `γ` and on the point, then the Hausdorff dimension of `f '' s` is
at most the Hausdorff dimension of `s` divided by `r`. -/
theorem dimH_image_le_of_locally_holder_on_of_lt [SecondCountableTopology X] {r : ℝ≥0}
    {f : X → Y} (hr : 0 < r) {s : Set X}
    (hf : ∀ γ : ℝ≥0, 0 < γ → γ < r → ∀ x ∈ s, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[s] x, HolderOnWith C γ f t) :
    dimH (f '' s) ≤ dimH s / r := by
  have hr' : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hr.ne'
  rw [ENNReal.le_div_iff_mul_le (.inl hr') (.inl ENNReal.coe_ne_top)]
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
  refine le_of_tendsto (ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_coe.2 (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio r))))
    (.inl hr')) ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with γ ⟨hγ, hγr⟩
  exact (ENNReal.le_div_iff_mul_le (.inl (ENNReal.coe_ne_zero.2 hγ.ne'))
    (.inl ENNReal.coe_ne_top)).1 (dimH_image_le_of_locally_holder_on hγ (hf γ hγ hγr))

/-- **Dimension of the parameters for which an equation has a solution.** Let `f p`, for `p ∈ O`, be
maps on `K` such that `f p x` moves at least at the rate `c > 0` with `p`, for each `x ∈ K`. Suppose
that at each solution `x ∈ K` of `f p x = y` there is `L`, which may depend on `p` and `x`, with
`dist (f p x') (f p x) ≤ L * dist x' x` for all `x' ∈ K` near `x`; it suffices that `f p` is locally
Lipschitz. Then the `p ∈ O` for which there is a solution in `K` form a set of dimension at most
`dimH K`. -/
theorem dimH_setOf_exists_mem_eq_le {P X Y : Type*} [MetricSpace P] [MetricSpace X]
    [SecondCountableTopology X] [PseudoMetricSpace Y] {f : P → X → Y} {O : Set P} {K : Set X}
    {y : Y} {c : ℝ} (hc : 0 < c)
    (hp : ∀ p ∈ O, ∀ p' ∈ O, ∀ x ∈ K, c * dist p p' ≤ dist (f p x) (f p' x))
    (hx : ∀ p ∈ O, ∀ x ∈ K, f p x = y →
      ∃ L : ℝ, ∀ᶠ x' in 𝓝[K] x, dist (f p x') (f p x) ≤ L * dist x' x) :
    dimH {p ∈ O | ∃ x ∈ K, f p x = y} ≤ dimH K := by
  -- Sort the solutions by the constant and the radius for which the Lipschitz bound holds.
  let G (n : ℕ) (p : P) (x : X) : Prop := p ∈ O ∧ x ∈ K ∧ f p x = y ∧
    ∀ x' ∈ K, dist x' x < (n + 1 : ℝ)⁻¹ → dist (f p x') (f p x) ≤ n * dist x' x
  have hcover : {p ∈ O | ∃ x ∈ K, f p x = y} ⊆ ⋃ n, {p | ∃ x, G n p x} := by
    rintro p ⟨hpO, x, hxK, hpx⟩
    obtain ⟨L, hL⟩ := hx p hpO x hxK hpx
    obtain ⟨r, hr, hrL⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hL)
    obtain ⟨n, hn⟩ := exists_nat_ge (max L r⁻¹)
    refine mem_iUnion.2 ⟨n, x, hpO, hxK, hpx, fun x' hx' hd ↦ (hrL (hd.trans_le ?_) hx').trans ?_⟩
    · exact inv_le_of_inv_le₀ hr (((le_max_right _ _).trans hn).trans (by linarith))
    · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hn) dist_nonneg
  refine (dimH_mono hcover).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun n ↦ ?_
  -- Each of the sets is the image of a set of solutions under a locally Lipschitz map.
  have hdist {p p' : P} {x x' : X} (h : G n p x) (h' : G n p' x') (hd : dist x' x < (n + 1 : ℝ)⁻¹) :
      c * dist p p' ≤ n * dist x x' := by
    refine (hp p h.1 p' h'.1 x' h'.2.1).trans ?_
    rw [h'.2.2.1, ← h.2.2.1, dist_comm x x']
    exact h.2.2.2 x' h'.2.1 hd
  rcases isEmpty_or_nonempty P with hP | hP
  · rw [eq_empty_of_isEmpty {p | ∃ x, G n p x}, dimH_empty]
    exact zero_le
  choose! g hg using fun x (h : ∃ p, G n p x) ↦ h
  have himage : {p | ∃ x, G n p x} = g '' {x | ∃ p, G n p x} := by
    refine Subset.antisymm (fun p ⟨x, hpx⟩ ↦ ⟨x, ⟨p, hpx⟩, ?_⟩) ?_
    · have h := hdist (hg x ⟨p, hpx⟩) hpx (by rw [dist_self]; positivity)
      rw [dist_self, mul_zero] at h
      exact dist_le_zero.1 (nonpos_of_mul_nonpos_right h hc)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hg x hx⟩
  rw [himage]
  refine (dimH_image_le_of_locally_lipschitzOn fun x _ ↦ ⟨(n / c).toNNReal,
    Metric.ball x ((n + 1 : ℝ)⁻¹ / 2) ∩ {x | ∃ p, G n p x}, ?_, ?_⟩).trans
      (dimH_mono fun x ⟨p, hpx⟩ ↦ hpx.2.1)
  · exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by positivity)))
      self_mem_nhdsWithin
  · refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀' hc]
    refine hdist (hg z hz.2) (hg z' hz'.2) ?_
    have h₁ := Metric.mem_ball.1 hz.1
    have h₂ := Metric.mem_ball.1 hz'.1
    linarith [dist_triangle_right z' z x]

/-- If `f` is Hölder of exponent `r` on `s` and `t ⊆ f '' s`, then `dimH t * r ≤ dimH s`. -/
theorem _root_.HolderOnWith.dimH_mul_le_of_subset_image {C r : ℝ≥0} {f : X → Y}
    {s : Set X} {t : Set Y} (hf : HolderOnWith C r f s) (hts : t ⊆ f '' s) :
    dimH t * r ≤ dimH s := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  exact (ENNReal.le_div_iff_mul_le (.inl (ENNReal.coe_ne_zero.2 hr))
    (.inl ENNReal.coe_ne_top)).1
      ((dimH_mono hts).trans (hf.dimH_image_le (pos_iff_ne_zero.2 hr)))

/-- A preconnected set with at least two points has Hausdorff dimension at least `1`. -/
theorem _root_.IsPreconnected.one_le_dimH {s : Set X} (hs : IsPreconnected s)
    (hs' : s.Nontrivial) : 1 ≤ dimH s := by
  borelize X
  refine le_dimH_of_hausdorffMeasure_ne_zero (d := 1) ?_
  rw [NNReal.coe_one]
  exact ((Metric.ediam_pos_iff.2 hs').trans_le hs.ediam_le_hausdorffMeasure).ne'

end TauCeti

/-- A set of nonnegative real numbers with nonempty interior has Hausdorff dimension `1`. -/
theorem Set.Nonempty.dimH_eq_one_of_interior {s : Set ℝ≥0} (h : (interior s).Nonempty) :
    dimH s = 1 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨u, hxu, hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx))
  rw [← NNReal.isometry_coe.dimH_image]
  refine le_antisymm (Real.dimH_univ ▸ dimH_mono (subset_univ _)) ?_
  -- The image of `s` in `ℝ` contains the nondegenerate interval `[x, u]`.
  have hsub : Icc (x : ℝ) u ⊆ (↑) '' s := NNReal.image_coe_Icc x u ▸ image_mono hu
  have hIcc : dimH (Icc (x : ℝ) u) = 1 := by
    rw [Real.dimH_of_nonempty_interior (by simpa using hxu), Module.finrank_self, Nat.cast_one]
  exact hIcc ▸ dimH_mono hsub
