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

A connected set with more than one point has dimension at least `1`, since its one-dimensional
Hausdorff measure is at least its diameter.

Mathlib computes the dimension of a set with nonempty interior in a finite-dimensional real normed
space (`Real.dimH_of_nonempty_interior`). The half-line `ℝ≥0`, the usual time set of a stochastic
process, is not such a space, but its subsets with nonempty interior have dimension `1` too.

The graph of a monotone real function has dimension at most `1`: reparametrized by `t + f t`, it is
the image of a set of real numbers under a `1`-Lipschitz map.

## Main results

* `TauCeti.dimH_eq_iSup_hausdorffMeasure_ne_zero`: the dimension as the supremum of the exponents
  of nonzero Hausdorff measure.
* `TauCeti.dimH_image_le_of_locally_holder_on_of_lt`: if `f` is locally Hölder on `s` of every
  exponent `γ` with `0 < γ < r`, then `dimH (f '' s) ≤ dimH s / r`.
* `IsPreconnected.one_le_dimH`: a preconnected set with two distinct points has dimension at least
  `1`.
* `Set.Nonempty.dimH_eq_one_of_interior`: a subset of `ℝ≥0` with nonempty interior has dimension
  `1`.
* `MonotoneOn.dimH_graphOn_le_one`: the graph of a function monotone on a set of real numbers has
  dimension at most `1`.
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

/-- The graph of a function that is monotone on a set of real numbers has Hausdorff dimension at
most `1`. -/
theorem MonotoneOn.dimH_graphOn_le_one {f : ℝ → ℝ} {s : Set ℝ} (hf : MonotoneOn f s) :
    dimH (s.graphOn f) ≤ 1 := by
  -- The graph is parametrized by `g t = t + f t`, injective on `s`, through a `1`-Lipschitz map.
  set g : ℝ → ℝ := fun t ↦ t + f t
  have hg : InjOn g s := StrictMonoOn.injOn fun a ha b hb hab ↦
    add_lt_add_of_lt_of_le hab (hf ha hb hab.le)
  set φ : ℝ → ℝ × ℝ := fun u ↦ (Function.invFunOn g s u, f (Function.invFunOn g s u))
  have hgraph : s.graphOn f = φ '' (g '' s) := by
    rw [image_image, graphOn]
    refine image_congr fun t ht ↦ ?_
    simp only [φ, hg.leftInvOn_invFunOn ht]
  have hφ : LipschitzOnWith 1 φ (g '' s) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    simp only [forall_mem_image, φ, NNReal.coe_one, one_mul]
    intro a ha b hb
    rw [hg.leftInvOn_invFunOn ha, hg.leftInvOn_invFunOn hb, Prod.dist_eq, Real.dist_eq,
      Real.dist_eq, Real.dist_eq]
    -- both coordinates move in the same direction, so each moves by at most the sum
    rcases le_total a b with hab | hab
    · have := hf ha hb hab
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      exact max_le (by linarith) (by linarith)
    · have := hf hb ha hab
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact max_le (by linarith) (by linarith)
  rw [hgraph]
  exact hφ.dimH_image_le.trans (Real.dimH_univ ▸ dimH_mono (subset_univ _))
