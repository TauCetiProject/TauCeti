/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Basic
public import TauCeti.Topology.MetricSpace.Hyperbolic.Basic
import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence

/-!
# Hyperbolicity and the Gromov–Hausdorff distance

If two nonempty compact metric spaces are at Gromov–Hausdorff distance `r` and one of them is
`δ`-hyperbolic, then the other is `(δ + 4r)`-hyperbolic. So, for each fixed `δ`, the
`δ`-hyperbolic spaces are closed under compact Gromov–Hausdorff limits. For `δ = 0` this says that
the four-point condition of real trees passes to the limit.

A compact space is always hyperbolic with its diameter as constant, so it is the constant `δ` that
carries the information here.

## Main results

* `Metric.IsHyperbolicWith.of_ghDist`: if `X` is `δ`-hyperbolic, then `Y` is
  `(δ + 4 d_GH(X, Y))`-hyperbolic.
* `Filter.Tendsto.isHyperbolicWith_of_ghDist`: a compact Gromov–Hausdorff limit of `δ`-hyperbolic
  spaces is `δ`-hyperbolic.
* `TauCeti.isClosed_setOf_isHyperbolicWith_ghSpace`: the classes of `δ`-hyperbolic spaces form a
  closed subset of the Gromov–Hausdorff space.
-/

public section

open Filter GromovHausdorff Metric TauCeti
open scoped Topology

/-- **Hyperbolicity is stable for the Gromov–Hausdorff distance.** If `X` is `δ`-hyperbolic, then
`Y` is hyperbolic with constant `δ + 4 d_GH(X, Y)`. -/
theorem Metric.IsHyperbolicWith.of_ghDist {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {δ : ℝ}
    (h : IsHyperbolicWith X δ) : IsHyperbolicWith Y (δ + 4 * ghDist X Y) := by
  obtain ⟨C, hC, hdist⟩ := exists_isCorrespondence_and_distortion_le_ofReal_two_mul_ghDist X Y
  choose f hf using (isCorrespondence_iff.1 hC).2
  have hd (y y' : Y) : |dist (f y) (f y') - dist y y'| ≤ 2 * ghDist X Y :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two ghDist_nonneg)).1
      ((ofReal_abs_dist_sub_dist_le_distortion (hf y) (hf y')).trans hdist)
  exact (h.of_abs_dist_sub_dist_le hd).mono (by linarith)

/-- A compact Gromov–Hausdorff limit of `δ`-hyperbolic spaces is `δ`-hyperbolic. It is enough that
the spaces are `δ`-hyperbolic frequently along the filter. -/
theorem Filter.Tendsto.isHyperbolicWith_of_ghDist {ι : Type*} {l : Filter ι} {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {δ : ℝ}
    (h : Tendsto (fun i ↦ ghDist (X i) Y) l (𝓝 0)) (hX : ∃ᶠ i in l, IsHyperbolicWith (X i) δ) :
    IsHyperbolicWith Y δ := by
  have hδ : Tendsto (fun i ↦ δ + 4 * ghDist (X i) Y) l (𝓝 δ) := by
    simpa only [mul_zero, add_zero] using (h.const_mul 4).const_add δ
  exact (isClosed_setOf_isHyperbolicWith Y).mem_of_frequently_of_tendsto
    (hX.mono fun _ hi ↦ hi.of_ghDist) hδ

namespace TauCeti

/-- The representative of the Gromov–Hausdorff class of `X` is `δ`-hyperbolic if and only if `X`
is. -/
@[simp]
theorem isHyperbolicWith_rep_toGHSpace_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {δ : ℝ} : IsHyperbolicWith (toGHSpace X).Rep δ ↔ IsHyperbolicWith X δ :=
  (toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 (toGHSpace X).toGHSpace_rep).some.isHyperbolicWith_iff

/-- For each `δ`, the classes of `δ`-hyperbolic spaces form a closed subset of the
Gromov–Hausdorff space. -/
theorem isClosed_setOf_isHyperbolicWith_ghSpace (δ : ℝ) :
    IsClosed {p : GHSpace | IsHyperbolicWith p.Rep δ} :=
  isClosed_iff_frequently.2 fun _ hp ↦
    (tendsto_nhds_iff_tendsto_ghDist_rep.1 tendsto_id).isHyperbolicWith_of_ghDist hp

end TauCeti
