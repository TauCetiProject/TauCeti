/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Oscillation on intervals with nearby endpoints

Uniform continuity on a compact real interval controls the diameter of the image of a
subinterval when its endpoints move. The bound holds even when the perturbed interval is empty.
-/

public section

open Set

/-- For `F` continuous on `[a, b]` and `ε > 0`, there is `η > 0` such that for intervals with
endpoints in `[a, b]` and corresponding endpoints closer than `η`, the oscillation of `F` on
`[c, d]` is at most its oscillation on `[c', d']` plus `ε`, even when `[c', d']` is empty. -/
theorem ContinuousOn.exists_ediam_image_Icc_le_add {X : Type*} [PseudoMetricSpace X]
    {F : ℝ → X} {a b : ℝ} (hF : ContinuousOn F (Icc a b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > (0 : ℝ), ∀ c ∈ Icc a b, ∀ d ∈ Icc a b, ∀ c' ∈ Icc a b, ∀ d' ∈ Icc a b,
      |c' - c| < η → |d' - d| < η →
        Metric.ediam (F '' Icc c d) ≤ Metric.ediam (F '' Icc c' d') + ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) (ε / 2) (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, fun c hc d hd c' hc' d' hd' hcc hdd => ?_⟩
  rw [abs_sub_lt_iff] at hcc hdd
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hc.1 hd.2
  have hsub' : Icc c' d' ⊆ Icc a b := Icc_subset_Icc hc'.1 hd'.2
  have hU' : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ →
      edist (F x) (F y) ≤ ENNReal.ofReal (ε / 2) := fun x hx y hy hxy =>
    (edist_le_ofReal (half_pos hε).le).2 (hU x hx y hy (by rwa [Real.dist_eq])).le
  rcases le_or_gt c' d' with hcd' | hcd'
  · have hnear : F '' Icc c d ⊆ Metric.cthickening (ε / 2) (F '' Icc c' d') := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ Metric.thickening δ (Icc c' d') := by
        rw [Real.thickening_Icc hδ hcd']
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hx'
      exact Metric.mem_cthickening_of_edist_le _ _ _ _ (mem_image_of_mem F hy)
        (hU' x (hsub hx) y (hsub' hy) (by rwa [← Real.dist_eq]))
    refine (Metric.ediam_mono hnear).trans ?_
    have h := Metric.ediam_cthickening_le (s := F '' Icc c' d') (ε / 2).toNNReal
    rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (half_pos hε).le,
      two_mul, ← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves] at h
  · -- Here `[c, d]` has length less than `δ`.
    refine Metric.ediam_image_le_iff.2 fun s hs t ht => ?_
    refine (hU' s (hsub hs) t (hsub ht) ?_).trans
      ((ENNReal.ofReal_le_ofReal (half_le_self hε.le)).trans le_add_self)
    rw [abs_sub_lt_iff]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
