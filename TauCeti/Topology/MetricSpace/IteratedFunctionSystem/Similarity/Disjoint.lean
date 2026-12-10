/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.SelfSimilarMeasure
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Attractors of similarity systems with disjoint images

Let `F : TauCeti.IFS ι X` be a similarity system with finitely many maps on a metric space, `K` an
attractor of `F` whose images `F i '' K` are pairwise disjoint (the strong separation condition),
and `s` the real number with `∑ i, F.ratio i ^ s = 1`. Then `K` has positive `s`-dimensional
Hausdorff measure, in every metric space, and its Hausdorff dimension is `s`.

## Main statements

* `TauCeti.IFS.IsAttractor.exists_inter_subset_image`: if the `δ`-thickenings of the images
  `F i '' K` are pairwise disjoint, then a set of extended diameter less than `δ` meets `K` inside
  one image.
* `TauCeti.IFS.IsAttractor.hausdorffMeasure_pos_of_disjoint`: `0 < μH[s] K`.
* `TauCeti.IFS.IsAttractor.dimH_eq_of_disjoint`: `dimH K = s`.

## Implementation notes

Let `δ > 0` be a radius at which the thickenings of the images are pairwise disjoint, and `μ` the
self-similar probability measure with weights `F.ratio i ^ s`. The closure of a set `t` with
`ediam t < δ` meets `K` inside one image `F i '' K`, so
`μ (closure t) = F.ratio i ^ s * μ (F i ⁻¹' closure t)` and
`F.ratio i * ediam (F i ⁻¹' closure t) ≤ ediam t`. Induction on `n` gives
`δ ^ s * μ t ≤ ediam t ^ s + δ ^ s * (F.maxRatio ^ s) ^ n` for every set `t`, hence
`μ t ≤ δ ^ (-s) * ediam t ^ s`. The mass distribution principle
`MeasureTheory.Measure.measure_le_mul_hausdorffMeasure_of_le_mul_ediam_rpow` then gives
`1 = μ K ≤ δ ^ (-s) * μH[s] K`.

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713-747.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*.
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace TauCeti.IFS.IsAttractor

variable {ι X : Type*} [MetricSpace X] {F : IFS ι X} {K : Set X}

/-- If the `δ`-thickenings of the images `F i '' K` of an attractor `K` are pairwise disjoint,
then every set of extended diameter less than `δ` meets `K` inside one image `F i '' K`. -/
theorem exists_inter_subset_image (hK : F.IsAttractor K) {δ : ℝ}
    (hδ : Pairwise fun i j ↦ Disjoint (thickening δ (F i '' K)) (thickening δ (F j '' K)))
    {t : Set X} (ht : ediam t < ENNReal.ofReal δ) : ∃ i, t ∩ K ⊆ F i '' K := by
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 (pos_of_gt ht)
  have hmem (y : X) (hy : y ∈ K) : ∃ i, y ∈ F i '' K := mem_iUnion.1 (hK.iUnion_image_eq.ge hy)
  rcases (t ∩ K).eq_empty_or_nonempty with h | ⟨x, hxt, hxK⟩
  · obtain ⟨i⟩ := hK.nonempty_index
    exact ⟨i, by simp [h]⟩
  obtain ⟨i, hxi⟩ := hmem x hxK
  refine ⟨i, fun y ⟨hyt, hyK⟩ ↦ ?_⟩
  obtain ⟨j, hyj⟩ := hmem y hyK
  obtain rfl | hji := eq_or_ne j i
  · exact hyj
  exact (disjoint_left.1 (hδ hji) (self_subset_thickening hδ₀ _ hyj)
    ((mem_thickening_iff_exists_edist_lt _ y).2
      ⟨x, hxi, (edist_le_ediam_of_mem hyt hxt).trans_lt ht⟩)).elim

variable [Fintype ι]

section Measure

variable [MeasurableSpace X] [BorelSpace X]

/-- Let `F` be a similarity system, `K` an attractor of `F` whose images `F i '' K` have pairwise
disjoint `δ`-thickenings, and `μ` a self-similar probability measure with weights
`F.ratio i ^ s`. Then `δ ^ s * μ t ≤ ediam t ^ s + δ ^ s * (F.maxRatio ^ s) ^ n` for every set `t`
and every `n`. -/
private theorem rpow_mul_measure_le_add (hK : F.IsAttractor K) (hF : F.IsSimilarity) {s : ℝ}
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : F.IsSelfSimilarMeasure (fun i ↦ (F.ratio i : ℝ≥0∞) ^ s) μ) {δ : ℝ}
    (hδ : Pairwise fun i j ↦ Disjoint (thickening δ (F i '' K)) (thickening δ (F j '' K)))
    (n : ℕ) (t : Set X) :
    ENNReal.ofReal δ ^ s * μ t ≤
      ediam t ^ s + ENNReal.ofReal δ ^ s * ((F.maxRatio : ℝ≥0∞) ^ s) ^ n := by
  -- The weights sum to `1`, so `s` solves the Moran equation and is nonnegative.
  have hs : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one <| by
    have h := hμ.sum_eq_one
    simp only [← ENNReal.coe_rpow_of_ne_zero (F.ratio_ne_zero _)] at h
    exact_mod_cast h
  induction n generalizing t with
  | zero =>
    calc ENNReal.ofReal δ ^ s * μ t ≤ ENNReal.ofReal δ ^ s * 1 := by gcongr; exact prob_le_one
      _ ≤ _ := by simp
  | succ n ih =>
    rcases le_or_gt (ENNReal.ofReal δ) (ediam t) with hδt | hδt
    · calc ENNReal.ofReal δ ^ s * μ t ≤ ENNReal.ofReal δ ^ s * 1 := by gcongr; exact prob_le_one
        _ ≤ ediam t ^ s := by rw [mul_one]; exact ENNReal.rpow_le_rpow hδt hs
        _ ≤ _ := le_self_add
    have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 (pos_of_gt hδt)
    obtain ⟨i, hi⟩ := hK.exists_inter_subset_image hδ (t := closure t) (by rwa [ediam_closure])
    have hμt := hK.measure_eq_mul_map_apply hμ (fun j hj ↦ (hδ hj.symm).mono
      (self_subset_thickening hδ₀ _) (self_subset_thickening hδ₀ _)) hi
    rw [Measure.map_apply (F.continuous i).measurable isClosed_closure.measurableSet] at hμt
    have hdiam : (F.ratio i : ℝ≥0∞) * ediam (F i ⁻¹' closure t) ≤ ediam t :=
      (hF.ediam_image i _).symm.le.trans
        ((ediam_mono (image_preimage_subset _ _)).trans (ediam_closure t).le)
    have hp : (F.ratio i : ℝ≥0∞) ^ s ≤ (F.maxRatio : ℝ≥0∞) ^ s :=
      ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 (F.ratio_le_maxRatio i)) hs
    calc ENNReal.ofReal δ ^ s * μ t ≤ ENNReal.ofReal δ ^ s * μ (closure t) := by
          gcongr
          exact subset_closure
      _ = (F.ratio i : ℝ≥0∞) ^ s * (ENNReal.ofReal δ ^ s * μ (F i ⁻¹' closure t)) := by
          rw [hμt, mul_left_comm]
      _ ≤ (F.ratio i : ℝ≥0∞) ^ s * (ediam (F i ⁻¹' closure t) ^ s +
          ENNReal.ofReal δ ^ s * ((F.maxRatio : ℝ≥0∞) ^ s) ^ n) := by
          gcongr
          exact ih _
      _ = ((F.ratio i : ℝ≥0∞) * ediam (F i ⁻¹' closure t)) ^ s +
          (F.ratio i : ℝ≥0∞) ^ s * (ENNReal.ofReal δ ^ s * ((F.maxRatio : ℝ≥0∞) ^ s) ^ n) := by
          rw [mul_add, ENNReal.mul_rpow_of_nonneg _ _ hs]
      _ ≤ ediam t ^ s +
          (F.maxRatio : ℝ≥0∞) ^ s * (ENNReal.ofReal δ ^ s * ((F.maxRatio : ℝ≥0∞) ^ s) ^ n) :=
          add_le_add (ENNReal.rpow_le_rpow hdiam hs) (mul_le_mul_of_nonneg_right hp zero_le)
      _ = ediam t ^ s + ENNReal.ofReal δ ^ s * ((F.maxRatio : ℝ≥0∞) ^ s) ^ (n + 1) := by ring

/-- **Positive Hausdorff measure under strong separation.** Let `F` be a similarity system with
finitely many maps, `K` an attractor of `F` whose images `F i '' K` are pairwise disjoint, and `s`
the real number with `∑ i, F.ratio i ^ s = 1`. Then `0 < μH[s] K`, in every metric space. -/
theorem hausdorffMeasure_pos_of_disjoint (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (hd : Pairwise fun i j ↦ Disjoint (F i '' K) (F j '' K)) {s : ℝ}
    (hs : ∑ i, F.ratio i ^ s = 1) : 0 < μH[s] K := by
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  rcases hs₀.eq_or_lt with rfl | hs₀'
  · obtain ⟨x, hx⟩ := hK.nonempty
    calc (0 : ℝ≥0∞) < 1 := one_pos
      _ = μH[0] {x} := (Measure.hausdorffMeasure_zero_singleton x).symm
      _ ≤ μH[0] K := measure_mono (singleton_subset_iff.2 hx)
  have hp : ∑ i, (F.ratio i : ℝ≥0∞) ^ s = 1 := by
    have h := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hs
    push_cast [ENNReal.coe_rpow_of_nonneg _ hs₀] at h
    exact h
  obtain ⟨μ, ⟨hμp, hμ⟩, -⟩ := hK.existsUnique_isSelfSimilarMeasure hp
  -- A common radius `δ > 0` of pairwise disjoint thickenings of the images.
  obtain ⟨δ, hδ₀, hδd⟩ := exists_thickenings_pairwiseDisjoint _
    (fun i ↦ hK.isCompact.image (F.continuous i)) hd
  have h0 : ENNReal.ofReal δ ^ s ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hδ₀) ENNReal.ofReal_ne_top).ne'
  have htop : ENNReal.ofReal δ ^ s ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hs₀ ENNReal.ofReal_ne_top
  have hq : Tendsto (fun n : ℕ ↦ ((F.maxRatio : ℝ≥0∞) ^ s) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.rpow_lt_one (ENNReal.coe_lt_one_iff.2 F.maxRatio_lt_one) hs₀')
  -- The mass bound `μ t ≤ δ ^ (-s) * ediam t ^ s` for every set `t`, as the limit `n → ∞`.
  have hbd (t : Set X) : μ t ≤ (ENNReal.ofReal δ ^ s)⁻¹ * ediam t ^ s := by
    rw [← ENNReal.mul_le_iff_le_inv h0 htop]
    have hlim : Tendsto (fun n : ℕ ↦ ediam t ^ s +
        ENNReal.ofReal δ ^ s * ((F.maxRatio : ℝ≥0∞) ^ s) ^ n) atTop (𝓝 (ediam t ^ s)) := by
      simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hq (Or.inr htop))
    exact ge_of_tendsto' hlim fun n ↦ rpow_mul_measure_le_add hK hF hμ hδd n t
  have hle := Measure.measure_le_mul_hausdorffMeasure_of_le_mul_ediam_rpow μ
    (ENNReal.inv_ne_zero.2 htop) (ENNReal.inv_ne_top.2 h0) (A := K)
    fun _ _ ↦ ⟨1, one_pos, fun t _ _ ↦ hbd t⟩
  rw [hK.measure_eq_one hμ] at hle
  exact pos_iff_ne_zero.2 fun h ↦ by simp [h] at hle

end Measure

/-- **Hausdorff dimension under strong separation.** Let `F` be a similarity system with finitely
many maps, `K` an attractor of `F` whose images `F i '' K` are pairwise disjoint, and `s` the real
number with `∑ i, F.ratio i ^ s = 1`. Then the Hausdorff dimension of `K` is `s`. -/
theorem dimH_eq_of_disjoint (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (hd : Pairwise fun i j ↦ Disjoint (F i '' K) (F j '' K)) {s : ℝ}
    (hs : ∑ i, F.ratio i ^ s = 1) : dimH K = ENNReal.ofReal s := by
  borelize X
  have h₀ := (hK.hausdorffMeasure_pos_of_disjoint hF hd hs).ne'
  have h₁ := (hK.hausdorffMeasure_lt_top hs).ne
  rw [← Real.coe_toNNReal s (NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs)] at h₀ h₁
  exact dimH_of_hausdorffMeasure_ne_zero_ne_top h₀ h₁

end TauCeti.IFS.IsAttractor
