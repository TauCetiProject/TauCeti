/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.StoppingWords

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Counting stopping words by volume

Let `F : TauCeti.IFS ι E` be a similarity system (`TauCeti.IFS.IsSimilarity`) with finitely many
maps on a real normed space `E` of finite dimension `n`. Volume is the Hausdorff measure `μH[n]`,
which is a Haar measure and is multiplied by `r ^ n` under a similarity of ratio `r`.

Let `B` be a bounded set and assign to each word `w` a set `U w ⊆ B`, with volumes uniformly bounded
away from zero. The images of the sets `U w` under the stopping words `w` at a scale `ρ`
(`TauCeti.IFS.stoppingWords`) have volumes at least a constant times `ρ ^ n`, and those whose word
sends a point of `closure B` into a closed ball of radius `ρ` lie in a ball of radius
`(1 + diam B) * ρ`. So if the volumes of these images add up to at most the volume of their union,
their number is bounded, independently of the ball and of `ρ`
(`TauCeti.IFS.IsSimilarity.exists_card_le_of_sum_hausdorffMeasure_le`).

This is the counting step in the lower bounds for the Hausdorff measure of self-similar and
graph-directed sets under the open set condition, where the images are disjoint.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Lemma 2.2.5.
-/

public section

open Metric MeasureTheory Module Set
open scoped NNReal ENNReal

namespace TauCeti.IFS

/-- If the composite of a word of ratio at most `ρ` of a similarity system sends a point of the
closure of a bounded set `U` within distance `ρ` of `x`, it sends `U` into the closed ball of radius
`ρ * (1 + diam U)` about `x`. -/
private theorem IsSimilarity.wordMap_image_subset_closedBall {ι X : Type*} [MetricSpace X]
    {F : IFS ι X} {U : Set X} (hF : F.IsSimilarity)
    (hUb : Bornology.IsBounded U) {w : List ι} {ρ : ℝ≥0} (hw : F.wordRatio w ≤ ρ) {k x : X}
    (hk : k ∈ closure U) (hkx : dist (F.wordMap w k) x ≤ ρ) :
    F.wordMap w '' U ⊆ closedBall x (ρ * (1 + diam U)) := by
  rintro _ ⟨y, hy, rfl⟩
  have hyk : dist y k ≤ diam U :=
    diam_closure U ▸ dist_le_diam_of_mem hUb.closure (subset_closure hy) hk
  rw [mem_closedBall]
  calc dist (F.wordMap w y) x ≤ dist (F.wordMap w y) (F.wordMap w k) + dist (F.wordMap w k) x :=
        dist_triangle _ _ _
    _ = F.wordRatio w * dist y k + dist (F.wordMap w k) x := by rw [hF.dist_wordMap]
    _ ≤ ρ * diam U + ρ := by gcongr
    _ = ρ * (1 + diam U) := by ring

/-- **Counting lemma** (after Bishop and Peres, Lemma 2.2.5). Let `F` be a similarity system on a
space of dimension `n`, `B` a bounded set and `m ≠ 0`. There is a constant `N` such that, for every
`ρ > 0` and every point `x`, a finite set `T` of stopping words at scale `ρ` has at most `N`
elements if each of them sends a point of `closure B` within distance `ρ` of `x` and there are
subsets `U w` of `B` with `m ≤ μH[n] (U w)`, one for each word `w` of `T`, such that the measures of
their images under the words add up to at most the measure of the union of the images. The last
condition holds in particular if the images are measurable and pairwise disjoint. -/
theorem IsSimilarity.exists_card_le_of_sum_hausdorffMeasure_le {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {F : IFS ι E} [Nonempty ι] [Finite ι]
    (hF : F.IsSimilarity) {B : Set E} (hB : Bornology.IsBounded B) {m : ℝ≥0∞} (hm : m ≠ 0) :
    ∃ N : ℕ, ∀ ρ : ℝ≥0, 0 < ρ → ∀ (x : E) (T : Finset (List ι)) (U : List ι → Set E),
      (∀ w ∈ T, w ∈ F.stoppingWords ρ ∧ ∃ k ∈ closure B, dist (F.wordMap w k) x ≤ ρ) →
        (∀ w ∈ T, U w ⊆ B ∧ m ≤ μH[finrank ℝ E] (U w)) →
          ∑ w ∈ T, μH[finrank ℝ E] (F.wordMap w '' U w) ≤
            μH[finrank ℝ E] (⋃ w ∈ T, F.wordMap w '' U w) → T.card ≤ N := by
  set n := finrank ℝ E
  set c : ℝ≥0 := ⨅ i, F.ratio i
  have hc : 0 < c := F.iInf_ratio_pos
  have hA₀ : (c : ℝ≥0∞) ^ n * m ≠ 0 := mul_ne_zero (by simp [hc.ne']) hm
  have hV : ENNReal.ofReal ((1 + diam B) ^ n) * μH[n] (ball (0 : E) 1) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hV hA₀)
  refine ⟨N, fun ρ hρ x T U hT hU hsum ↦ Nat.cast_le (α := ℝ≥0∞) |>.1 (le_trans ?_ hN.le)⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl hA₀) (Or.inr hV)]
  -- Each image has volume at least `(ρ · c) ^ n · m`. Comparing volumes,
  -- `#T · (ρ · c) ^ n · m ≤ ((1 + diam B) · ρ) ^ n · vol (ball 0 1)`.
  have key : (ρ : ℝ≥0∞) ^ n * (T.card * ((c : ℝ≥0∞) ^ n * m)) ≤
      (ρ : ℝ≥0∞) ^ n * (ENNReal.ofReal ((1 + diam B) ^ n) * μH[n] (ball (0 : E) 1)) :=
    calc (ρ : ℝ≥0∞) ^ n * (T.card * ((c : ℝ≥0∞) ^ n * m))
        = ∑ _w ∈ T, ((ρ : ℝ≥0∞) * c) ^ n * m := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
          ring
      _ ≤ ∑ w ∈ T, μH[n] (F.wordMap w '' U w) := Finset.sum_le_sum fun w hw ↦ by
          rw [hF.hausdorffMeasure_wordMap_image (Nat.cast_nonneg n), ENNReal.rpow_natCast]
          gcongr
          · exact_mod_cast (mul_iInf_ratio_lt_wordRatio (hT w hw).1).le
          · exact (hU w hw).2
      _ ≤ μH[n] (⋃ w ∈ T, F.wordMap w '' U w) := hsum
      _ ≤ μH[n] (closedBall x (ρ * (1 + diam B))) := measure_mono <| iUnion₂_subset fun w hw ↦ by
          obtain ⟨hwρ, k, hk, hkx⟩ := hT w hw
          exact (image_mono (hU w hw).1).trans
            (hF.wordMap_image_subset_closedBall hB (mem_stoppingWords.1 hwρ).1 hk hkx)
      _ = (ρ : ℝ≥0∞) ^ n * (ENNReal.ofReal ((1 + diam B) ^ n) * μH[n] (ball (0 : E) 1)) := by
          rw [Measure.addHaar_closedBall _ _ (by positivity)]
          simp [n, mul_pow, ENNReal.ofReal_mul, ENNReal.ofReal_pow, mul_assoc]
  exact (ENNReal.mul_le_mul_iff_right (by simp [hρ.ne']) (by simp)).1 key

end TauCeti.IFS
