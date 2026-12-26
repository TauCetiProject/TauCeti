/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.SelfSimilarMeasure

import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.WordMass

/-!
# The natural measure of an attractor

Let `F : TauCeti.IFS ι X` be an iterated function system with finitely many maps on a metric space
`X` with its Borel σ-algebra, `K` an attractor of `F`, and `s` a real number. If
`∑ i, F.ratio i ^ s = 1`, the restriction of the `s`-dimensional Hausdorff measure to `K` is
self-similar with the weights `F.ratio i ^ s`. If moreover `μH[s] K ≠ 0`, every self-similar
probability measure with these weights is this restriction divided by `μH[s] K`. The maps need
not be similarities: the Lipschitz bounds `F.ratio i` suffice. In particular the bounds are attained
on the attractor: the image of `K` under a word `w` has measure `F.wordRatio w ^ s * μH[s] K`.

## Main statements

* `TauCeti.IFS.IsAttractor.isSelfSimilarMeasure_hausdorffMeasure_restrict`: if
  `∑ i, F.ratio i ^ s = 1`, then `(μH[s]).restrict K` is self-similar with the weights
  `F.ratio i ^ s`.
* `TauCeti.IFS.IsAttractor.hausdorffMeasure_wordMap_image`: if `∑ i, F.ratio i ^ s = 1`, then
  `μH[s] (F.wordMap w '' K) = F.wordRatio w ^ s * μH[s] K` for every word `w`.
* `TauCeti.IFS.IsSelfSimilarMeasure.eq_inv_smul_hausdorffMeasure_restrict`: a self-similar
  probability measure with the weights `F.ratio i ^ s` is `(μH[s] K)⁻¹ • (μH[s]).restrict K`
  when `μH[s] K ≠ 0`.

## Implementation notes

Write `ν = (μH[s]).restrict K` and `rᵢ = F.ratio i`. For a measurable set `A`, the set `A ∩ K` is
the union of the images `F i '' (F i ⁻¹' A ∩ K)`, and `F i` multiplies `s`-dimensional Hausdorff
measure by at most `rᵢ ^ s`. So `ν ≤ ∑ i, rᵢ ^ s • ν.map (F i)`. Both measures give `X` the finite
mass `μH[s] K`, since `∑ i, rᵢ ^ s = 1`, so they are equal. The uniqueness of self-similar
probability measures (`TauCeti.IFS.IsSelfSimilarMeasure.unique`) then identifies the normalised
restriction with every self-similar probability measure. Evaluated on `X`, the invariance equation
of a self-similar probability measure gives `∑ i, rᵢ ^ s = 1`, so that this is not a hypothesis of
the second statement.

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  5.3(1)(iii).
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Proposition 2.1.3(iii).
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti.IFS

variable {ι X : Type*} [MetricSpace X] [Fintype ι] {F : IFS ι X} {s : ℝ}

/-- The sum `∑ i, F.ratio i ^ s` is `1` in `ℝ≥0∞` exactly when it is `1` in `ℝ≥0`. -/
theorem sum_coe_ratio_rpow_eq_one_iff :
    ∑ i, (F.ratio i : ℝ≥0∞) ^ s = 1 ↔ ∑ i, F.ratio i ^ s = 1 := by
  simp_rw [← ENNReal.coe_rpow_of_ne_zero (F.ratio_ne_zero _)]
  norm_cast

variable [MeasurableSpace X] [BorelSpace X] {K : Set X}

/-- **The Hausdorff measure on an attractor is self-similar.** If `K` is an attractor of `F` and
`∑ i, F.ratio i ^ s = 1`, then the restriction of `μH[s]` to `K` is self-similar with the weights
`F.ratio i ^ s`. -/
theorem IsAttractor.isSelfSimilarMeasure_hausdorffMeasure_restrict (hK : F.IsAttractor K)
    (hs : ∑ i, F.ratio i ^ s = 1) :
    F.IsSelfSimilarMeasure (fun i ↦ (F.ratio i : ℝ≥0∞) ^ s) ((μH[s]).restrict K) := by
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  have hKm : MeasurableSet K := hK.isCompact.measurableSet
  have : IsFiniteMeasure ((μH[s]).restrict K) :=
    isFiniteMeasure_restrict.2 (hK.hausdorffMeasure_lt_top hs).ne
  -- The right side of the invariance equation, evaluated on a measurable set.
  have happly {A : Set X} (hA : MeasurableSet A) :
      (∑ i, (F.ratio i : ℝ≥0∞) ^ s • ((μH[s]).restrict K).map (F i)) A =
        ∑ i, (F.ratio i : ℝ≥0∞) ^ s * μH[s] (F i ⁻¹' A ∩ K) := by
    simp [Measure.map_apply (F.continuous _).measurable hA, Measure.restrict_apply' hKm]
  refine ⟨(Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.2 fun A hA ↦ ?_) ?_).symm⟩
  · -- `A ∩ K` is the union of the sets `F i '' (F i ⁻¹' A ∩ K)`.
    have hcover : A ∩ K = ⋃ i, F i '' (F i ⁻¹' A ∩ K) := by
      simp_rw [image_preimage_inter, ← inter_iUnion, hK.iUnion_image_eq]
    rw [happly hA, Measure.restrict_apply' hKm, hcover]
    exact (measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (F.lipschitz i).hausdorffMeasure_image_le hs₀ _)
  · rw [happly MeasurableSet.univ, Measure.restrict_apply_univ]
    simp only [preimage_univ, univ_inter]
    rw [← Finset.sum_mul, sum_coe_ratio_rpow_eq_one_iff.2 hs, one_mul]

/-- **The maps of a system scale the Hausdorff measure of its attractor.** If `K` is an attractor of
`F` and `∑ i, F.ratio i ^ s = 1`, then the image of `K` under a word `w` has `s`-dimensional
Hausdorff measure exactly `F.wordRatio w ^ s * μH[s] K`. The maps need not be similarities; for a
similarity system `TauCeti.IFS.IsSimilarity.hausdorffMeasure_wordMap_image` gives this for every set
and every dimension. -/
theorem IsAttractor.hausdorffMeasure_wordMap_image (hK : F.IsAttractor K)
    (hs : ∑ i, F.ratio i ^ s = 1) (w : List ι) :
    μH[s] (F.wordMap w '' K) = (F.wordRatio w : ℝ≥0∞) ^ s * μH[s] K := by
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  refine le_antisymm ((F.lipschitzWith_wordMap w).hausdorffMeasure_image_le hs₀ K) ?_
  have hw : (w.map fun i ↦ (F.ratio i : ℝ≥0∞) ^ s).prod = (F.wordRatio w : ℝ≥0∞) ^ s := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, ih, wordRatio_cons, ENNReal.coe_mul,
        ENNReal.mul_rpow_of_nonneg _ _ hs₀]
  have h := (hK.isSelfSimilarMeasure_hausdorffMeasure_restrict hs).prod_mul_le_measure_wordMap_image
    w K
  rwa [hw, Measure.restrict_apply_self,
    Measure.restrict_eq_self _ (hK.wordMap_image_subset w)] at h

/-- **The natural measure of an attractor** (Hutchinson 1981, 5.3(1)(iii)). If `K` is an attractor
of `F` with `μH[s] K ≠ 0`, then every probability measure `μ` with
`∑ i, F.ratio i ^ s • μ.map (F i) = μ` is the restriction of `μH[s]` to `K`, divided by
`μH[s] K`. The maps need not be similarities. -/
theorem IsSelfSimilarMeasure.eq_inv_smul_hausdorffMeasure_restrict {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : F.IsSelfSimilarMeasure (fun i ↦ (F.ratio i : ℝ≥0∞) ^ s) μ)
    (hK : F.IsAttractor K) (h : μH[s] K ≠ 0) :
    μ = (μH[s] K)⁻¹ • (μH[s]).restrict K := by
  have hs : ∑ i, F.ratio i ^ s = 1 := sum_coe_ratio_rpow_eq_one_iff.1 hμ.sum_eq_one
  have : IsProbabilityMeasure ((μH[s] K)⁻¹ • (μH[s]).restrict K) :=
    ⟨by simp [ENNReal.inv_mul_cancel h (hK.hausdorffMeasure_lt_top hs).ne]⟩
  exact hμ.unique ((hK.isSelfSimilarMeasure_hausdorffMeasure_restrict hs).smul _)

end TauCeti.IFS
