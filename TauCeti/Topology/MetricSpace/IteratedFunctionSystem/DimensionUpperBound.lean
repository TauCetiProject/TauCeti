/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.StoppingWords

import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Upper bounds for the dimensions of an attractor

Let `F : TauCeti.IFS ι X` be an iterated function system with finitely many maps, `K` an attractor
of `F` and `s` a real number with `∑ i, F.ratio i ^ s = 1`. No similarity or separation is assumed:
the maps are arbitrary contractions with Lipschitz bounds `F.ratio i`. Then the upper box-counting
dimension of `K` is at most `s` (`TauCeti.IFS.IsAttractor.upperBoxDim_le`), and so is its Hausdorff
dimension (`TauCeti.IFS.IsAttractor.dimH_le`); its `s`-dimensional Hausdorff measure is at most
`(diam K) ^ s` (`TauCeti.IFS.IsAttractor.hausdorffMeasure_le`), hence finite.

For the box-counting dimension, the images of `K` under the stopping words at scale `ρ`
(`TauCeti.IFS.stoppingWords`) cover `K` by sets of diameter at most `ρ · diam K`
(`TauCeti.IFS.IsAttractor.coveringNumber_le_encard_stoppingWords`), and there are at most
`(ρ · min rᵢ)^(-s)` of them (`TauCeti.IFS.encard_stoppingWords_le`), so that
`N(ρ · diam K, K) ≤ (ρ · min rᵢ)^(-s)`. For the Hausdorff measure, the
images of `K` under the words of length `n` cover `K` by sets of diameter at most
`(max rᵢ)ⁿ · diam K` with `∑ (diam)^s ≤ (diam K)^s`.

For a similarity system under the open set condition the dimension bounds are attained (the
theorem of Moran and Hutchinson): `s` is then the Hausdorff dimension and both box-counting
dimensions of `K`, and `0 < μH[s] K`.

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  5.1(4)(i).
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, proof of Theorem 2.2.2(ii).
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace TauCeti.IFS.IsAttractor

variable {ι X : Type*} [MetricSpace X] {F : IFS ι X} {K : Set X}

/-- For `0 < ρ < 1`, the covering number of an attractor `K` at a radius `ε ≥ ρ · diam K` is at
most the number of stopping words at scale `ρ`, whose images cover `K`. -/
theorem coveringNumber_le_encard_stoppingWords [Finite ι] (hK : F.IsAttractor K) {ρ ε : ℝ≥0}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hε : ρ * ediam K ≤ ε) :
    coveringNumber ε K ≤ (F.stoppingWords ρ).encard :=
  coveringNumber_le_encard_of_subset_biUnion (hK.iUnion_stoppingWords_image_eq hρ₀ hρ₁).ge
    fun w hw ↦ (F.ediam_wordMap_image_le w K).trans <| by
      grw [ENNReal.coe_le_coe.2 (mem_stoppingWords.1 hw).1]
      exact hε

/-- **Upper bound for the box-counting dimension of an attractor.** If `K` is an attractor of a
system with finitely many maps and `∑ i, F.ratio i ^ s = 1`, then the upper box-counting dimension
of `K` is at most `s` (Hutchinson 1981, 5.1(4)(i)). -/
theorem upperBoxDim_le [Fintype ι] (hK : F.IsAttractor K) {s : ℝ}
    (hs : ∑ i, F.ratio i ^ s = 1) : upperBoxDim K ≤ ENNReal.ofReal s := by
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  have : Nonempty ι := hK.nonempty_index
  rcases eq_or_ne (ediam K) 0 with hD | hD
  · rw [(ediam_eq_zero_iff.1 hD).finite.upperBoxDim_eq_zero]
    exact zero_le
  -- `D = diam K` and `c = min rᵢ`; the covering number at radius `ε < D` is at most
  -- `(ε / D · c)^(-s) = (D / c)^s · ε^(-s)`.
  set D : ℝ≥0 := (ediam K).toNNReal
  have hDK : (D : ℝ≥0∞) = ediam K := ENNReal.coe_toNNReal hK.isCompact.isBounded.ediam_ne_top
  have hD₀ : 0 < D := ENNReal.coe_pos.1 (hDK ▸ pos_iff_ne_zero.2 hD)
  have hc := F.iInf_ratio_pos
  set c := ⨅ i, F.ratio i
  refine (upperBoxDim_le_of_eventually_le_mul (C := ((D / c : ℝ≥0) : ℝ≥0∞) ^ s)
    (ENNReal.rpow_ne_top_of_nonneg hs₀ ENNReal.coe_ne_top) ?_).trans_eq
    (ENNReal.ofNNReal_toNNReal s)
  filter_upwards [Ioo_mem_nhdsGT hD₀] with ε ⟨hε₀, hεD⟩
  have hρ₀ : 0 < ε / D := div_pos hε₀ hD₀
  have hρ₁ : ε / D < 1 := (div_lt_one hD₀).2 hεD
  have hρε : ((ε / D : ℝ≥0) : ℝ≥0∞) * ediam K ≤ ε := by
    rw [← hDK, ← ENNReal.coe_mul, div_mul_cancel₀ _ hD₀.ne']
  calc (coveringNumber ε K : ℝ≥0∞) ≤ (F.stoppingWords (ε / D)).encard :=
        ENat.toENNReal_le.2 (hK.coveringNumber_le_encard_stoppingWords hρ₀ hρ₁ hρε)
    _ ≤ (((ε / D * c)⁻¹ ^ s : ℝ≥0) : ℝ≥0∞) := encard_stoppingWords_le hs
    _ = ((D / c : ℝ≥0) : ℝ≥0∞) ^ s * (ε : ℝ≥0∞)⁻¹ ^ (s.toNNReal : ℝ) := by
        -- The identity in `ℝ≥0`, then moved to `ℝ≥0∞` using `0 ≤ s` and `ε ≠ 0`.
        have h : (ε / D * c)⁻¹ ^ s = (D / c) ^ s * ε⁻¹ ^ s := by
          rw [← NNReal.mul_rpow]
          congr 1
          field_simp
        rw [Real.coe_toNNReal _ hs₀, h]
        simp [ENNReal.coe_rpow_of_nonneg _ hs₀, ENNReal.coe_inv hε₀.ne']

/-- **Upper bound for the Hausdorff measure of an attractor.** If `K` is an attractor of a system
with finitely many maps and `∑ i, F.ratio i ^ s = 1`, then `μH[s] K ≤ (diam K) ^ s`
(Hutchinson 1981, 5.1(4)(i)). -/
theorem hausdorffMeasure_le [Fintype ι] [MeasurableSpace X] [BorelSpace X]
    (hK : F.IsAttractor K) {s : ℝ} (hs : ∑ i, F.ratio i ^ s = 1) :
    μH[s] K ≤ ediam K ^ s := by
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  -- The images of `K` under the words of length `n` cover `K`.
  have hcover (n : ℕ) : K ⊆ ⋃ v : Fin n → ι, F.wordMap (List.ofFn v) '' K := fun x hx ↦ by
    obtain ⟨w, rfl, hxw⟩ := hK.exists_mem_wordMap_image hx n
    exact mem_iUnion.2 ⟨w.get, by rwa [List.ofFn_get]⟩
  have hdiam (n : ℕ) (v : Fin n → ι) :
      ediam (F.wordMap (List.ofFn v) '' K) ≤ F.maxRatio ^ n * ediam K := by
    grw [F.ediam_wordMap_image_le, F.wordRatio_le_maxRatio_pow, List.length_ofFn,
      ENNReal.coe_pow]
  have hlim : Tendsto (fun n : ℕ ↦ (F.maxRatio : ℝ≥0∞) ^ n * ediam K) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.coe_lt_one_iff.2 F.maxRatio_lt_one)) (Or.inr hK.isCompact.isBounded.ediam_ne_top)
  -- Each of these covers has `∑ (diam)^s ≤ ∑ (r_w · diam K)^s = (diam K)^s`.
  have hsum (n : ℕ) :
      ∑ v : Fin n → ι, ediam (F.wordMap (List.ofFn v) '' K) ^ s ≤ ediam K ^ s :=
    calc ∑ v : Fin n → ι, ediam (F.wordMap (List.ofFn v) '' K) ^ s
        ≤ ∑ v : Fin n → ι, ((F.wordRatio (List.ofFn v) : ℝ≥0∞) * ediam K) ^ s :=
          Finset.sum_le_sum fun v _ ↦ ENNReal.rpow_le_rpow (F.ediam_wordMap_image_le _ K) hs₀
      _ = ((∑ v : Fin n → ι, F.wordRatio (List.ofFn v) ^ s : ℝ≥0) : ℝ≥0∞) * ediam K ^ s := by
          simp_rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul, ENNReal.mul_rpow_of_nonneg _ _ hs₀,
            ENNReal.coe_rpow_of_nonneg _ hs₀]
      _ = ediam K ^ s := by rw [F.sum_wordRatio_ofFn_rpow, hs, one_pow, ENNReal.coe_one, one_mul]
  calc μH[s] K ≤ liminf (fun n ↦ ∑ v : Fin n → ι, ediam (F.wordMap (List.ofFn v) '' K) ^ s) atTop :=
        Measure.hausdorffMeasure_le_liminf_sum s K _ hlim _ (Eventually.of_forall hdiam)
          (Eventually.of_forall hcover)
    _ ≤ ediam K ^ s := (liminf_le_liminf (Eventually.of_forall hsum)).trans_eq (liminf_const _)

/-- If `K` is an attractor of a system with finitely many maps and `∑ i, F.ratio i ^ s = 1`, then
the `s`-dimensional Hausdorff measure of `K` is finite. -/
theorem hausdorffMeasure_lt_top [Fintype ι] [MeasurableSpace X] [BorelSpace X]
    (hK : F.IsAttractor K) {s : ℝ} (hs : ∑ i, F.ratio i ^ s = 1) : μH[s] K < ∞ :=
  (hK.hausdorffMeasure_le hs).trans_lt (ENNReal.rpow_lt_top_of_nonneg
    (NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs) hK.isCompact.isBounded.ediam_ne_top)

/-- If `K` is an attractor of a system with finitely many maps and `∑ i, F.ratio i ^ s = 1`, then
the Hausdorff dimension of `K` is at most `s`. -/
theorem dimH_le [Fintype ι] (hK : F.IsAttractor K) {s : ℝ} (hs : ∑ i, F.ratio i ^ s = 1) :
    dimH K ≤ ENNReal.ofReal s :=
  (dimH_le_upperBoxDim K).trans (hK.upperBoxDim_le hs)

end TauCeti.IFS.IsAttractor
