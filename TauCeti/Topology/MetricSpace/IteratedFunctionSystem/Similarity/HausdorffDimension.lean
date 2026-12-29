/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.OpenSetCondition
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CodingMap
import TauCeti.Probability.ProductMeasure
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound

/-!
# The theorem of Moran and Hutchinson

Let `F : TauCeti.IFS ι E` be a similarity system (`TauCeti.IFS.IsSimilarity`) with finitely many
maps on a finite-dimensional real normed space `E`, satisfying the open set condition
(`TauCeti.IFS.OpenSetCondition`), let `K` be an attractor of `F`, and let `s` be a real number with
`∑ i, F.ratio i ^ s = 1`. Then `K` has positive `s`-dimensional Hausdorff measure
(`TauCeti.IFS.IsAttractor.hausdorffMeasure_pos_of_openSetCondition`), and its Hausdorff dimension
and both box-counting dimensions equal `s` (`TauCeti.IFS.IsAttractor.dimH_eq_of_openSetCondition`,
`TauCeti.IFS.IsAttractor.lowerBoxDim_eq_of_openSetCondition`,
`TauCeti.IFS.IsAttractor.upperBoxDim_eq_of_openSetCondition`). The upper bounds hold for every
system (`TauCeti.IFS.IsAttractor.upperBoxDim_le`); this file supplies the lower bound.

The proof follows Hutchinson and Bishop and Peres. The open set condition holds with a bounded open
set `U` whose closure contains `K`. Volume is the Hausdorff measure `μH[n]`, `n = dim E`, which is a
Haar measure and is multiplied by `r ^ n` under a similarity of ratio `r`. For `0 < ρ < 1` the
images of `U` under the stopping words at scale `ρ` (`TauCeti.IFS.stoppingWords`) are pairwise
disjoint and each has volume at least `(ρ · min rᵢ) ^ n` times that of `U`, while those whose image
of `K` meets a closed ball of radius `ρ` lie in a ball of radius `(1 + diam U) · ρ`. So at most a
constant number of them meet the ball, independently of its centre and of `ρ` (Bishop and Peres,
Lemma 2.2.5). The count needs only that the volumes of the images add up to at most the volume of
their union, and `U` may depend on the word as long as it stays in one bounded set and its volume is
uniformly bounded away from zero; it is stated in that form in
`TauCeti.IFS.IsSimilarity.exists_card_le_of_sum_hausdorffMeasure_le`.

The measure is the image under a coding map of the product measure on `ℕ → ι` with marginal
weights `rᵢ ^ s`; it gives `K` mass one. The sequences whose stopping word has an image of `K`
meeting a closed ball of radius `ρ` cover the preimage of the ball, and their cylinders have mass
`r_w ^ s ≤ ρ ^ s`, so the ball has mass at most a constant times `ρ ^ s`. The mass distribution
principle (`MeasureTheory.Measure.measure_le_mul_hausdorffMeasure`) then bounds `μH[s] K` from
below.

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  5.3(1).
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Theorem 2.2.2 and
  Lemma 2.2.5.
-/

public section

open Filter Function Metric MeasureTheory Module Set Topology
open scoped NNReal ENNReal

namespace TauCeti.IFS

section Metric

variable {ι X : Type*} [MetricSpace X] {F : IFS ι X} {K U : Set X}

/-- If the composite of a word of ratio at most `ρ` of a similarity system sends a point of the
closure of a bounded set `U` within distance `ρ` of `x`, it sends `U` into the closed ball of radius
`ρ * (1 + diam U)` about `x`. -/
private theorem IsSimilarity.wordMap_image_subset_closedBall (hF : F.IsSimilarity)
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

variable [MeasurableSpace ι] {s : ℝ} {P : Measure ι}
  [IsProbabilityMeasure P]

/-- Under the product of a probability measure on `ι` giving each `i` mass `F.ratio i ^ s`, the
sequences beginning with a word `w` have mass `F.wordRatio w ^ s`. -/
private theorem infinitePi_wordCylinder_eq_wordRatio_rpow (hP : ∀ i, P {i} = (F.ratio i ^ s : ℝ≥0))
    (w : List ι) :
    Measure.infinitePi (fun _ : ℕ ↦ P) (PiNat.wordCylinder w) = (F.wordRatio w ^ s : ℝ≥0) := by
  simp only [infinitePi_wordCylinder, hP, F.wordRatio_rpow w s]
  exact (congrArg List.prod (List.map_map ..)).symm.trans
    (map_list_prod ENNReal.ofNNRealHom _).symm

/-- Let `π` be a coding map and `P` the probability measure on `ι` giving each `i` mass
`F.ratio i ^ s`. If at most `C` stopping words at each scale `ρ` send a point of the attractor
within distance `ρ` of a point `x`, then the image under `π` of the product measure `P ^ ℕ` gives
every closed ball of radius `r < 1` mass at most `C * r ^ s`. -/
private theorem IsCodingMap.map_infinitePi_closedBall_le [Finite ι] [TopologicalSpace ι]
    [MeasurableSpace X] [BorelSpace X] {π : (ℕ → ι) → X} (hπ : F.IsCodingMap π)
    (hπm : Measurable π) (hK : F.IsAttractor K) (hs₀ : 0 ≤ s)
    (hP : ∀ i, P {i} = (F.ratio i ^ s : ℝ≥0)) {C : ℝ≥0∞}
    (hC : ∀ ρ : ℝ≥0, 0 < ρ → ∀ (x : X) (T : Finset (List ι)),
      (∀ w ∈ T, w ∈ F.stoppingWords ρ ∧ ∃ k ∈ K, dist (F.wordMap w k) x ≤ ρ) →
        (T.card : ℝ≥0∞) ≤ C)
    (x : X) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    (Measure.infinitePi fun _ : ℕ ↦ P).map π (closedBall x r) ≤ C * ENNReal.ofReal r ^ s := by
  set ρ := r.toNNReal
  have hρ₀ : 0 < ρ := Real.toNNReal_pos.2 hr₀
  have hρ₁ : ρ < 1 := Real.toNNReal_lt_one.2 hr₁
  have hρr : (ρ : ℝ) = r := Real.coe_toNNReal _ hr₀.le
  have hρe : (ρ : ℝ≥0∞) = ENNReal.ofReal r := by rw [← hρr, ENNReal.ofReal_coe_nnreal]
  have hSfin : {w | w ∈ F.stoppingWords ρ ∧ ∃ k ∈ K, dist (F.wordMap w k) x ≤ ρ}.Finite :=
    (F.finite_stoppingWords ρ).subset fun w hw ↦ hw.1
  -- A sequence coding a point of the ball begins with a stopping word whose image of `K` meets it.
  have hcover : π ⁻¹' closedBall x r ⊆ ⋃ w ∈ hSfin.toFinset, PiNat.wordCylinder w := by
    intro ω hω
    obtain ⟨w, ⟨hw, hwω⟩, -⟩ := existsUnique_ofFn_mem_stoppingWords (F := F) hρ₀ hρ₁ ω
    have hωw : ω ∈ PiNat.wordCylinder (List.ofFn fun k : Fin w.length ↦ ω k) := by
      rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
      exact PiNat.self_mem_cylinder ω _
    have hπω := hπ.apply_eq_wordMap ω w.length
    rw [hwω] at hπω hωw
    refine mem_iUnion₂.2 ⟨w, hSfin.mem_toFinset.2
      ⟨hw, _, hπ.apply_mem hK fun m ↦ ω (m + w.length), ?_⟩, hωw⟩
    rw [← hπω, hρr]
    exact hω
  calc (Measure.infinitePi fun _ : ℕ ↦ P).map π (closedBall x r)
      = Measure.infinitePi (fun _ : ℕ ↦ P) (π ⁻¹' closedBall x r) :=
        Measure.map_apply hπm isClosed_closedBall.measurableSet
    _ ≤ ∑ w ∈ hSfin.toFinset, Measure.infinitePi (fun _ : ℕ ↦ P) (PiNat.wordCylinder w) :=
        (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _w ∈ hSfin.toFinset, ((ρ ^ s : ℝ≥0) : ℝ≥0∞) := Finset.sum_le_sum fun w hw ↦
        (infinitePi_wordCylinder_eq_wordRatio_rpow hP w).le.trans (ENNReal.coe_le_coe.2
          (NNReal.rpow_le_rpow (mem_stoppingWords.1 (hSfin.mem_toFinset.1 hw).1).1 hs₀))
    _ = hSfin.toFinset.card * ENNReal.ofReal r ^ s := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.coe_rpow_of_nonneg _ hs₀, hρe]
    _ ≤ C * ENNReal.ofReal r ^ s := by
        gcongr
        exact hC ρ hρ₀ x _ fun w hw ↦ hSfin.mem_toFinset.1 hw

end Metric

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : IFS ι E} {K U : Set E}

section Borel

variable [MeasurableSpace E] [BorelSpace E]

/-- **Counting lemma** (after Bishop and Peres, Lemma 2.2.5). Let `F` be a similarity system on a
space of dimension `n`, `B` a bounded set and `m ≠ 0`. There is a constant `N` such that, for every
`ρ > 0` and every point `x`, a finite set `T` of stopping words at scale `ρ` has at most `N`
elements if each of them sends a point of `closure B` within distance `ρ` of `x` and there are
subsets `U w` of `B` with `m ≤ μH[n] (U w)`, one for each word `w` of `T`, such that the measures of
their images under the words add up to at most the measure of the union of the images. The last
condition holds in particular if the images are measurable and pairwise disjoint. -/
theorem IsSimilarity.exists_card_le_of_sum_hausdorffMeasure_le [Nonempty ι] [Finite ι]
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

/-- For a similarity system and a bounded open set `U` witnessing the open set condition with
`K ⊆ closure U`, there is a constant `N` such that, for every `ρ > 0` and every point `x`, at most
`N` stopping words at scale `ρ` send a point of `K` within distance `ρ` of `x`. -/
private theorem exists_card_le_of_openSetCondition [Nonempty ι] [Finite ι] (hF : F.IsSimilarity)
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hU₀ : U.Nonempty) (hKU : K ⊆ closure U)
    (hU : ∀ i, MapsTo (F i) U U) (hdisj : Pairwise (Disjoint on fun i ↦ F i '' U)) :
    ∃ N : ℕ, ∀ ρ : ℝ≥0, 0 < ρ → ∀ (x : E) (T : Finset (List ι)),
      (∀ w ∈ T, w ∈ F.stoppingWords ρ ∧ ∃ k ∈ K, dist (F.wordMap w k) x ≤ ρ) → T.card ≤ N := by
  obtain ⟨N, hN⟩ := hF.exists_card_le_of_sum_hausdorffMeasure_le hUb
    (hUo.measure_ne_zero μH[finrank ℝ E] hU₀)
  refine ⟨N, fun ρ hρ x T hT ↦ hN ρ hρ x T (fun _ ↦ U)
    (fun w hw ↦ ⟨(hT w hw).1, (hT w hw).2.imp fun k hk ↦ ⟨hKU hk.1, hk.2⟩⟩)
    (fun _ _ ↦ ⟨Subset.rfl, le_rfl⟩) ?_⟩
  -- The images of `U` under the words of `T` are pairwise disjoint and measurable, as injective
  -- continuous images of an open set.
  exact (measure_biUnion_finset
    ((pairwiseDisjoint_stoppingWords_wordMap_image (fun i ↦ (hF.injective i).injOn) hU hdisj
      ρ).subset fun w hw ↦ (hT w hw).1)
    fun w _ ↦ hUo.measurableSet.image_of_continuousOn_injOn
      (F.lipschitzWith_wordMap w).continuous.continuousOn
      (F.wordMap_injective hF.injective w).injOn).ge

/-- The ball estimate behind the theorem of Moran and Hutchinson: under its hypotheses there is a
measure giving the attractor mass one and every closed ball of radius `r < 1` mass at most a
constant times `r ^ s`. -/
private theorem IsAttractor.exists_measure_closedBall_le [Fintype ι] (hK : F.IsAttractor K)
    (hF : F.IsSimilarity) (h : F.OpenSetCondition) {s : ℝ} (hs : ∑ i, F.ratio i ^ s = 1) :
    ∃ μ : Measure E, μ K = 1 ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (x : E) (r : ℝ), 0 < r → r < 1 → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s := by
  have : Nonempty ι := hK.nonempty_index
  obtain ⟨U, hUo, hUb, hKU, hU, hdisj⟩ := hK.exists_isBounded_of_openSetCondition h
  obtain ⟨N, hcount⟩ := exists_card_le_of_openSetCondition hF hUo hUb
    (closure_nonempty_iff.1 (hK.nonempty.mono hKU)) hKU hU hdisj
  -- The image under a coding map of the product measure on `ℕ → ι` with marginal weights
  -- `F.ratio i ^ s`; every subset of the finite discrete type `ι` is measurable.
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have : OpensMeasurableSpace ι :=
    ⟨MeasurableSpace.generateFrom_le fun t _ ↦ t.to_countable.measurableSet⟩
  obtain ⟨π, hπ⟩ := hK.exists_isCodingMap
  have hπm : Measurable π := hπ.continuous.measurable
  have hp : ∑ i, ((F.ratio i ^ s : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofNNReal_finsetSum, hs, ENNReal.coe_one]
  let P := (PMF.ofFintype _ hp).toMeasure
  have hP (i : ι) : P {i} = (F.ratio i ^ s : ℝ≥0) := by
    simp [P, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  refine ⟨(Measure.infinitePi fun _ : ℕ ↦ P).map π, ?_, N, by simp, fun x r hr₀ hr₁ ↦
    hπ.map_infinitePi_closedBall_le hπm hK (NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs)
      hP (fun ρ hρ x T hT ↦ Nat.cast_le.2 (hcount ρ hρ x T hT)) x hr₀ hr₁⟩
  rw [Measure.map_apply hπm hK.isCompact.isClosed.measurableSet,
    preimage_eq_univ_iff.2 (range_subset_iff.2 (hπ.apply_mem hK)), measure_univ]

/-- **The theorem of Moran and Hutchinson: positive measure.** Let `F` be a similarity system with
finitely many maps on a finite-dimensional real normed space, satisfying the open set condition,
`K` an attractor of `F` and `s` a real number with `∑ i, F.ratio i ^ s = 1`. Then the
`s`-dimensional Hausdorff measure of `K` is positive (Hutchinson 1981, 5.3(1)(ii); Bishop and Peres,
Theorem 2.2.2). -/
theorem IsAttractor.hausdorffMeasure_pos_of_openSetCondition [Fintype ι] {s : ℝ}
    (hK : F.IsAttractor K) (hF : F.IsSimilarity) (h : F.OpenSetCondition)
    (hs : ∑ i, F.ratio i ^ s = 1) : 0 < μH[s] K := by
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  obtain ⟨μ, hμK, C, hC, hball⟩ := hK.exists_measure_closedBall_le hF h hs
  -- The mass distribution principle, with the constant `C + 1 ≠ 0`.
  have hle := Measure.measure_le_mul_hausdorffMeasure μ (d := s) (c := C + 1) (by simp)
    (by simpa using hC) (A := K) fun x _ ↦ by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      calc μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s := hball x r hr.1 hr.2
        _ ≤ (C + 1) * ENNReal.ofReal (2 * r) ^ s := by
            gcongr
            · exact le_self_add
            · linarith [hr.1]
  rw [hμK] at hle
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  simp [h0] at hle

end Borel

namespace IsAttractor

variable [Fintype ι] {s : ℝ}

/-- **The theorem of Moran and Hutchinson: Hausdorff dimension.** Under the open set condition, the
attractor of a similarity system with finitely many maps on a finite-dimensional real normed space
has Hausdorff dimension `s`, where `∑ i, F.ratio i ^ s = 1` (Hutchinson 1981, 5.3(1)(ii); Bishop and
Peres, Theorem 2.2.2). -/
theorem dimH_eq_of_openSetCondition (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (h : F.OpenSetCondition) (hs : ∑ i, F.ratio i ^ s = 1) : dimH K = ENNReal.ofReal s := by
  borelize E
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  refine (hK.dimH_le hs).antisymm (le_dimH_of_hausdorffMeasure_ne_zero ?_)
  rw [Real.coe_toNNReal _ hs₀]
  exact (hK.hausdorffMeasure_pos_of_openSetCondition hF h hs).ne'

/-- Under the open set condition, the upper box-counting dimension of the attractor of a similarity
system with finitely many maps on a finite-dimensional real normed space is `s`, where
`∑ i, F.ratio i ^ s = 1`. -/
theorem upperBoxDim_eq_of_openSetCondition (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (h : F.OpenSetCondition) (hs : ∑ i, F.ratio i ^ s = 1) :
    upperBoxDim K = ENNReal.ofReal s :=
  (hK.upperBoxDim_le hs).antisymm
    ((hK.dimH_eq_of_openSetCondition hF h hs).symm.trans_le (dimH_le_upperBoxDim K))

/-- Under the open set condition, the lower box-counting dimension of the attractor of a similarity
system with finitely many maps on a finite-dimensional real normed space is `s`, where
`∑ i, F.ratio i ^ s = 1`. -/
theorem lowerBoxDim_eq_of_openSetCondition (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (h : F.OpenSetCondition) (hs : ∑ i, F.ratio i ^ s = 1) :
    lowerBoxDim K = ENNReal.ofReal s :=
  (lowerBoxDim_le_upperBoxDim.trans (hK.upperBoxDim_le hs)).antisymm
    ((hK.dimH_eq_of_openSetCondition hF h hs).symm.trans_le (dimH_le_lowerBoxDim K))

end IsAttractor

end TauCeti.IFS
