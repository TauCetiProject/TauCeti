/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.MeasureTheory.Covering.Besicovitch
import TauCeti.MeasureTheory.Measure.DisjointUnion
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.OpenSetCondition
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.HausdorffDimension
import TauCeti.Topology.MetricSpace.NowhereDense

/-!
# The interior of a self-similar set

If the maps of an iterated function system are open and its attractor `K` has nonempty interior,
then `K` is the closure of its interior (`TauCeti.IFS.IsAttractor.closure_interior_eq`).

Let `F` be a similarity system with finitely many maps on a real normed space `E` of finite
dimension `n`, whose ratios satisfy `∑ i, F.ratio i ^ n = 1`; that is, the similarity dimension of
`F` is the dimension of the space. Then the attractor `K` has nonempty interior if and only if it
has positive volume (`TauCeti.IFS.IsAttractor.interior_nonempty_iff_hausdorffMeasure_pos`), and in
that case it is the closure of its interior
(`TauCeti.IFS.IsAttractor.closure_interior_eq_of_hausdorffMeasure_pos`). Volume is the Hausdorff
measure `μH[n]`, a Haar measure on `E`.

A similarity of `E` is onto (`TauCeti.IFS.IsSimilarity.surjective`) and open
(`TauCeti.IFS.IsSimilarity.isOpenMap`), by invariance of domain.

## The proof

Suppose that `K` has positive volume and empty interior, and let `0 < ρ < 1`. Since
`∑ i, F.ratio i ^ n = 1`, the volumes of the images of `K` under the stopping words at scale `ρ`
add up to the volume of their union `K`. So a volume count bounds the number of these images that
meet a ball of radius `ρ`, independently of the ball and of `ρ`. Each image is a copy of `K` of size
comparable to `ρ`, so every ball contains a ball of comparable radius that misses it, by compactness
of `K`. Removing the images one after the other leaves, in every ball of radius `ρ`, a ball of
radius `δ * ρ` that misses `K`, with `δ > 0` independent of `ρ`. By Lebesgue's density theorem `K`
is null, a contradiction.

Bishop and Peres deduce the nonempty interior from Schief's theorem, that positive measure in the
similarity dimension implies the open set condition. The argument here does not use that theorem.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Corollary 9.6.2.
* A. Schief, *Separation properties for self-similar sets*, Proc. Amer. Math. Soc. 122 (1994),
  111–115.
-/

public section

open Filter Function Metric MeasureTheory Module Set Topology
open scoped ENNReal NNReal

namespace TauCeti.IFS

section Metric

variable {ι X : Type*} [MetricSpace X] {F : IFS ι X} {K : Set X}

/-- If the maps of a system are open and an attractor has nonempty interior, then the attractor is
the closure of its interior. -/
theorem IsAttractor.closure_interior_eq (hK : F.IsAttractor K)
    (hF : ∀ i, IsOpenMap (F i)) (h : (interior K).Nonempty) : closure (interior K) = K :=
  (closure_minimal interior_subset hK.isCompact.isClosed).antisymm <|
    hK.subset_closure_of_mapsTo h fun i ↦ (hF i).mapsTo_interior (hK.mapsTo i)

/-- For a system of surjective similarities, at most `N` images of a compact set `K` with empty
interior, under words of ratio between `ρ * c` and `ρ`, leave a ball of radius `δ * ρ` in every ball
of radius `ε * ρ`. Here `δ` depends only on `K`, `ε`, `N` and `c`, and not on `ρ`, on the words or
on the centre of the ball. -/
private theorem IsSimilarity.exists_pos_forall_exists_ball_subset_ball_sdiff (hF : F.IsSimilarity)
    (hsurj : ∀ i, Surjective (F i)) (hK : IsCompact K) (hK₀ : interior K = ∅) {c : ℝ≥0}
    (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ δ > 0, ∀ ρ : ℝ≥0, ∀ T : Finset (List ι), T.card ≤ N →
      (∀ w ∈ T, ρ * c ≤ F.wordRatio w ∧ F.wordRatio w ≤ ρ) →
        ∀ x, ∃ y, ball y (δ * ρ) ⊆ ball x (ε * ρ) \ ⋃ w ∈ T, F.wordMap w '' K := by
  classical
  induction N with
  | zero => exact ⟨ε, hε, fun ρ T hT _ x ↦ ⟨x, by simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hT)]⟩⟩
  | succ N ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    obtain ⟨η, hη, hηK⟩ := hK.totallyBounded.exists_pos_forall_exists_ball_subset_ball_sdiff
      (hK.isClosed.isNowhereDense_iff.2 hK₀) hδ
    refine ⟨min δ (η * c), by positivity, fun ρ T hT hw x ↦ ?_⟩
    obtain rfl | ⟨w, hwT⟩ := T.eq_empty_or_nonempty
    · obtain ⟨y, hy⟩ := h ρ ∅ (by simp) (by simp) x
      exact ⟨y, (ball_subset_ball (by gcongr; exact min_le_left _ _)).trans hy⟩
    -- Remove the images under the words other than `w`, and then that under `w`.
    obtain ⟨y, hy⟩ := h ρ (T.erase w) (by rw [Finset.card_erase_of_mem hwT]; lia)
      (fun v hv ↦ hw v (Finset.mem_of_mem_erase hv)) x
    obtain ⟨a, rfl⟩ := F.wordMap_surjective hsurj w y
    obtain ⟨b, hb⟩ := hηK a
    have hr : (0 : ℝ) < F.wordRatio w := F.wordRatio_pos w
    have hrc : (ρ : ℝ) * c ≤ F.wordRatio w := by exact_mod_cast (hw w hwT).1
    have hrρ : (F.wordRatio w : ℝ) ≤ ρ := by exact_mod_cast (hw w hwT).2
    refine ⟨F.wordMap w b, fun z hz ↦ ?_⟩
    obtain ⟨z, rfl⟩ := F.wordMap_surjective hsurj w z
    have hzb : z ∈ ball b η := by
      rw [mem_ball, hF.dist_wordMap] at hz
      refine lt_of_mul_lt_mul_left (hz.trans_le ?_) hr.le
      calc min δ (η * c) * ρ ≤ η * c * ρ := by gcongr; exact min_le_right _ _
        _ = ρ * c * η := by ring
        _ ≤ F.wordRatio w * η := by gcongr
    obtain ⟨hza, hzK⟩ := hb hzb
    obtain ⟨hzx, hzT⟩ := hy (show F.wordMap w z ∈ ball (F.wordMap w a) (δ * ρ) by
      rw [mem_ball, hF.dist_wordMap, mul_comm δ]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hrρ hza dist_nonneg (hr.trans_le hrρ))
    refine ⟨hzx, fun hmem ↦ ?_⟩
    obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hmem
    obtain rfl | hvw := eq_or_ne v w
    · exact hzK ((F.wordMap_injective hF.injective v).mem_set_image.1 hzv)
    · exact hzT (mem_iUnion₂.2 ⟨v, Finset.mem_erase.2 ⟨hvw, hv⟩, hzv⟩)

end Metric

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : IFS ι E} {K : Set E}

/-- The maps of a similarity system on a finite-dimensional real normed space are onto. -/
protected theorem IsSimilarity.surjective (hF : F.IsSimilarity) (i : ι) : Surjective (F i) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let f : E →ᵈ E := Dilation.mkOfDistEq (F i) ⟨F.ratio i, F.ratio_ne_zero i, hF.dist_image i⟩
  exact (Dilation.antilipschitzWith f).surjective_of_continuous (E := E) (F := E) (F.continuous i)
    rfl

/-- The maps of a similarity system on a finite-dimensional real normed space are open. -/
protected theorem IsSimilarity.isOpenMap (hF : F.IsSimilarity) (i : ι) : IsOpenMap (F i) :=
  ((F.continuous i).isOpenEmbedding_of_injective (E := E) (F := E) (hF.injective i) rfl).isOpenMap

variable [MeasurableSpace E] [BorelSpace E]

/-- **Uniformly porous sets are null.** Let `μ` be an additive Haar measure on a finite-dimensional
real normed space and let `δ > 0`. If around every point every small closed ball, of radius `r`,
contains a ball of radius `δ * r` that misses `s`, then `μ s = 0`. -/
private theorem measure_eq_zero_of_forall_exists_ball_subset_closedBall_sdiff (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : Set E} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, ∀ᶠ r in 𝓝[>] 0, ∃ y, ball y (δ * r) ⊆ closedBall x r \ s) : μ s = 0 := by
  -- `s` fills at most the fraction `1 - δ ^ n` of every small ball.
  have hδn : 0 < ENNReal.ofReal (δ ^ finrank ℝ E) := ENNReal.ofReal_pos.2 (by positivity)
  refine measure_eq_zero_of_forall_measure_inter_closedBall_le μ s
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδn.ne') fun x ↦ ?_
  filter_upwards [h x, self_mem_nhdsWithin] with r ⟨y, hy⟩ (hr : 0 < r)
  have hball : μ (ball y (δ * r)) = ENNReal.ofReal (δ ^ finrank ℝ E) * μ (closedBall x r) := by
    rw [Measure.addHaar_ball_mul_of_pos _ _ hδ, Measure.addHaar_closedBall _ _ hr.le,
      Measure.addHaar_ball_of_pos _ _ hr]
  rw [ENNReal.sub_mul fun _ _ ↦ measure_closedBall_lt_top.ne, one_mul, ← hball]
  refine ENNReal.le_sub_of_add_le_right measure_ball_lt_top.ne ?_
  have hdisj : Disjoint (s ∩ closedBall x r) (ball y (δ * r)) :=
    disjoint_left.2 fun z hz hzy ↦ (hy hzy).2 hz.1
  rw [← measure_union hdisj measurableSet_ball]
  exact measure_mono (union_subset inter_subset_right (hy.trans sdiff_subset))

namespace IsAttractor

variable [Fintype ι]

/-- If the similarity dimension is the dimension of the space, the volumes of the images of the
attractor under any finite set of stopping words at a common scale add up to at most the volume of
their union. -/
private theorem sum_hausdorffMeasure_wordMap_image_le (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (hs : ∑ i, F.ratio i ^ (finrank ℝ E : ℝ) = 1) {ρ : ℝ≥0} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {T : Finset (List ι)} (hT : ∀ w ∈ T, w ∈ F.stoppingWords ρ) :
    ∑ w ∈ T, μH[finrank ℝ E] (F.wordMap w '' K) ≤
      μH[finrank ℝ E] (⋃ w ∈ T, F.wordMap w '' K) := by
  classical
  have hfin (w : List ι) : μH[finrank ℝ E] (F.wordMap w '' K) ≠ ∞ :=
    (hK.isCompact.image (F.lipschitzWith_wordMap w).continuous).measure_ne_top
  refine sum_measure_le_measure_biUnion_of_subset (t := (F.finite_stoppingWords ρ).toFinset)
    (fun w hw ↦ (F.finite_stoppingWords ρ).mem_toFinset.2 (hT w hw)) (fun w _ _ ↦ hfin w) ?_
  have hsum := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (sum_wordRatio_rpow_stoppingWords hρ₀ hρ₁ hs)
  simp only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_one] at hsum
  simp_rw [hF.hausdorffMeasure_wordMap_image (Nat.cast_nonneg _), ← Finset.sum_mul,
    ← ENNReal.coe_rpow_of_nonneg _ (Nat.cast_nonneg _), hsum, one_mul, Finite.mem_toFinset,
    hK.iUnion_stoppingWords_image_eq hρ₀ hρ₁, le_rfl]

/-- If an attractor of positive volume of a similarity system whose similarity dimension is the
dimension of the space had empty interior, then every ball of radius `ρ < 1` would contain a ball of
radius `δ * ρ` that misses the attractor, for some `δ > 0` independent of `ρ`. -/
private theorem exists_pos_forall_exists_ball_subset_ball_sdiff (hK : F.IsAttractor K)
    (hF : F.IsSimilarity) (hs : ∑ i, F.ratio i ^ (finrank ℝ E : ℝ) = 1)
    (hpos : 0 < μH[finrank ℝ E] K) (hK₀ : interior K = ∅) :
    ∃ δ > 0, ∀ ρ : ℝ≥0, 0 < ρ → ρ < 1 → ∀ x, ∃ y, ball y (δ * ρ) ⊆ ball x ρ \ K := by
  classical
  have : Nonempty ι := hK.nonempty_index
  obtain ⟨N, hN⟩ :=
    hF.exists_card_le_of_sum_hausdorffMeasure_le hK.isCompact.isBounded hpos.ne'
  obtain ⟨δ, hδ, h⟩ := hF.exists_pos_forall_exists_ball_subset_ball_sdiff hF.surjective hK.isCompact
    hK₀ F.iInf_ratio_pos one_pos N
  refine ⟨δ, hδ, fun ρ hρ₀ hρ₁ x ↦ ?_⟩
  -- The stopping words whose image of `K` meets the ball.
  let T := (F.finite_stoppingWords ρ).toFinset.filter fun w ↦ ∃ k ∈ K, dist (F.wordMap w k) x ≤ ρ
  have hT (w) (hw : w ∈ T) : w ∈ F.stoppingWords ρ ∧ ∃ k ∈ K, dist (F.wordMap w k) x ≤ ρ := by
    simpa [T, -mem_stoppingWords] using hw
  obtain ⟨y, hy⟩ := h ρ T
    (hN ρ hρ₀ x T (fun w hw ↦ (hT w hw).imp_right fun ⟨k, hk, hkx⟩ ↦ ⟨k, subset_closure hk, hkx⟩)
      (hK.sum_hausdorffMeasure_wordMap_image_le hF hs hρ₀ hρ₁ fun w hw ↦ (hT w hw).1))
    (fun w hw ↦ ⟨(mul_iInf_ratio_lt_wordRatio (hT w hw).1).le,
      (mem_stoppingWords.1 (hT w hw).1).1⟩) x
  rw [one_mul] at hy
  refine ⟨y, fun z hz ↦ ⟨(hy hz).1, fun hzK ↦ (hy hz).2 ?_⟩⟩
  rw [← hK.iUnion_stoppingWords_image_eq hρ₀ hρ₁] at hzK
  obtain ⟨w, hw, k, hk, rfl⟩ := mem_iUnion₂.1 hzK
  have hwT : w ∈ T := by
    simpa [T, -mem_stoppingWords] using ⟨hw, k, hk, (mem_ball.1 (hy hz).1).le⟩
  exact mem_iUnion₂.2 ⟨w, hwT, k, hk, rfl⟩

/-- **Self-similar sets of positive volume have nonempty interior.** For a similarity system with
finitely many maps on a real normed space `E` of finite dimension `n`, with
`∑ i, F.ratio i ^ n = 1`, an attractor has nonempty interior if and only if its `n`-dimensional
Hausdorff measure is positive (Bishop and Peres, Corollary 9.6.2). -/
theorem interior_nonempty_iff_hausdorffMeasure_pos (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (hs : ∑ i, F.ratio i ^ (finrank ℝ E : ℝ) = 1) :
    (interior K).Nonempty ↔ 0 < μH[finrank ℝ E] K := by
  refine ⟨Measure.measure_pos_of_nonempty_interior _, fun hpos ↦ ?_⟩
  by_contra hK₀
  obtain ⟨δ, hδ, h⟩ := hK.exists_pos_forall_exists_ball_subset_ball_sdiff hF hs hpos
    (not_nonempty_iff_eq_empty.1 hK₀)
  refine hpos.ne' (measure_eq_zero_of_forall_exists_ball_subset_closedBall_sdiff _ hδ fun x ↦ ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r ⟨hr₀, hr₁⟩
  lift r to ℝ≥0 using hr₀.le
  obtain ⟨y, hy⟩ := h r (by exact_mod_cast hr₀) (by exact_mod_cast hr₁) x
  exact ⟨y, hy.trans (sdiff_subset_sdiff_left ball_subset_closedBall)⟩

/-- **Self-similar sets of positive volume.** For a similarity system with finitely many maps on a
real normed space `E` of finite dimension `n`, with `∑ i, F.ratio i ^ n = 1`, an attractor of
positive `n`-dimensional Hausdorff measure is the closure of its interior (after Bishop and Peres,
Corollary 9.6.2). -/
theorem closure_interior_eq_of_hausdorffMeasure_pos (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (hs : ∑ i, F.ratio i ^ (finrank ℝ E : ℝ) = 1) (hpos : 0 < μH[finrank ℝ E] K) :
    closure (interior K) = K :=
  hK.closure_interior_eq hF.isOpenMap ((hK.interior_nonempty_iff_hausdorffMeasure_pos hF hs).2 hpos)

end IsAttractor

end TauCeti.IFS
