/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.SelfSimilarMeasure
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Mass of word images and support of self-similar measures

Let `K` be an attractor of a finite iterated function system `F` and `μ` a self-similar
probability measure with weights `p`. Each word `w` gives a piece `F.wordMap w '' K` of the
attractor. Its mass is at least the product of the weights of the letters, even when different
pieces overlap. For an injective coding map the mass is exactly that product
(`TauCeti.IFS.IsCodingMap.measure_wordMap_image_eq`). The geometric form
`TauCeti.IFS.IsAttractor.measure_wordMap_image_of_disjoint` uses the equivalent conditions in
`TauCeti.IFS.IsCodingMap.injective_iff`.

Every neighbourhood of a point of `K` contains a whole piece. Thus positive weights give
`μ.support = K` without any separation or ambient completeness assumption.

## References

* J. E. Hutchinson, *Fractals and self similarity*, §4.4(4).
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Theorem 2.1.1(ii).
-/

public section

open Function MeasureTheory Metric Set Topology
open scoped ENNReal

namespace TauCeti.IFS

variable {ι X : Type*} [Fintype ι] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : IFS ι X} {p : ι → ℝ≥0∞} {μ : Measure X}

/-- Under a self-similar measure, the mass of the image of any set under a word is at least
its mass times the product of the letter weights. Neither measurability of the set nor
normalisation of the measure is required. -/
theorem IsSelfSimilarMeasure.prod_mul_le_measure_wordMap_image (hμ : F.IsSelfSimilarMeasure p μ)
    (w : List ι) (A : Set X) : (w.map p).prod * μ A ≤ μ (F.wordMap w '' A) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, wordMap_cons, image_comp]
    have hle : p i • μ.map (F i) ≤ μ :=
      (Finset.single_le_sum (f := fun j ↦ p j • μ.map (F j)) (fun _ _ ↦ bot_le)
        (Finset.mem_univ i)).trans_eq hμ.sum_smul_map_eq
    calc p i * ((w.map p).prod * μ A) ≤ p i * μ.map (F i) (F i '' (F.wordMap w '' A)) :=
          mul_le_mul_right (ih.trans (Measure.le_map_apply_image (F.continuous i).aemeasurable _)) _
      _ ≤ μ (F i '' (F.wordMap w '' A)) := by simpa using hle (F i '' (F.wordMap w '' A))

namespace IsAttractor

variable [IsProbabilityMeasure μ] {K : Set X}

/-- The mass of a word image of the attractor is at least the product of its letter weights. -/
theorem prod_le_measure_wordMap_image (hK : F.IsAttractor K) (hμ : F.IsSelfSimilarMeasure p μ)
    (w : List ι) : (w.map p).prod ≤ μ (F.wordMap w '' K) := by
  simpa only [hK.measure_eq_one hμ, mul_one] using hμ.prod_mul_le_measure_wordMap_image w K

/-- If the first-level images are pairwise disjoint and each map is injective on the attractor,
the mass of every word image is exactly the product of its letter weights. -/
theorem measure_wordMap_image_of_disjoint (hK : F.IsAttractor K) (hμ : F.IsSelfSimilarMeasure p μ)
    (hd : Pairwise (Disjoint on fun i ↦ F i '' K)) (hinj : ∀ i, InjOn (F i) K) (w : List ι) :
    μ (F.wordMap w '' K) = (w.map p).prod := by
  induction w with
  | nil => simp [hK.measure_eq_one hμ]
  | cons i w ih =>
    have hsub := hK.wordMap_image_subset w
    have hc := hK.isCompact.image (F.lipschitzWith_wordMap w).continuous
    have ha := (mem_ae_iff_prob_eq_one hK.isCompact.isClosed.measurableSet).2 (hK.measure_eq_one hμ)
    rw [wordMap_cons, image_comp, List.map_cons, List.prod_cons]
    rw [hK.measure_eq_mul_map_apply hμ (i := i) (fun j hj ↦ hd hj.symm)
      (inter_subset_left.trans (image_mono hsub))]
    congr 1
    -- Only preimages in `K` contribute, and there the first letter cancels.
    rw [Measure.map_apply (F.continuous i).measurable
      (hc.image (F.continuous i)).isClosed.measurableSet]
    rw [← Measure.measure_inter_eq_of_ae ha, inter_comm K, (hinj i).preimage_image_inter hsub, ih]

/-- With positive weights the support of a self-similar probability measure is the attractor,
even when the images of the attractor overlap. -/
theorem support_eq_of_pos (hK : F.IsAttractor K) (hμ : F.IsSelfSimilarMeasure p μ)
    (hp : ∀ i, 0 < p i) : μ.support = K := by
  have hae := (mem_ae_iff_prob_eq_one hK.isCompact.isClosed.measurableSet).2 (hK.measure_eq_one hμ)
  refine (Measure.support_subset_of_isClosed hK.isCompact.isClosed hae).antisymm fun x hx ↦
    nhds_basis_ball.mem_measureSupport.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := ((F.tendsto_maxRatio_pow_mul (diam K)).eventually (gt_mem_nhds hε)).exists
  obtain ⟨w, rfl, hxw⟩ := hK.exists_mem_wordMap_image hx n
  have hw : 0 < (w.map p).prod := by simp [hp]
  refine (hw.trans_le (hK.prod_le_measure_wordMap_image hμ w)).trans_le (measure_mono ?_)
  intro y hy
  have hb := (hK.isCompact.image (F.lipschitzWith_wordMap w).continuous).isBounded
  calc dist y x ≤ diam (F.wordMap w '' K) := dist_le_diam_of_mem hb hy hxw
    _ ≤ F.wordRatio w * diam K := hK.diam_wordMap_image_le w
    _ ≤ (F.maxRatio : ℝ) ^ w.length * diam K := by
      gcongr
      exact_mod_cast F.wordRatio_le_maxRatio_pow w
    _ < ε := hn

/-- For positive weights, an open set has positive mass exactly when it meets the attractor
(Bishop and Peres, Theorem 2.1.1(ii)). -/
theorem measure_pos_iff_of_isOpen (hK : F.IsAttractor K) (hμ : F.IsSelfSimilarMeasure p μ)
    (hp : ∀ i, 0 < p i) {U : Set X} (hU : IsOpen U) : 0 < μ U ↔ (U ∩ K).Nonempty := by
  constructor
  · intro h
    have ha := (mem_ae_iff_prob_eq_one hK.isCompact.isClosed.measurableSet).2 (hK.measure_eq_one hμ)
    apply nonempty_of_measure_ne_zero (μ := μ)
    rwa [inter_comm, Measure.measure_inter_eq_of_ae ha, ← pos_iff_ne_zero]
  · rintro ⟨x, hx, hxK⟩
    rw [← hK.support_eq_of_pos hμ hp] at hxK
    exact (Measure.mem_support_iff_forall x).1 hxK U (hU.mem_nhds hx)

end IsAttractor

/-- If the coding map is injective, the mass of each word image of the attractor is the product
of the letter weights. -/
theorem IsCodingMap.measure_wordMap_image_eq [TopologicalSpace ι] [IsProbabilityMeasure μ]
    {π : (ℕ → ι) → X} {K : Set X} (hπ : F.IsCodingMap π) (hK : F.IsAttractor K)
    (hμ : F.IsSelfSimilarMeasure p μ) (hinj : Injective π) (w : List ι) :
    μ (F.wordMap w '' K) = (w.map p).prod := by
  obtain ⟨hd, hi⟩ := (hπ.injective_iff hK).1 hinj
  exact hK.measure_wordMap_image_of_disjoint hμ hd hi w

end TauCeti.IFS
