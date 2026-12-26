/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.SelfSimilarMeasure
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Integral.Bochner.SMulMeasure
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.OpenSetCondition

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

Iterating the invariance equation writes `μ` as the sum over the words `w` of length `n` of its
images under `F.wordMap w`, weighted by the products of the letter weights
(`TauCeti.IFS.IsSelfSimilarMeasure.sum_smul_map_wordMap_eq`), and splits integrals against `μ`
accordingly (`TauCeti.IFS.IsSelfSimilarMeasure.integral_eq_sum`). The pieces of length `n` shrink as
`n` grows, so for a function continuous on `K` the weighted sums of its values at the images
`F.wordMap w z` of one point `z` of `K` converge to its integral
(`TauCeti.IFS.IsAttractor.tendsto_sum_smul_wordMap`).

Pieces may also overlap, provided that the overlaps are negligible. If a piece meets every other
piece of the same length in a null set, its mass is still exactly the product of its letter
weights (`TauCeti.IFS.IsAttractor.measure_wordMap_image_of_aedisjoint`). For positive weights and
maps injective on `K`, `μ` gives every point mass zero as soon as no point lies in all the
first-level pieces (`TauCeti.IFS.IsAttractor.nullSingletonClass`); then pieces meeting in finitely
many points overlap negligibly.

## References

* J. E. Hutchinson, *Fractals and self similarity*, §4.4(4).
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Theorem 2.1.1(ii).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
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

/-! ### Iterated invariance -/

namespace IsSelfSimilarMeasure

/-- **Iterated invariance on sets.** Under a self-similar measure, the mass of a measurable set is
the sum, over the words `w` of length `n`, of the product of the letter weights times the mass of
its preimage under `F.wordMap w`. -/
theorem measure_eq_sum_wordMap (hμ : F.IsSelfSimilarMeasure p μ) (n : ℕ) {A : Set X}
    (hA : MeasurableSet A) :
    μ A = ∑ w : Fin n → ι, (∏ k, p (w k)) * μ (F.wordMap (List.ofFn w) ⁻¹' A) := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    rw [hμ.measure_eq hA, ← (Fin.consEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ih (hA.preimage (F.continuous i).measurable), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [Fin.consEquiv_apply, Fin.prod_univ_succ, List.ofFn_succ, wordMap_cons,
      Set.preimage_comp, mul_assoc]

/-- **Iterated invariance.** A self-similar measure is the sum, over the words `w` of length `n`,
of its images under `F.wordMap w` weighted by the products of the letter weights. -/
theorem sum_smul_map_wordMap_eq (hμ : F.IsSelfSimilarMeasure p μ) (n : ℕ) :
    ∑ w : Fin n → ι, (∏ k, p (w k)) • μ.map (F.wordMap (List.ofFn w)) = μ := by
  ext A hA
  rw [hμ.measure_eq_sum_wordMap n hA]
  simp [Measure.map_apply (F.lipschitzWith_wordMap _).continuous.measurable hA]

/-- **Iterated invariance of integrals.** Against a self-similar measure, the integral of an
integrable function is the sum, over the words `w` of length `n`, of the integrals of its
compositions with `F.wordMap w`, weighted by the products of the letter weights. -/
theorem integral_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hμ : F.IsSelfSimilarMeasure p μ) (n : ℕ) {g : X → E} (hg : Integrable g μ) :
    ∫ x, g x ∂μ =
      ∑ w : Fin n → ι, (∏ k, p (w k)).toReal • ∫ x, g (F.wordMap (List.ofFn w) x) ∂μ := by
  conv_lhs => rw [← hμ.sum_smul_map_wordMap_eq n]
  exact integral_sum_smul_map (fun w ↦ (F.lipschitzWith_wordMap _).continuous.aemeasurable)
    (by rwa [hμ.sum_smul_map_wordMap_eq n])

end IsSelfSimilarMeasure

/-- **Integrals against a self-similar measure as limits of sums over words.** Let `K` be an
attractor of `F`, `μ` a self-similar probability measure with weights `p` and `z` a point of `K`.
For `g` continuous on `K`, the sums over the words `w` of length `n` of the values of `g` at the
images `F.wordMap w z`, weighted by the products of the letter weights, converge to the integral of
`g` over `K`. -/
theorem IsAttractor.tendsto_sum_smul_wordMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] {K : Set X}
    (hK : F.IsAttractor K) (hμ : F.IsSelfSimilarMeasure p μ) {g : X → E}
    (hg : ContinuousOn g K) {z : X} (hz : z ∈ K) :
    Tendsto (fun n ↦ ∑ w : Fin n → ι, (∏ k, p (w k)).toReal • g (F.wordMap (List.ofFn w) z))
      atTop (𝓝 (∫ x in K, g x ∂μ)) := by
  have hKm : MeasurableSet K := hK.isCompact.isClosed.measurableSet
  have hae : ∀ᵐ x ∂μ, x ∈ K := (mem_ae_iff_prob_eq_one hKm).2 (hK.measure_eq_one hμ)
  have hres : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem hae
  have hint : Integrable g μ := by
    simpa only [IntegrableOn, hres] using hg.integrableOn_compact (μ := μ) hK.isCompact
  rw [hres, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.isCompact.uniformContinuousOn_of_continuous hg) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((F.tendsto_maxRatio_pow_mul (diam K)).eventually (ge_mem_nhds hδ))
  refine ⟨N, fun n hn ↦ ?_⟩
  -- On the piece of a word of length `n`, `g` is within `ε / 2` of its value at the image of `z`.
  have hcell (w : Fin n → ι) :
      ‖g (F.wordMap (List.ofFn w) z) - ∫ x, g (F.wordMap (List.ofFn w) x) ∂μ‖ ≤ ε / 2 := by
    have hmem {x : X} (hx : x ∈ K) := hK.wordMap_image_subset (List.ofFn w) (mem_image_of_mem _ hx)
    have hgw : Integrable (fun x ↦ g (F.wordMap (List.ofFn w) x)) μ := by
      have hc : ContinuousOn (fun x ↦ g (F.wordMap (List.ofFn w) x)) K :=
        hg.comp (F.lipschitzWith_wordMap _).continuous.continuousOn fun x hx ↦ hmem hx
      simpa only [IntegrableOn, hres] using hc.integrableOn_compact (μ := μ) hK.isCompact
    have hconst : g (F.wordMap (List.ofFn w) z) = ∫ _, g (F.wordMap (List.ofFn w) z) ∂μ := by
      simp
    rw [hconst, ← integral_sub (integrable_const _) hgw]
    refine (norm_integral_le_of_norm_le_const (C := ε / 2) (hae.mono fun x hx ↦ ?_)).trans_eq
      (by simp)
    rw [← dist_eq_norm]
    refine hgδ _ (hmem hz) _ (hmem hx) ?_
    calc dist (F.wordMap (List.ofFn w) z) (F.wordMap (List.ofFn w) x)
        ≤ F.wordRatio (List.ofFn w) * dist z x := (F.lipschitzWith_wordMap _).dist_le_mul z x
      _ ≤ (F.maxRatio : ℝ) ^ n * diam K := by
        gcongr
        · exact_mod_cast (F.wordRatio_le_maxRatio_pow _).trans_eq (by simp)
        · exact dist_le_diam_of_mem hK.isCompact.isBounded hz hx
      _ ≤ δ := hN n hn
  rw [dist_eq_norm, hμ.integral_eq_sum n hint, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc _ ≤ ∑ w : Fin n → ι, (∏ k, p (w k)).toReal * (ε / 2) :=
        norm_sum_le_of_le _ fun w _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          gcongr
          exact hcell w
    _ = ε / 2 := by simpa using (hμ.integral_eq_sum n (integrable_const (ε / 2))).symm
    _ < ε := half_lt_self hε

/-! ### Overlaps of measure zero -/

namespace IsAttractor

variable [IsProbabilityMeasure μ] {K : Set X}

/-- **Self-similar measures vanish on points.** Let `K` be an attractor of `F` and `μ` a
self-similar probability measure with positive weights. If every map is injective on `K` and no
point lies in all the first-level images of `K`, then `μ` gives every point mass zero. -/
theorem nullSingletonClass (hK : F.IsAttractor K) (hμ : F.IsSelfSimilarMeasure p μ)
    (hp : ∀ i, 0 < p i) (hinj : ∀ i, InjOn (F i) K) (hcov : ∀ x, ∃ i, x ∉ F i '' K) :
    NullSingletonClass μ := by
  classical
  have hKc : μ Kᶜ = 0 :=
    (prob_compl_eq_zero_iff hK.isCompact.isClosed.measurableSet).2 (hK.measure_eq_one hμ)
  have hsum := hμ.sum_eq_one
  have := hK.nonempty_index
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min p
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  -- `a` is the largest mass of a point; the invariance equation shows `a + p i₀ * a ≤ a`.
  set a := ⨆ x, μ {x} with ha_def
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ ↦ prob_le_one)
  have hpre (i : ι) (x : X) : μ (F i ⁻¹' {x}) ≤ a := by
    have hs : (F i ⁻¹' {x} ∩ K).Subsingleton := fun y hy z hz ↦
      hinj i hy.2 hz.2 (hy.1.trans hz.1.symm)
    rw [← measure_inter_conull hKc]
    rcases hs.eq_empty_or_singleton with he | ⟨y, he⟩
    · simp [he]
    · rw [he]
      exact le_iSup (fun x ↦ μ {x}) y
  have hle (x : X) : μ {x} + p i₀ * a ≤ a := by
    obtain ⟨k, hk⟩ := hcov x
    have hsub : F k ⁻¹' {x} ⊆ Kᶜ := fun y hy hyK ↦ hk ⟨y, hyK, hy⟩
    have hk0 : μ (F k ⁻¹' {x}) = 0 := measure_mono_null hsub hKc
    calc μ {x} + p i₀ * a ≤ ∑ i, p i * μ (F i ⁻¹' {x}) + p k * a := by
          rw [← hμ.measure_eq (measurableSet_singleton x)]
          gcongr
          exact hi₀ k
      _ = ∑ i, p i * (μ (F i ⁻¹' {x}) + if i = k then a else 0) := by
          simp [mul_add, Finset.sum_add_distrib, mul_ite]
      _ ≤ ∑ i, p i * a := by
          gcongr with i
          split_ifs with h
          · rw [h, hk0, zero_add]
          · rw [add_zero]
            exact hpre i x
      _ = a := by rw [← Finset.sum_mul, hsum, one_mul]
  have h0 : a = 0 := by
    have h : a + p i₀ * a ≤ a + 0 := by
      rw [add_zero, ha_def, ENNReal.iSup_add]
      exact iSup_le hle
    have := (ENNReal.add_le_add_iff_left ha).1 h
    simpa [(hp i₀).ne'] using this
  exact ⟨fun x ↦ le_antisymm ((le_iSup (fun x ↦ μ {x}) x).trans h0.le) bot_le⟩

/-- **Mass of word images with negligible overlaps.** If the word image of `w` of an attractor
meets every other word image of the same length in a set of measure zero, then its mass is exactly
the product of its letter weights. -/
theorem measure_wordMap_image_of_aedisjoint (hK : F.IsAttractor K)
    (hμ : F.IsSelfSimilarMeasure p μ) {w : List ι}
    (hd : ∀ v : List ι, v.length = w.length → v ≠ w →
      AEDisjoint μ (F.wordMap v '' K) (F.wordMap w '' K)) :
    μ (F.wordMap w '' K) = (w.map p).prod := by
  have hKc : μ Kᶜ = 0 :=
    (prob_compl_eq_zero_iff hK.isCompact.isClosed.measurableSet).2 (hK.measure_eq_one hμ)
  have hc (v : List ι) : IsClosed (F.wordMap v '' K) :=
    (hK.isCompact.image (F.lipschitzWith_wordMap v).continuous).isClosed
  rw [hμ.measure_eq_sum_wordMap w.length (hc w).measurableSet, Fintype.sum_eq_single w.get,
    List.ofFn_get]
  · -- The piece of `w` pulls back to a set containing `K`, which has full mass.
    rw [le_antisymm prob_le_one ((hK.measure_eq_one hμ).symm.le.trans
      (measure_mono (subset_preimage_image _ _))), mul_one]
    conv_rhs => rw [← List.ofFn_get w]
    simp
  -- Another piece meets the piece of `w` in a null set, and its share of that set is null.
  intro v hv
  have hne : List.ofFn v ≠ w := fun h ↦ hv (List.ofFn_injective (h.trans (List.ofFn_get w).symm))
  have hN : μ (F.wordMap (List.ofFn v) '' K ∩ F.wordMap w '' K) = 0 :=
    hd _ (List.length_ofFn ..) hne
  have hpull := hμ.prod_mul_le_measure_wordMap_image (List.ofFn v)
    (F.wordMap (List.ofFn v) ⁻¹' (F.wordMap w '' K) ∩ K)
  simp only [List.map_ofFn, List.prod_ofFn] at hpull
  rw [← measure_inter_conull hKc]
  refine nonpos_iff_eq_zero.1 (hpull.trans ((measure_mono ?_).trans_eq hN))
  exact subset_inter (image_mono inter_subset_right)
    ((image_mono inter_subset_left).trans (image_preimage_subset _ _))

/-- If the first-level images are pairwise disjoint and each map is injective on the attractor,
the mass of every word image is exactly the product of its letter weights. -/
theorem measure_wordMap_image_of_disjoint (hK : F.IsAttractor K) (hμ : F.IsSelfSimilarMeasure p μ)
    (hd : Pairwise (Disjoint on fun i ↦ F i '' K)) (hinj : ∀ i, InjOn (F i) K) (w : List ι) :
    μ (F.wordMap w '' K) = (w.map p).prod :=
  hK.measure_wordMap_image_of_aedisjoint hμ fun _ hlen hne ↦
    (disjoint_wordMap_image hinj hK.mapsTo hd (fun h ↦ hne (h.eq_of_length hlen))
      (fun h ↦ hne (h.eq_of_length hlen.symm).symm)).aedisjoint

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
