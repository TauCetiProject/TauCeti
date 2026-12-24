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

Iterating the invariance equation writes `μ` as the sum over the words `w` of length `n` of its
images under `F.wordMap w`, weighted by the products of the letter weights
(`TauCeti.IFS.IsSelfSimilarMeasure.sum_smul_map_wordMap_eq`), and splits integrals against `μ`
accordingly (`TauCeti.IFS.IsSelfSimilarMeasure.integral_eq_sum`).

Pieces may also overlap, provided that the overlaps are negligible. If any two pieces of the same
length meet in a null set, the mass of each piece is still exactly the product of its letter
weights (`TauCeti.IFS.IsAttractor.measure_wordMap_image_of_aedisjoint`). For positive weights and
maps injective on `K`, `μ` gives every point mass zero as soon as no point lies in all the
first-level pieces (`TauCeti.IFS.IsAttractor.nullSingletonClass`); then pieces meeting in finitely
many points overlap negligibly.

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
  have hint := integrable_finsetSum_measure.1 ((hμ.sum_smul_map_wordMap_eq n).symm ▸ hg)
  conv_lhs => rw [← hμ.sum_smul_map_wordMap_eq n]
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [integral_smul_measure]
  -- A vanishing or infinite weight kills both sides; otherwise the image measure is integrable.
  by_cases h0 : (∏ k, p (w k)) = 0
  · simp [h0]
  by_cases htop : (∏ k, p (w k)) = ⊤
  · simp [htop]
  rw [integral_map (F.lipschitzWith_wordMap _).continuous.aemeasurable
    ((integrable_smul_measure h0 htop).1 (hint w hw)).aestronglyMeasurable]

end IsSelfSimilarMeasure

/-! ### Overlaps of measure zero -/

namespace IsAttractor

variable [IsProbabilityMeasure μ] {K : Set X}

/-- **Self-similar measures without atoms.** Let `K` be an attractor of `F` and `μ` a self-similar
probability measure with positive weights. If every map is injective on `K` and no point lies in
all the first-level images of `K`, then `μ` gives every point mass zero. -/
theorem nullSingletonClass (hK : F.IsAttractor K) (hμ : F.IsSelfSimilarMeasure p μ)
    (hp : ∀ i, 0 < p i) (hinj : ∀ i, InjOn (F i) K) (hcov : ∀ x, ∃ i, x ∉ F i '' K) :
    NullSingletonClass μ := by
  classical
  have hKc : μ Kᶜ = 0 :=
    (prob_compl_eq_zero_iff hK.isCompact.isClosed.measurableSet).2 (hK.measure_eq_one hμ)
  have hsum := hμ.sum_eq_one
  have : Nonempty ι := by
    by_contra h
    simp [not_nonempty_iff.1 h] at hsum
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min p
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  -- `a` is the largest mass of a point; the invariance equation shows `a + p i₀ * a ≤ a`.
  set a := ⨆ x, μ {x} with ha_def
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ ↦ prob_le_one)
  have hpre (i : ι) (x : X) : μ (F i ⁻¹' {x}) ≤ a := by
    have hs : (F i ⁻¹' {x} ∩ K).Subsingleton := fun y hy z hz ↦
      hinj i hy.2 hz.2 (hy.1.trans hz.1.symm)
    calc μ (F i ⁻¹' {x}) ≤ μ (F i ⁻¹' {x} ∩ K) + μ (F i ⁻¹' {x} \ K) :=
          measure_le_inter_add_sdiff μ _ K
      _ = μ (F i ⁻¹' {x} ∩ K) := by
          rw [measure_mono_null (fun y (hy : y ∈ F i ⁻¹' {x} \ K) ↦ (hy.2 : y ∈ Kᶜ)) hKc,
            add_zero]
      _ ≤ a := by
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

/-- **Mass of word images with negligible overlaps.** If any two different word images of an
attractor of the same length as `w` meet in a set of measure zero, then the mass of the word image
of `w` is exactly the product of its letter weights. -/
theorem measure_wordMap_image_of_aedisjoint (hK : F.IsAttractor K)
    (hμ : F.IsSelfSimilarMeasure p μ) {w : List ι}
    (hd : ∀ u v : List ι, u.length = w.length → v.length = w.length → u ≠ v →
      AEDisjoint μ (F.wordMap u '' K) (F.wordMap v '' K)) :
    μ (F.wordMap w '' K) = (w.map p).prod := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, w.length = n := ⟨_, rfl⟩
  -- Words of length `n` are the tuples `Fin n → ι`.
  have hofFn {u : List ι} (hu : u.length = n) : ∃ v : Fin n → ι, List.ofFn v = u :=
    ⟨fun k ↦ u.get (Fin.cast hu.symm k), by rw [← List.ofFn_congr hu, List.ofFn_get]⟩
  set c : (Fin n → ι) → Set X := fun v ↦ F.wordMap (List.ofFn v) '' K
  have hmass (v : Fin n → ι) : ∏ k, p (v k) ≤ μ (c v) := by
    simpa [c, List.map_ofFn, List.prod_ofFn] using hK.prod_le_measure_wordMap_image hμ (List.ofFn v)
  have hU : μ (⋃ v, c v) = ∑ v, μ (c v) := by
    rw [measure_iUnion₀ (fun v v' hvv' ↦ hd _ _ (by simp [hn]) (by simp [hn])
        (List.ofFn_injective.ne hvv'))
      (fun v ↦ (hK.isCompact.image
        (F.lipschitzWith_wordMap _).continuous).isClosed.measurableSet.nullMeasurableSet),
      tsum_fintype]
  have hunion : μ (⋃ v, c v) = 1 := by
    refine le_antisymm prob_le_one ((hK.measure_eq_one hμ).symm.le.trans (measure_mono ?_))
    intro x hx
    obtain ⟨u, hu, hxu⟩ := hK.exists_mem_wordMap_image hx n
    obtain ⟨v, rfl⟩ := hofFn hu
    exact Set.mem_iUnion.2 ⟨v, hxu⟩
  have hsum : ∑ v, μ (c v) = ∑ v : Fin n → ι, ∏ k, p (v k) := by
    rw [← hU, hunion]
    simpa [hμ.sum_eq_one] using
      (Finset.prod_univ_sum (fun _ : Fin n ↦ (Finset.univ : Finset ι)) fun _ i ↦ p i)
  obtain ⟨v, rfl⟩ := hofFn hn
  suffices μ (c v) = ∏ k, p (v k) by simpa [c, List.map_ofFn, List.prod_ofFn] using this
  refine le_antisymm ?_ (hmass v)
  -- The other words carry at least their weights, so this one carries at most its own.
  have hfin : ∑ v' ∈ Finset.univ.erase v, μ (c v') ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      rw [← hunion, hU]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  rw [Finset.add_sum_erase _ (fun v' ↦ μ (c v')) (Finset.mem_univ v), hsum,
    ← Finset.add_sum_erase _ (fun v' ↦ ∏ k, p (v' k)) (Finset.mem_univ v)]
  gcongr with v' _
  exact hmass v'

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
