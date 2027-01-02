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
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Upper bounds for the dimensions of an attractor

Let `F : TauCeti.IFS ι X` be an iterated function system with finitely many maps, `K` an attractor
of `F` and `s` a real number with `∑ i, F.ratio i ^ s = 1`. No similarity or separation is assumed:
the maps are arbitrary contractions with Lipschitz bounds `F.ratio i`. Then the upper box-counting
dimension of `K` is at most `s` (`TauCeti.IFS.IsAttractor.upperBoxDim_le`), and so is its Hausdorff
dimension (`TauCeti.IFS.IsAttractor.dimH_le`); its `s`-dimensional Hausdorff measure is at most
`(diam K) ^ s` (`TauCeti.IFS.IsAttractor.hausdorffMeasure_le`), hence finite.

The last bound is the case of the cover of `K` by itself in a bound by every cover: if countably
many sets `t n`, of any diameters, cover a subset `A` of `K`, then `μH[s] A ≤ ∑ (diam (t n)) ^ s`
(`TauCeti.IFS.IsAttractor.hausdorffMeasure_le_tsum`). So on subsets of an attractor the Hausdorff
measure in the dimension `s` does not require covers by small sets. In particular the part of `K` in
any set `t` has measure at most `(diam t) ^ s`
(`TauCeti.IFS.IsAttractor.hausdorffMeasure_inter_le`). A second consequence of
`∑ i, F.ratio i ^ s = 1` is that the images of `K` under two words neither of which is a prefix of
the other overlap in a set of `s`-dimensional Hausdorff measure zero
(`TauCeti.IFS.IsAttractor.hausdorffMeasure_wordMap_image_inter_eq_zero`), in particular its images
under two distinct maps of the system
(`TauCeti.IFS.IsAttractor.hausdorffMeasure_image_inter_eq_zero`).

If `∑ i, F.ratio i ^ s < 1`, then the sum is `1` for an exponent smaller than `s`, so the
`s`-dimensional Hausdorff measure of `K` is zero. So `1 ≤ ∑ i, F.ratio i ^ s` if that measure is not
zero (`TauCeti.IFS.IsAttractor.one_le_sum_ratio_rpow`).

For the box-counting dimension, the images of `K` under the stopping words at scale `ρ`
(`TauCeti.IFS.stoppingWords`) cover `K` by sets of diameter at most `ρ · diam K`
(`TauCeti.IFS.IsAttractor.coveringNumber_le_encard_stoppingWords`), and there are at most
`(ρ · min rᵢ)^(-s)` of them (`TauCeti.IFS.encard_stoppingWords_le`), so that
`N(ρ · diam K, K) ≤ (ρ · min rᵢ)^(-s)`. For the Hausdorff measure, given a cover of `K`, the
images of its sets under the words of length `n` again cover `K`. Once the sets are cut down to `K`,
these images have diameter at most `(max rᵢ)ⁿ · diam K`, and the sum of the `s`-th powers of their
diameters is at most that of the given cover.

For a similarity system under the open set condition the dimension bounds are attained (the
theorem of Moran and Hutchinson): `s` is then the Hausdorff dimension and both box-counting
dimensions of `K`, and `0 < μH[s] K`.

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  5.1(4)(i).
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Proposition 2.1.3 and the
  proof of Theorem 2.2.2(ii).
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

/-- If `∑ i, F.ratio i ^ s = 1`, the `s`-th powers of the ratios of the words of length `m` sum to
`1`, here as a sum in `ℝ≥0∞`. -/
private theorem sum_coe_wordRatio_ofFn_rpow [Fintype ι] {s : ℝ} (hs : ∑ i, F.ratio i ^ s = 1)
    (m : ℕ) : ∑ v : Fin m → ι, (F.wordRatio (List.ofFn v) : ℝ≥0∞) ^ s = 1 := by
  simp_rw [← ENNReal.coe_rpow_of_nonneg _ (NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs)]
  rw [← ENNReal.ofNNReal_finsetSum, F.sum_wordRatio_ofFn_rpow, hs, one_pow, ENNReal.coe_one]

section HausdorffMeasure

variable [Fintype ι] [MeasurableSpace X] [BorelSpace X] {s : ℝ}

/-- The bound `TauCeti.IFS.IsAttractor.hausdorffMeasure_le_tsum` for covers of the whole
attractor. -/
private theorem hausdorffMeasure_le_tsum_of_self_subset (hK : F.IsAttractor K)
    (hs : ∑ i, F.ratio i ^ s = 1) {κ : Type*} [Countable κ] {t : κ → Set X}
    (ht : K ⊆ ⋃ n, t n) : μH[s] K ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s := by
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  -- Only the sets `t n ∩ K` that are nonempty matter, and their diameters are at most `diam K`.
  let J := {n // (t n ∩ K).Nonempty}
  let W (n : J) : Set X := t n ∩ K
  -- The images of the sets `W n` under the words of length `m` cover `K`.
  have hcover (m : ℕ) : K ⊆ ⋃ p : (Fin m → ι) × J, F.wordMap (List.ofFn p.1) '' W p.2 := by
    intro x hx
    obtain ⟨w, rfl, y, hy, rfl⟩ := hK.exists_mem_wordMap_image hx m
    obtain ⟨n, hn⟩ := mem_iUnion.1 (ht hy)
    exact mem_iUnion.2 ⟨(w.get, ⟨n, y, hn, hy⟩), y, ⟨hn, hy⟩, by rw [List.ofFn_get]⟩
  have hdiam (m : ℕ) (p : (Fin m → ι) × J) :
      ediam (F.wordMap (List.ofFn p.1) '' W p.2) ≤ F.maxRatio ^ m * ediam K := by
    grw [F.ediam_wordMap_image_le, F.wordRatio_le_maxRatio_pow, List.length_ofFn,
      ENNReal.coe_pow, ediam_mono (inter_subset_right : W p.2 ⊆ K)]
  have hlim : Tendsto (fun m : ℕ ↦ (F.maxRatio : ℝ≥0∞) ^ m * ediam K) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.coe_lt_one_iff.2 F.maxRatio_lt_one)) (Or.inr hK.isCompact.isBounded.ediam_ne_top)
  -- The `s`-th powers of the ratios of the words of length `m` sum to `1`.
  have hsum (m : ℕ) : ∑' p : (Fin m → ι) × J, ediam (F.wordMap (List.ofFn p.1) '' W p.2) ^ s ≤
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s :=
    calc ∑' p : (Fin m → ι) × J, ediam (F.wordMap (List.ofFn p.1) '' W p.2) ^ s
        ≤ ∑' p : (Fin m → ι) × J, (F.wordRatio (List.ofFn p.1) : ℝ≥0∞) ^ s * ediam (W p.2) ^ s :=
          tsum_le_tsum fun p ↦ by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hs₀]
            exact ENNReal.rpow_le_rpow (F.ediam_wordMap_image_le _ _) hs₀
      _ = ∑' n : J, ediam (W n) ^ s := by
          rw [tsum_prod (f := fun v (n : J) ↦
            (F.wordRatio (List.ofFn v) : ℝ≥0∞) ^ s * ediam (W n) ^ s)]
          simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_fintype]
          rw [sum_coe_wordRatio_ofFn_rpow hs, one_mul]
      _ ≤ ∑' n : J, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s := tsum_le_tsum fun n ↦ by
          rw [iSup_pos (n.property.mono inter_subset_left)]
          exact ENNReal.rpow_le_rpow (ediam_mono inter_subset_left) hs₀
      _ ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective
            fun n ↦ ⨆ _ : (t n).Nonempty, ediam (t n) ^ s
  calc μH[s] K
      ≤ liminf (fun m ↦ ∑' p : (Fin m → ι) × J,
          ediam (F.wordMap (List.ofFn p.1) '' W p.2) ^ s) atTop :=
        Measure.hausdorffMeasure_le_liminf_tsum s K _ hlim _ (Eventually.of_forall hdiam)
          (Eventually.of_forall hcover)
    _ ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s :=
        (liminf_le_liminf (Eventually.of_forall hsum)).trans_eq (liminf_const _)

/-- **Upper bound for the Hausdorff measure of an attractor.** If `K` is an attractor of a system
with finitely many maps and `∑ i, F.ratio i ^ s = 1`, then `μH[s] K ≤ (diam K) ^ s`
(Hutchinson 1981, 5.1(4)(i)). -/
theorem hausdorffMeasure_le (hK : F.IsAttractor K) (hs : ∑ i, F.ratio i ^ s = 1) :
    μH[s] K ≤ ediam K ^ s := by
  simpa [hK.nonempty] using
    hK.hausdorffMeasure_le_tsum_of_self_subset hs (subset_iUnion (fun _ : Unit ↦ K) ())

/-- If `K` is an attractor of a system with finitely many maps and `∑ i, F.ratio i ^ s = 1`, then
the `s`-dimensional Hausdorff measure of `K` is finite. -/
theorem hausdorffMeasure_lt_top (hK : F.IsAttractor K) (hs : ∑ i, F.ratio i ^ s = 1) :
    μH[s] K < ∞ :=
  (hK.hausdorffMeasure_le hs).trans_lt (ENNReal.rpow_lt_top_of_nonneg
    (NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs) hK.isCompact.isBounded.ediam_ne_top)

/-- If the `s`-dimensional Hausdorff measure of an attractor of a system with finitely many maps is
not zero, then the `s`-th powers of the ratios add up to at least `1`. -/
theorem one_le_sum_ratio_rpow (hK : F.IsAttractor K) (h₀ : μH[s] K ≠ 0) :
    1 ≤ ∑ i, F.ratio i ^ s := by
  have := hK.nonempty_index
  by_contra! h
  obtain ⟨t, ht, -⟩ := NNReal.existsUnique_sum_rpow_eq_one F.ratio_pos F.ratio_lt_one
  have hts : t < s := (NNReal.strictAnti_sum_rpow F.ratio_pos F.ratio_lt_one).lt_iff_gt.1
    (h.trans_eq ht.symm)
  exact (Measure.hausdorffMeasure_zero_or_top hts K).elim h₀ (hK.hausdorffMeasure_lt_top ht).ne

/-- **The Hausdorff measure of a subset of an attractor is bounded by every cover.** Let `K` be an
attractor of a system with finitely many maps and `∑ i, F.ratio i ^ s = 1`. If countably many sets
`t n` cover a subset `A` of `K`, then `μH[s] A ≤ ∑ (diam (t n)) ^ s`, the sum over the nonempty
`t n`. There is no restriction on the diameters of the `t n`, and `A` need not be measurable (Bishop
and Peres, Proposition 2.1.3(i) and (ii), for similarities and measurable `A`). -/
theorem hausdorffMeasure_le_tsum (hK : F.IsAttractor K) (hs : ∑ i, F.ratio i ^ s = 1) {A : Set X}
    (hAK : A ⊆ K) {κ : Type*} [Countable κ] {t : κ → Set X} (ht : A ⊆ ⋃ n, t n) :
    μH[s] A ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s := by
  -- The closures of the `t n` have the same diameters, and their union `O` is measurable.
  set O := ⋃ n, closure (t n)
  have hO : MeasurableSet O := .iUnion fun _ ↦ isClosed_closure.measurableSet
  have hfin : μH[s] (K \ O) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt (hK.hausdorffMeasure_lt_top hs)).ne
  refine (measure_mono (subset_inter hAK (ht.trans (iUnion_mono fun n ↦ subset_closure)))).trans
    (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_)
  -- Together with an efficient cover `u` of `K \ O`, the closures cover the whole of `K`.
  obtain ⟨u, -, hu, -, hsum⟩ := exists_isOpen_cover_tsum_ediam_rpow_lt
    (ENNReal.lt_add_right hfin (ENNReal.coe_ne_zero.2 hη.ne')) one_pos
  have hcover : K ⊆ ⋃ p : κ ⊕ ℕ, Sum.elim (fun n ↦ closure (t n)) u p := fun x hx ↦ by
    by_cases hxO : x ∈ O
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hxO
      exact mem_iUnion.2 ⟨.inl n, hn⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (hu ⟨hx, hxO⟩)
      exact mem_iUnion.2 ⟨.inr n, hn⟩
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  calc μH[s] (K ∩ O) + μH[s] (K \ O) = μH[s] K := measure_inter_add_sdiff K hO
    _ ≤ _ := hK.hausdorffMeasure_le_tsum_of_self_subset hs hcover
    _ = (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) +
        ∑' n, ⨆ _ : (u n).Nonempty, ediam (u n) ^ s := by
      rw [CompleteLattice.summable.tsum_sum CompleteLattice.summable]
      simp [ediam_closure]
    _ ≤ (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) + (μH[s] (K \ O) + η) := by gcongr
    _ = _ := by ring

/-- **Mass bound for the Hausdorff measure on an attractor.** If `K` is an attractor of a system
with finitely many maps and `∑ i, F.ratio i ^ s = 1`, then the part of `K` in any set `t` has
`s`-dimensional Hausdorff measure at most `(diam t) ^ s`. -/
theorem hausdorffMeasure_inter_le (hK : F.IsAttractor K) (hs : ∑ i, F.ratio i ^ s = 1) (t : Set X) :
    μH[s] (t ∩ K) ≤ ediam t ^ s := by
  -- The single set `t` covers `t ∩ K`.
  refine (hK.hausdorffMeasure_le_tsum hs inter_subset_right (t := fun _ : Unit ↦ t)
    (subset_iUnion_of_subset () inter_subset_left)).trans ?_
  rw [tsum_fintype, Fintype.sum_unique]
  exact iSup_le fun _ ↦ le_rfl

/-- The images of an attractor under two distinct words of the same length overlap in a null
set. -/
private theorem hausdorffMeasure_wordMap_image_inter_eq_zero_of_length_eq (hK : F.IsAttractor K)
    (hs : ∑ i, F.ratio i ^ s = 1) {m : ℕ} {v w : List ι} (hv : v.length = m)
    (hw : w.length = m) (hvw : v ≠ w) :
    μH[s] (F.wordMap v '' K ∩ F.wordMap w '' K) = 0 := by
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  obtain ⟨a, rfl⟩ : ∃ a : Fin m → ι, List.ofFn a = v := hv ▸ ⟨v.get, List.ofFn_get v⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fin m → ι, List.ofFn b = w := hw ▸ ⟨w.get, List.ofFn_get w⟩
  have hab : a ≠ b := fun h ↦ hvw (congrArg _ h)
  -- Compare the measures of the images `A c` of `K` under all words of length `m` with that of `K`.
  let A (c : Fin m → ι) : Set X := F.wordMap (List.ofFn c) '' K
  have hsum : ∑ c, μH[s] (A c) ≤ μH[s] K :=
    calc ∑ c, μH[s] (A c)
        ≤ ∑ c : Fin m → ι, (F.wordRatio (List.ofFn c) : ℝ≥0∞) ^ s * μH[s] K :=
          Finset.sum_le_sum fun c _ ↦
            (F.lipschitzWith_wordMap _).hausdorffMeasure_image_le hs₀ K
      _ = μH[s] K := by
          rw [← Finset.sum_mul, sum_coe_wordRatio_ofFn_rpow hs, one_mul]
  classical
  have hcover : K ⊆ (A a ∪ A b) ∪ ⋃ c ∈ (Finset.univ.erase a).erase b, A c := fun x hx ↦ by
    obtain ⟨u, hu, hxu⟩ := hK.exists_mem_wordMap_image hx m
    obtain ⟨c, rfl⟩ : ∃ c : Fin m → ι, List.ofFn c = u := hu ▸ ⟨u.get, List.ofFn_get u⟩
    by_cases h₁ : c = a
    · exact .inl (.inl (h₁ ▸ hxu))
    by_cases h₂ : c = b
    · exact .inl (.inr (h₂ ▸ hxu))
    · exact .inr (mem_iUnion₂.2 ⟨c, by simp [h₁, h₂], hxu⟩)
  have hAb : MeasurableSet (A b) :=
    (hK.isCompact.image (F.lipschitzWith_wordMap _).continuous).isClosed.measurableSet
  refine nonpos_iff_eq_zero.1
    ((ENNReal.add_le_add_iff_left (hK.hausdorffMeasure_lt_top hs).ne).1 ?_)
  calc μH[s] K + μH[s] (A a ∩ A b)
      ≤ (μH[s] (A a ∪ A b) + ∑ c ∈ (Finset.univ.erase a).erase b, μH[s] (A c)) +
          μH[s] (A a ∩ A b) := by
        gcongr
        exact (measure_mono hcover).trans ((measure_union_le _ _).trans
          (by gcongr; exact measure_biUnion_finset_le _ _))
    _ = μH[s] (A a) + (μH[s] (A b) + ∑ c ∈ (Finset.univ.erase a).erase b, μH[s] (A c)) := by
        rw [add_right_comm, measure_union_add_inter _ hAb, add_assoc]
    _ = ∑ c, μH[s] (A c) := by
        rw [Finset.add_sum_erase _ (fun c ↦ μH[s] (A c)) (by simp [hab.symm]),
          Finset.add_sum_erase _ (fun c ↦ μH[s] (A c)) (Finset.mem_univ a)]
    _ ≤ μH[s] K + 0 := by rwa [add_zero]

/-- **Cylinders overlap in null sets.** Let `K` be an attractor of a system with finitely many maps
and `∑ i, F.ratio i ^ s = 1`. The images of `K` under two words neither of which is a prefix of the
other meet in a set of `s`-dimensional Hausdorff measure zero (Bishop and Peres,
Proposition 2.1.3(iii), for similarities). -/
theorem hausdorffMeasure_wordMap_image_inter_eq_zero (hK : F.IsAttractor K)
    (hs : ∑ i, F.ratio i ^ s = 1) {v w : List ι} (hvw : ¬v <+: w) (hwv : ¬w <+: v) :
    μH[s] (F.wordMap v '' K ∩ F.wordMap w '' K) = 0 := by
  -- Cut the words to a common length `m`; the shorter words are distinct.
  set m := min v.length w.length
  have hne : v.take m ≠ w.take m := fun h ↦ by
    rcases le_total v.length w.length with hl | hl
    · exact hvw (List.prefix_iff_eq_take.2 (by simpa [m, hl] using h))
    · exact hwv (List.prefix_iff_eq_take.2 (by simpa [m, hl] using h.symm))
  have hsub (u : List ι) : F.wordMap u '' K ⊆ F.wordMap (u.take m) '' K := by
    conv_lhs => rw [← List.take_append_drop m u, wordMap_append, image_comp]
    exact image_mono (hK.wordMap_image_subset _)
  exact measure_mono_null (inter_subset_inter (hsub v) (hsub w))
    (hK.hausdorffMeasure_wordMap_image_inter_eq_zero_of_length_eq hs (m := m) (by simp [m])
      (by simp [m]) hne)

/-- Let `K` be an attractor of a system with finitely many maps and `∑ i, F.ratio i ^ s = 1`. The
images of `K` under two distinct maps of the system meet in a set of `s`-dimensional Hausdorff
measure zero. -/
theorem hausdorffMeasure_image_inter_eq_zero (hK : F.IsAttractor K)
    (hs : ∑ i, F.ratio i ^ s = 1) {i j : ι} (hij : i ≠ j) :
    μH[s] (F i '' K ∩ F j '' K) = 0 := by
  simpa using hK.hausdorffMeasure_wordMap_image_inter_eq_zero hs (v := [i]) (w := [j])
    (by simpa using hij) (by simpa using hij.symm)

end HausdorffMeasure

/-- If `K` is an attractor of a system with finitely many maps and `∑ i, F.ratio i ^ s = 1`, then
the Hausdorff dimension of `K` is at most `s`. -/
theorem dimH_le [Fintype ι] (hK : F.IsAttractor K) {s : ℝ} (hs : ∑ i, F.ratio i ^ s = 1) :
    dimH K ≤ ENNReal.ofReal s :=
  (dimH_le_upperBoxDim K).trans (hK.upperBoxDim_le hs)

end TauCeti.IFS.IsAttractor
