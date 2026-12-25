/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.OpenSetCondition
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import Mathlib.Topology.MetricSpace.Closeds
import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.Topology.MetricSpace.CoveringNumbers
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Hutchinson
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.HausdorffDimension

/-!
# Schief's theorem

Let `F : TauCeti.IFS ι E` be a similarity system (`TauCeti.IFS.IsSimilarity`) with finitely many
maps on a finite-dimensional real normed space `E`, let `K` be an attractor of `F`, and let `s` be a
real number with `∑ i, F.ratio i ^ s = 1`. The theorem of Moran and Hutchinson says that `K` has
positive `s`-dimensional Hausdorff measure if `F` satisfies the open set condition. Schief's theorem
is the converse, in a strong form: if `0 < μH[s] K`, the open set condition holds with an open set
that meets `K` (`TauCeti.IFS.IsAttractor.strongOpenSetCondition_of_hausdorffMeasure_pos`). So the
open set condition, the strong open set condition and `0 < μH[s] K` are equivalent
(`TauCeti.IFS.IsAttractor.tfae_openSetCondition`).

The proof follows Bishop and Peres. Write `r_w` for the ratio of a word `w` and `K_w` for the image
of `K` under `w`, the *cylinder* of `w`.

* Suppose `0 < μH[s] K` and `θ > 0`. There is `δ > 0` such that `K_w` is not contained in the
  `δ r_v`-neighbourhood of `K_v` when `v` and `w` are incomparable words, neither a prefix of the
  other, and `r_w > θ r_v`. Otherwise an efficient cover of `K`, scaled by `v` and slightly
  enlarged, would cover both cylinders. As they overlap in a null set and the Hausdorff measure on
  `K` is bounded by every cover, the cover of `K` would not be efficient.
* The *neighbours* of a word `v` are the stopping words `w` at the scale `r_v` for which `K_w` meets
  the `r_v`-neighbourhood of `K_v`. Rescaled by `1 / r_v`, their cylinders are compact subsets of a
  fixed ball at pairwise Hausdorff distances bounded below, so their number is bounded.
* If `v` has the largest number of neighbours, every neighbour of `u ++ v` begins with `u`, for
  every word `u`. Hence for `i ≠ j` the cylinder of `i :: u ++ v` has distance at least
  `r_(i :: u ++ v)` from the image `F j '' K`.
* The union over all words `u` of the open `r_(u ++ v) / 2`-neighbourhoods of the cylinders of
  `u ++ v` is the open set of the strong open set condition.

Bishop and Peres take images of a neighbourhood of `K` under the words `u ++ v`. With neighbourhoods
of the cylinders in their place, the argument does not use that the maps are surjective, and only
the count of neighbours uses the normed space.

## References

* A. Schief, *Separation properties for self-similar sets*, Proc. Amer. Math. Soc. 122 (1994),
  111–115.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Theorem 9.6.1.
-/

public section

open Filter Function Metric MeasureTheory Set TopologicalSpace Topology
open scoped NNReal ENNReal

namespace TauCeti.IFS

variable {ι X : Type*} [MetricSpace X] {F : IFS ι X} {K : Set X}

/-! ### Cylinders of comparable size are far apart -/

/-- Let the attractor `K` of a similarity system have positive `s`-dimensional Hausdorff measure,
where `∑ i, F.ratio i ^ s = 1`. For every `θ > 0` there is `δ > 0` such that the image of `K` under
a word `w` is not contained in the `δ * F.wordRatio v`-thickening of the image of `K` under a word
`v` incomparable to `w` with `θ * F.wordRatio v < F.wordRatio w`. -/
private theorem IsAttractor.exists_pos_not_wordMap_image_subset_thickening [Fintype ι]
    [MeasurableSpace X] [BorelSpace X] (hK : F.IsAttractor K) (hF : F.IsSimilarity) {s : ℝ}
    (hs : ∑ i, F.ratio i ^ s = 1) (hpos : 0 < μH[s] K) {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ v w : List ι, ¬v <+: w → ¬w <+: v →
      θ * F.wordRatio v < F.wordRatio w →
        ¬F.wordMap w '' K ⊆ thickening (δ * F.wordRatio v) (F.wordMap v '' K) := by
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  have hfin : μH[s] K ≠ ∞ := (hK.hausdorffMeasure_lt_top hs).ne
  have hθs : (θ : ℝ≥0∞) ^ s ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hθ.ne']
  -- A finite cover of `K` whose sum stays below `(1 + θ ^ s) * μH[s] K` after a small enlargement.
  obtain ⟨t, J, hKt, δ, hδ₀, hδ⟩ := hK.isCompact.exists_finset_cover_sum_ediam_add_rpow_lt
    (ENNReal.lt_add_right hfin (mul_ne_zero hθs hpos.ne'))
  refine ⟨δ, hδ₀, fun v w hvw hwv hlt hsub ↦ hδ.not_ge ?_⟩
  set r := F.wordRatio v
  have hr₀ : 0 < r := F.wordRatio_pos v
  have hrs₀ : (r : ℝ≥0∞) ^ s ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hr₀.ne']
  have hrs : (r : ℝ≥0∞) ^ s ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hs₀ ENNReal.coe_ne_top
  -- Scaled by the word `v` and thickened, the cover covers both cylinders.
  let T (n : J) : Set X := thickening (δ * r : ℝ≥0) (F.wordMap v '' t n)
  have hcover : F.wordMap v '' K ∪ F.wordMap w '' K ⊆ ⋃ n, T n := by
    have hv := (image_mono hKt).trans_eq (image_iUnion (f := F.wordMap v))
    have hthick : thickening (δ * r : ℝ≥0) (F.wordMap v '' K) ⊆ ⋃ n, T n := by
      simpa only [T, thickening_iUnion] using thickening_subset_of_subset _ hv
    refine union_subset ((self_subset_thickening ?_ _).trans hthick) (hsub.trans ?_)
    · exact NNReal.coe_pos.2 (mul_pos hδ₀ hr₀)
    · simpa using hthick
  have hdiam (n : J) : ediam (T n) ≤ r * (ediam (t n) + 2 * δ) := by
    refine (ediam_thickening_le _).trans ?_
    grw [F.ediam_wordMap_image_le]
    rw [ENNReal.coe_mul]
    exact (by ring : (r : ℝ≥0∞) * ediam (t n) + 2 * (δ * r) = r * (ediam (t n) + 2 * δ)).le
  have hmeas : MeasurableSet (F.wordMap w '' K) :=
    (hK.isCompact.image (F.lipschitzWith_wordMap w).continuous).isClosed.measurableSet
  refine (ENNReal.mul_le_mul_iff_right hrs₀ hrs).1 ?_
  calc (r : ℝ≥0∞) ^ s * (μH[s] K + (θ : ℝ≥0∞) ^ s * μH[s] K)
      = (r : ℝ≥0∞) ^ s * μH[s] K + ((θ * r : ℝ≥0) : ℝ≥0∞) ^ s * μH[s] K := by
        rw [ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hs₀]
        ring
    _ ≤ (r : ℝ≥0∞) ^ s * μH[s] K + (F.wordRatio w : ℝ≥0∞) ^ s * μH[s] K := by gcongr
    _ = μH[s] (F.wordMap v '' K ∪ F.wordMap w '' K) := by
        rw [← hF.hausdorffMeasure_wordMap_image hs₀, ← hF.hausdorffMeasure_wordMap_image hs₀,
          ← measure_union_add_inter _ hmeas,
          hK.hausdorffMeasure_wordMap_image_inter_eq_zero hs hvw hwv, add_zero]
    _ ≤ ∑' n, ⨆ _ : (T n).Nonempty, ediam (T n) ^ s :=
        hK.hausdorffMeasure_le_tsum hs
          (union_subset (hK.wordMap_image_subset v) (hK.wordMap_image_subset w)) hcover
    _ ≤ ∑' n : J, ((r : ℝ≥0∞) * (ediam (t n) + 2 * δ)) ^ s :=
        tsum_le_tsum fun n ↦ iSup_le fun _ ↦ ENNReal.rpow_le_rpow (hdiam n) hs₀
    _ = (r : ℝ≥0∞) ^ s * ∑ n ∈ J, (ediam (t n) + 2 * δ) ^ s := by
        rw [tsum_fintype, Finset.mul_sum, ← Finset.sum_coe_sort J]
        exact Finset.sum_congr rfl fun n _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hs₀

/-! ### Neighbouring words -/

variable (F K) in
/-- The *neighbours* of a word `v`: the stopping words at the scale `F.wordRatio v` whose image of
`K` meets the open `F.wordRatio v`-neighbourhood of the image of `K` under `v`. -/
private def neighbours (v : List ι) : Set (List ι) :=
  {w | w ∈ F.stoppingWords (F.wordRatio v) ∧
    (F.wordMap w '' K ∩ thickening (F.wordRatio v) (F.wordMap v '' K)).Nonempty}

private theorem finite_neighbours [Finite ι] (v : List ι) : (F.neighbours K v).Finite :=
  (F.finite_stoppingWords _).subset fun _ hw ↦ hw.1

/-- Prepending a word `u` sends the neighbours of `v` to neighbours of `u ++ v`. -/
private theorem append_mem_neighbours (u : List ι) {v w : List ι} (hw : w ∈ F.neighbours K v) :
    u ++ w ∈ F.neighbours K (u ++ v) := by
  obtain ⟨hws, y, hy, hyv⟩ := hw
  obtain ⟨hw₁, hw₂⟩ := mem_stoppingWords.1 hws
  obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 hyv
  have hu : (0 : ℝ) < F.wordRatio u := NNReal.coe_pos.2 (F.wordRatio_pos u)
  refine ⟨?_, F.wordMap u y, ?_, mem_thickening_iff.2 ⟨F.wordMap u z, ?_, ?_⟩⟩
  · rw [mem_stoppingWords, List.dropLast_append_of_ne_nil (ne_nil_of_mem_stoppingWords hws)]
    simp only [wordRatio_append]
    exact ⟨mul_le_mul_right hw₁ _, mul_lt_mul_of_pos_left hw₂ (F.wordRatio_pos u)⟩
  · rw [wordMap_append, image_comp]
    exact mem_image_of_mem _ hy
  · rw [wordMap_append, image_comp]
    exact mem_image_of_mem _ hz
  · rw [wordRatio_append, NNReal.coe_mul]
    exact ((F.lipschitzWith_wordMap u).dist_le_mul y z).trans_lt (mul_lt_mul_of_pos_left hyz hu)

/-- If the numbers of neighbours are bounded, there is a word `v` such that, for every word `u`,
every neighbour of `u ++ v` begins with `u`. -/
private theorem exists_forall_prefix_of_mem_neighbours [Finite ι] {N : ℕ}
    (hN : ∀ v, (F.neighbours K v).ncard ≤ N) :
    ∃ v, ∀ u, ∀ w ∈ F.neighbours K (u ++ v), u <+: w := by
  -- Take `v` with the largest number of neighbours.
  have hbdd : BddAbove (range fun v ↦ (F.neighbours K v).ncard) := ⟨N, forall_mem_range.2 hN⟩
  obtain ⟨v, hv⟩ := Nat.sSup_mem (range_nonempty _) hbdd
  refine ⟨v, fun u w hw ↦ ?_⟩
  have heq : (u ++ ·) '' F.neighbours K v = F.neighbours K (u ++ v) := by
    refine eq_of_subset_of_ncard_le (image_subset_iff.2 fun w hw ↦ append_mem_neighbours u hw) ?_
      (finite_neighbours _)
    rw [ncard_image_of_injective _ (List.append_right_injective u)]
    exact (le_csSup hbdd (mem_range_self (u ++ v))).trans_eq hv.symm
  obtain ⟨w, -, rfl⟩ := heq.ge hw
  exact List.prefix_append u w

/-- If every neighbour of `i :: u` begins with `i`, then the image of the attractor under a map
`F j`, `j ≠ i`, keeps distance `F.wordRatio (i :: u)` from its image under the word `i :: u`. -/
private theorem IsAttractor.wordRatio_le_dist_of_forall_prefix [Finite ι] (hK : F.IsAttractor K)
    {i j : ι} (hij : i ≠ j) {u : List ι} (hu : ∀ w ∈ F.neighbours K (i :: u), [i] <+: w) {x y : X}
    (hx : x ∈ F.wordMap (i :: u) '' K) (hy : y ∈ F j '' K) :
    F.wordRatio (i :: u) ≤ dist y x := by
  by_contra! hlt
  obtain ⟨z, hz, rfl⟩ := hy
  have hρ₁ : F.wordRatio (i :: u) < 1 := by
    rw [wordRatio_cons]
    exact (mul_le_of_le_one_right' (F.wordRatio_le_one u)).trans_lt (F.ratio_lt_one i)
  -- A stopping word beginning with `j` whose image of `K` contains the point.
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (F.wordRatio_pos (i :: u)) F.maxRatio_lt_one
  obtain ⟨v, rfl, hzv⟩ := hK.exists_mem_wordMap_image hz n
  have hjv : F.wordRatio (j :: v) ≤ F.wordRatio (i :: u) := by
    rw [wordRatio_cons]
    exact (mul_le_of_le_one_left' (F.ratio_le_one j)).trans
      ((F.wordRatio_le_maxRatio_pow v).trans hn.le)
  obtain ⟨w, hw, a, ha⟩ := exists_mem_stoppingWords_prefix hρ₁ hjv
  have hyw : F j z ∈ F.wordMap w '' K := by
    have h : F j z ∈ F.wordMap (j :: v) '' K := by
      rw [wordMap_cons, image_comp]
      exact mem_image_of_mem _ hzv
    rw [← ha, wordMap_append, image_comp] at h
    exact image_mono (hK.wordMap_image_subset a) h
  obtain ⟨b, rfl⟩ := hu w ⟨hw, _, hyw, mem_thickening_iff.2 ⟨x, hx, hlt⟩⟩
  exact hij (List.cons.inj ha).1

/-- The image of an attractor `K` under a neighbour of `v` lies within distance
`F.wordRatio v * (2 * diam K + 1)` of every point of its image under `v`. -/
private theorem IsAttractor.dist_wordMap_le_of_mem_neighbours (hK : F.IsAttractor K)
    {v w : List ι} (hw : w ∈ F.neighbours K v) {x c : X} (hx : x ∈ K) (hc : c ∈ K) :
    dist (F.wordMap w x) (F.wordMap v c) ≤ F.wordRatio v * (2 * diam K + 1) := by
  obtain ⟨hw, _, ⟨a, ha, rfl⟩, hyv⟩ := hw
  obtain ⟨_, ⟨k, hk, rfl⟩, hyk⟩ := mem_thickening_iff.1 hyv
  have hwr : (F.wordRatio w : ℝ) ≤ F.wordRatio v := (mem_stoppingWords.1 hw).1
  have h₁ : dist (F.wordMap w x) (F.wordMap w a) ≤ F.wordRatio v * diam K :=
    ((F.lipschitzWith_wordMap w).dist_le_mul x a).trans
      (by gcongr; exact dist_le_diam_of_mem hK.isCompact.isBounded hx ha)
  have h₂ : dist (F.wordMap v k) (F.wordMap v c) ≤ F.wordRatio v * diam K :=
    ((F.lipschitzWith_wordMap v).dist_le_mul k c).trans
      (by gcongr; exact dist_le_diam_of_mem hK.isCompact.isBounded hk hc)
  have h₃ := dist_triangle4 (F.wordMap w x) (F.wordMap w a) (F.wordMap v k) (F.wordMap v c)
  linarith

/-- An attractor whose words have a bounded number of neighbours satisfies the strong open set
condition. -/
private theorem IsAttractor.strongOpenSetCondition_of_ncard_neighbours_le [Finite ι]
    (hK : F.IsAttractor K) {N : ℕ} (hN : ∀ v, (F.neighbours K v).ncard ≤ N) :
    F.StrongOpenSetCondition K := by
  obtain ⟨v, hv⟩ := exists_forall_prefix_of_mem_neighbours hN
  -- The open set is the union of neighbourhoods of the cylinders of the words `u ++ v`.
  let V (u : List ι) : Set X :=
    thickening (F.wordRatio (u ++ v) / 2 : ℝ) (F.wordMap (u ++ v) '' K)
  have hV (i : ι) (u : List ι) : MapsTo (F i) (V u) (V (i :: u)) := fun y hy ↦ by
    obtain ⟨_, ⟨k, hk, rfl⟩, hyk⟩ := mem_thickening_iff.1 hy
    refine mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hk, ?_⟩
    simp only [List.cons_append, wordMap_cons, wordRatio_cons, NNReal.coe_mul, comp_apply]
    calc dist (F i y) (F i (F.wordMap (u ++ v) k))
        ≤ F.ratio i * dist y (F.wordMap (u ++ v) k) := (F.lipschitz i).dist_le_mul _ _
      _ < F.ratio i * (F.wordRatio (u ++ v) / 2) :=
          mul_lt_mul_of_pos_left hyk (NNReal.coe_pos.2 (F.ratio_pos i))
      _ = F.ratio i * F.wordRatio (u ++ v) / 2 := by ring
  -- Points of `V (i :: u)` and `V (j :: u')` for `i ≠ j` lie near cylinders that are far apart.
  have hle {i j : ι} (hij : i ≠ j) {u u' : List ι} {x x' : X}
      (hx : x ∈ F.wordMap (i :: u ++ v) '' K) (hx' : x' ∈ F.wordMap (j :: u' ++ v) '' K) :
      F.wordRatio (i :: u ++ v) ≤ dist x' x := by
    refine hK.wordRatio_le_dist_of_forall_prefix hij (u := u ++ v) (fun w hw ↦ ?_) hx ?_
    · exact (List.prefix_append [i] u).trans (hv (i :: u) w hw)
    · rw [List.cons_append, wordMap_cons, image_comp] at hx'
      exact image_mono (hK.wordMap_image_subset _) hx'
  refine strongOpenSetCondition_iff.2 ⟨⋃ u, V u, isOpen_iUnion fun u ↦ isOpen_thickening, ?_,
    fun i ↦ mapsTo_iUnion.2 fun u ↦ (hV i u).mono_right (subset_iUnion V _), fun i j hij ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hK.nonempty.image (F.wordMap ([] ++ v))
    exact ⟨k, mem_iUnion.2 ⟨[], self_subset_thickening
      (half_pos (NNReal.coe_pos.2 (F.wordRatio_pos _))) _ hk⟩, hK.wordMap_image_subset _ hk⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy'⟩
    obtain ⟨u, hu⟩ := mem_iUnion.1 hy
    obtain ⟨u', hu'⟩ := mem_iUnion.1 hy'
    obtain ⟨x, hx, hyx⟩ := mem_thickening_iff.1 (hV i u hu)
    obtain ⟨x', hx', hyx'⟩ := mem_thickening_iff.1 (hyy' ▸ hV j u' hu')
    have h₁ := hle hij hx hx'
    have h₂ := hle hij.symm hx' hx
    have h₃ := dist_triangle_left x x' (F i y)
    rw [dist_comm] at h₁
    linarith

/-! ### Schief's theorem -/

namespace IsAttractor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : IFS ι E} {K : Set E}

/-- In a finite-dimensional real normed space, the number of neighbours of a word `v` is bounded
independently of `v` as soon as, for some `η > 0`, the image of the attractor `K` under a neighbour
of `v` is never contained in the `η * F.wordRatio v`-thickening of its image under another one. -/
private theorem exists_forall_ncard_neighbours_le (hK : F.IsAttractor K) {η : ℝ≥0} (hη : 0 < η)
    (h : ∀ v, ∀ w ∈ F.neighbours K v, ∀ w' ∈ F.neighbours K v, w ≠ w' →
      ¬F.wordMap w '' K ⊆ thickening (η * F.wordRatio v) (F.wordMap w' '' K)) :
    ∃ N, ∀ v, (F.neighbours K v).ncard ≤ N := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨c, hc⟩ := hK.nonempty
  -- The nonempty compact subsets of a fixed ball form a totally bounded set.
  let S : Set (NonemptyCompacts E) := {A | (A : Set E) ⊆ closedBall 0 (2 * diam K + 1)}
  have hS : packingNumber (η / 2) S ≠ ⊤ :=
    (NonemptyCompacts.totallyBounded_subsets_of_totallyBounded
      (isCompact_closedBall _ _).totallyBounded).packingNumber_ne_top (half_pos hη).ne'
  refine ⟨(packingNumber (η / 2) S).toNat, fun v ↦ ?_⟩
  set r := F.wordRatio v
  have hr₀ : (0 : ℝ) < r := NNReal.coe_pos.2 (F.wordRatio_pos v)
  -- Rescale the image of `K` under `v` to unit size, and with it those under its neighbours.
  let g (x : E) : E := (r : ℝ)⁻¹ • (x - F.wordMap v c)
  have hg (x y : E) : dist (g x) (g y) = (r : ℝ)⁻¹ * dist x y := by
    simp only [g, dist_smul₀, dist_sub_right, norm_inv, NNReal.norm_eq]
  have hgc : Continuous g := by fun_prop
  let Φ (w : List ι) : NonemptyCompacts E :=
    hK.toNonemptyCompacts.map (g ∘ F.wordMap w) (hgc.comp (F.lipschitzWith_wordMap w).continuous)
  have hΦ (w : List ι) : (Φ w : Set E) = g '' (F.wordMap w '' K) := by
    simp only [Φ, NonemptyCompacts.coe_map, coe_toNonemptyCompacts, image_comp]
  have hΦS : Φ '' F.neighbours K v ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [S, mem_ofPred_eq, hΦ, image_subset_iff]
    intro x hx
    have h₀ : g (F.wordMap v c) = 0 := by simp [g]
    rw [mem_preimage, mem_preimage, mem_closedBall, ← h₀, hg, inv_mul_le_iff₀ hr₀]
    exact hK.dist_wordMap_le_of_mem_neighbours hw hx hc
  -- Distinct neighbours give rescaled images at Hausdorff distance more than `η / 2`.
  have hsep : ∀ w ∈ F.neighbours K v, ∀ w' ∈ F.neighbours K v, w ≠ w' →
      ((η / 2 : ℝ≥0) : ℝ≥0∞) < edist (Φ w) (Φ w') := by
    intro w hw w' hw' hne
    by_contra! hle
    refine h v w hw w' hw' hne fun y hy ↦ ?_
    have hy' : infEDist (g y) (Φ w' : Set E) < η :=
      (infEDist_le_hausdorffEDist_of_mem (hΦ w ▸ mem_image_of_mem g hy)).trans_lt
        (hle.trans_lt (ENNReal.coe_lt_coe.2 (half_lt_self hη)))
    obtain ⟨_, hx, hyx⟩ := infEDist_lt_iff.1 hy'
    rw [hΦ] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    refine mem_thickening_iff.2 ⟨x, hx, ?_⟩
    rw [edist_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist, hg, inv_mul_lt_iff₀ hr₀] at hyx
    rwa [mul_comm]
  have hinj : InjOn Φ (F.neighbours K v) := fun w hw w' hw' heq ↦ by
    by_contra hne
    simpa [heq] using hsep w hw w' hw' hne
  have hsep' : IsSeparated (η / 2 : ℝ≥0) (Φ '' F.neighbours K v) :=
    hinj.pairwise_image.2 fun w hw w' hw' hne ↦ hsep w hw w' hw' hne
  exact ENat.toNat_le_toNat (hinj.encard_image.symm.trans_le (hsep'.encard_le_packingNumber hΦS)) hS

variable [Fintype ι] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- **Schief's theorem: positive measure implies the strong open set condition.** Let `F` be a
similarity system with finitely many maps on a finite-dimensional real normed space, `K` an
attractor of `F` and `s` a real number with `∑ i, F.ratio i ^ s = 1`. If the `s`-dimensional
Hausdorff measure of `K` is positive, then the open set condition holds with an open set that meets
`K` (Schief 1994; Bishop and Peres, Theorem 9.6.1). -/
theorem strongOpenSetCondition_of_hausdorffMeasure_pos (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (hs : ∑ i, F.ratio i ^ s = 1) (hpos : 0 < μH[s] K) : F.StrongOpenSetCondition K := by
  have : Nonempty ι := hK.nonempty_index
  have hθ := F.iInf_ratio_pos
  set θ := ⨅ i, F.ratio i
  obtain ⟨δ, hδ₀, hδ⟩ := hK.exists_pos_not_wordMap_image_subset_thickening hF hs hpos hθ
  obtain ⟨N, hN⟩ := hK.exists_forall_ncard_neighbours_le (mul_pos hδ₀ hθ)
    fun v w hw w' hw' hne hsub ↦ by
      -- Distinct neighbours of `v` are incomparable and have ratios between `θ * r_v` and `r_v`.
      have hr' : (θ * F.wordRatio v : ℝ) ≤ F.wordRatio w' := by
        rw [mul_comm]
        exact_mod_cast (mul_iInf_ratio_lt_wordRatio hw'.1).le
      refine hδ w' w (fun h ↦ hne (eq_of_prefix_of_mem_stoppingWords hw'.1 hw.1 h).symm)
        (fun h ↦ hne (eq_of_prefix_of_mem_stoppingWords hw.1 hw'.1 h)) ?_
        (hsub.trans (thickening_mono ?_ _))
      · refine lt_of_le_of_lt ?_ (mul_iInf_ratio_lt_wordRatio hw.1)
        rw [mul_comm]
        gcongr
        exact (mem_stoppingWords.1 hw'.1).1
      · rw [NNReal.coe_mul, mul_assoc]
        gcongr
  exact hK.strongOpenSetCondition_of_ncard_neighbours_le hN

/-- **Schief's theorem.** Let `F` be a similarity system with finitely many maps on a
finite-dimensional real normed space, `K` an attractor of `F` and `s` a real number with
`∑ i, F.ratio i ^ s = 1`. The open set condition, the strong open set condition and the positivity
of the `s`-dimensional Hausdorff measure of `K` are equivalent (Schief 1994; Bishop and Peres,
Theorem 9.6.1). -/
theorem tfae_openSetCondition (hK : F.IsAttractor K) (hF : F.IsSimilarity)
    (hs : ∑ i, F.ratio i ^ s = 1) :
    List.TFAE [F.OpenSetCondition, F.StrongOpenSetCondition K, 0 < μH[s] K] := by
  tfae_have 2 → 1 := StrongOpenSetCondition.openSetCondition
  tfae_have 1 → 3 := fun h ↦ hK.hausdorffMeasure_pos_of_openSetCondition hF h hs
  tfae_have 3 → 2 := hK.strongOpenSetCondition_of_hausdorffMeasure_pos hF hs
  tfae_finish

end IsAttractor

end TauCeti.IFS
