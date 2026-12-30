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

import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.NaturalMeasure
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

The converse holds in every metric space and for arbitrary contractions with Lipschitz bounds
`F.ratio i`; only the theorem of Moran and Hutchinson uses the normed space and the similarities.
The proof of the converse follows Bishop and Peres, with a different count of neighbours. Write
`r_w` for the ratio of a word `w` and `K_w` for the image of `K` under `w`, the *cylinder* of `w`.

* The *neighbours* of a word `v` are the stopping words `w` at the scale `r_v` for which `K_w` meets
  the `r_v`-neighbourhood of `K_v`. Their cylinders overlap in null sets, each has measure
  `r_w ^ s * μH[s] K`, which is at least `(r_v * min rᵢ) ^ s * μH[s] K`, and their union has
  diameter at most a constant times `r_v`. As the Hausdorff measure on `K` is bounded by every
  cover, the measure of the union is at most a constant times `r_v ^ s`. So if `0 < μH[s] K`, the
  number of neighbours is bounded.
* If `v` has the largest number of neighbours, every neighbour of `u ++ v` begins with `u`, for
  every word `u`. Hence for `i ≠ j` the cylinder of `i :: u ++ v` has distance at least
  `r_(i :: u ++ v)` from the image `F j '' K`.
* The union over all words `u` of the open `r_(u ++ v) / 2`-neighbourhoods of the cylinders of
  `u ++ v` is the open set of the strong open set condition.

Bishop and Peres bound the number of neighbours by the compactness of a ball, and take images of a
neighbourhood of `K` under the words `u ++ v`. With neighbourhoods of the cylinders in their place,
the argument does not use that the maps are surjective.

## References

* A. Schief, *Separation properties for self-similar sets*, Proc. Amer. Math. Soc. 122 (1994),
  111–115.
* A. Schief, *Self-similar sets in complete metric spaces*, Proc. Amer. Math. Soc. 124 (1996),
  481–490.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Theorem 9.6.1.
-/

public section

open Function Metric MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti.IFS

variable {ι X : Type*} [MetricSpace X] {F : IFS ι X} {K : Set X}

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

/-- The images of an attractor `K` under the neighbours of `v` lie in a set of diameter at most a
constant times `F.wordRatio v`. -/
private theorem ediam_biUnion_neighbours_le (hK : F.IsAttractor K) (v : List ι) :
    ediam (⋃ w ∈ F.neighbours K v, F.wordMap w '' K) ≤
      F.wordRatio v * ENNReal.ofReal (2 * (2 * diam K + 1)) := by
  obtain ⟨c, hc⟩ := hK.nonempty
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (F.wordRatio v).coe_nonneg]
  refine ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
  obtain ⟨w, hw, a, ha, rfl⟩ := mem_iUnion₂.1 hx
  obtain ⟨w', hw', b, hb, rfl⟩ := mem_iUnion₂.1 hy
  have h₁ := hK.dist_wordMap_le_of_mem_neighbours hw ha hc
  have h₂ := hK.dist_wordMap_le_of_mem_neighbours hw' hb hc
  have h₃ := dist_triangle_right (F.wordMap w a) (F.wordMap w' b) (F.wordMap v c)
  linarith

variable [Fintype ι] [MeasurableSpace X] [BorelSpace X] {s : ℝ}

/-- The images of the attractor `K` under the neighbours of `v` overlap in null sets, and each has
at least the measure of `K` times the `s`-th power of `F.wordRatio v * ⨅ i, F.ratio i`. -/
private theorem ncard_neighbours_mul_le_hausdorffMeasure (hK : F.IsAttractor K)
    (hs : ∑ i, F.ratio i ^ s = 1) (v : List ι) :
    (F.neighbours K v).ncard * (((F.wordRatio v * ⨅ i, F.ratio i : ℝ≥0) : ℝ≥0∞) ^ s * μH[s] K) ≤
      μH[s] (⋃ w ∈ F.neighbours K v, F.wordMap w '' K) := by
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  have hfin : (F.neighbours K v).Finite := finite_neighbours v
  have hunion : μH[s] (⋃ w ∈ hfin.toFinset, F.wordMap w '' K) =
      ∑ w ∈ hfin.toFinset, μH[s] (F.wordMap w '' K) := by
    refine measure_biUnion_finset₀ (fun w hw w' hw' hne ↦ ?_) fun w _ ↦
      (hK.isCompact.image
        (F.lipschitzWith_wordMap w).continuous).isClosed.measurableSet.nullMeasurableSet
    -- Distinct stopping words at the same scale are incomparable.
    have hw := (hfin.mem_toFinset.1 hw).1
    have hw' := (hfin.mem_toFinset.1 hw').1
    exact hK.hausdorffMeasure_wordMap_image_inter_eq_zero hs
      (fun h ↦ hne (eq_of_prefix_of_mem_stoppingWords hw hw' h))
      fun h ↦ hne (eq_of_prefix_of_mem_stoppingWords hw' hw h).symm
  simp only [hfin.mem_toFinset] at hunion
  rw [hunion, ncard_eq_toFinset_card _ hfin, ← nsmul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun w hw ↦ ?_
  rw [hK.hausdorffMeasure_wordMap_image hs]
  gcongr
  exact (mul_iInf_ratio_lt_wordRatio (hfin.mem_toFinset.1 hw).1).le

/-- If the attractor `K` has positive `s`-dimensional Hausdorff measure, where
`∑ i, F.ratio i ^ s = 1`, then the number of neighbours of a word `v` is bounded independently of
`v`. -/
private theorem exists_forall_ncard_neighbours_le (hK : F.IsAttractor K)
    (hs : ∑ i, F.ratio i ^ s = 1) (hpos : 0 < μH[s] K) :
    ∃ N, ∀ v, (F.neighbours K v).ncard ≤ N := by
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  have : Nonempty ι := hK.nonempty_index
  have hθ := F.iInf_ratio_pos
  have hbound := hK.ncard_neighbours_mul_le_hausdorffMeasure hs
  set θ := ⨅ i, F.ratio i
  set C := ENNReal.ofReal (2 * (2 * diam K + 1))
  have hC : C ^ s ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hs₀ ENNReal.ofReal_ne_top
  have hm : (θ : ℝ≥0∞) ^ s * μH[s] K ≠ 0 :=
    mul_ne_zero (by simp [ENNReal.rpow_eq_zero_iff, hθ.ne']) hpos.ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hC hm)
  refine ⟨N, fun v ↦ ?_⟩
  set r := F.wordRatio v
  have hr₀ : r ≠ 0 := (F.wordRatio_pos v).ne'
  have hrs₀ : (r : ℝ≥0∞) ^ s ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hr₀]
  have hrs : (r : ℝ≥0∞) ^ s ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hs₀ ENNReal.coe_ne_top
  -- The union of the cylinders covers itself, so its measure is at most `(r * C) ^ s`.
  have hcount : (r : ℝ≥0∞) ^ s * ((F.neighbours K v).ncard * ((θ : ℝ≥0∞) ^ s * μH[s] K)) ≤
      (r : ℝ≥0∞) ^ s * C ^ s :=
    calc _ = (F.neighbours K v).ncard * (((r * θ : ℝ≥0) : ℝ≥0∞) ^ s * μH[s] K) := by
          rw [ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hs₀]
          ring
      _ ≤ ediam (⋃ w ∈ F.neighbours K v, F.wordMap w '' K) ^ s := by
          refine (hbound v).trans ((hK.hausdorffMeasure_le_tsum hs
            (iUnion₂_subset fun w _ ↦ hK.wordMap_image_subset w)
            (subset_iUnion (fun _ : Unit ↦ _) ())).trans ?_)
          simp
      _ ≤ _ := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hs₀]
          exact ENNReal.rpow_le_rpow (hK.ediam_biUnion_neighbours_le v) hs₀
  have h := (ENNReal.le_div_iff_mul_le (.inl hm) (.inr hC)).2
    ((ENNReal.mul_le_mul_iff_right hrs₀ hrs).1 hcount)
  exact_mod_cast (h.trans_lt hN).le

/-- **Schief's theorem: positive measure implies the strong open set condition.** Let `F` be an
iterated function system with finitely many maps on a metric space, `K` an attractor of `F` and `s`
a real number with `∑ i, F.ratio i ^ s = 1`. If the `s`-dimensional Hausdorff measure of `K` is
positive, then the open set condition holds with an open set that meets `K`. The maps need not be
similarities: the Lipschitz bounds `F.ratio i` suffice (for similarities, Schief 1994, and Bishop
and Peres, Theorem 9.6.1, in Euclidean space; Schief 1996 in complete metric spaces). -/
theorem strongOpenSetCondition_of_hausdorffMeasure_pos (hK : F.IsAttractor K)
    (hs : ∑ i, F.ratio i ^ s = 1) (hpos : 0 < μH[s] K) :
    F.StrongOpenSetCondition K :=
  let ⟨_, hN⟩ := hK.exists_forall_ncard_neighbours_le hs hpos
  hK.strongOpenSetCondition_of_ncard_neighbours_le hN

/-- **Schief's theorem.** Let `F` be a similarity system with finitely many maps on a
finite-dimensional real normed space, `K` an attractor of `F` and `s` a real number with
`∑ i, F.ratio i ^ s = 1`. The open set condition, the strong open set condition and the positivity
of the `s`-dimensional Hausdorff measure of `K` are equivalent (Schief 1994; Bishop and Peres,
Theorem 9.6.1). -/
theorem tfae_openSetCondition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : IFS ι E} {K : Set E}
    (hK : F.IsAttractor K) (hF : F.IsSimilarity) (hs : ∑ i, F.ratio i ^ s = 1) :
    List.TFAE [F.OpenSetCondition, F.StrongOpenSetCondition K, 0 < μH[s] K] := by
  tfae_have 2 → 1 := StrongOpenSetCondition.openSetCondition
  tfae_have 1 → 3 := fun h ↦ hK.hausdorffMeasure_pos_of_openSetCondition hF h hs.ge
  tfae_have 3 → 2 := hK.strongOpenSetCondition_of_hausdorffMeasure_pos hs
  tfae_finish

end IsAttractor

end TauCeti.IFS
