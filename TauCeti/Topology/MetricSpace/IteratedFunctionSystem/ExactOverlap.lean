/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.OpenSetCondition
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Dimension

/-!
# Exact overlaps lower the dimension of an attractor

Let `F : TauCeti.IFS ι X` be an iterated function system with finitely many maps, `K` an attractor
of `F` and `s` a real number with `∑ i, F.ratio i ^ s = 1`. The dimensions of `K` are at most `s`.
They are strictly smaller if the image of `K` under some word `v` lies in its image under a word `w`
and neither word is a prefix of the other
(`TauCeti.IFS.IsAttractor.upperBoxDim_lt_of_wordMap_image_subset`). This happens in particular when
a similarity system has an *exact overlap*: two different words with the same composite map
(`TauCeti.IFS.IsAttractor.upperBoxDim_lt_of_wordMap_eq`). Then `K` has `s`-dimensional Hausdorff
measure zero (`TauCeti.IFS.IsAttractor.hausdorffMeasure_eq_zero_of_wordMap_image_subset`), and the
open set condition fails (`TauCeti.IFS.IsSimilarity.not_openSetCondition_of_wordMap_eq`).

The reason is that the words that extend `v` are not needed to cover `K`. A family of nonempty words
is itself an iterated function system, `TauCeti.IFS.wordSystem`, with the composites of the words as
maps and the ratios of the words as ratios. The words of a large length `n` that do not extend `v`
give a system with the same attractor `K`
(`TauCeti.IFS.IsAttractor.wordSystem_not_prefix`), and the `s`-th powers of its ratios sum to less
than `1`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, sections 2.1 and 9.6.
-/

public section

open Function MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti.IFS

variable {ι κ X : Type*} [MetricSpace X] {F : IFS ι X} {K : Set X} {v w : List ι}

/-! ### The system of a family of words -/

variable (F) in
/-- The iterated function system of a family `u` of nonempty words: its maps are the composites
`F.wordMap (u k)`, with the ratios `F.wordRatio (u k)`. -/
noncomputable def wordSystem (u : κ → List ι) (hu : ∀ k, u k ≠ []) : IFS κ X where
  toFun k := F.wordMap (u k)
  ratio k := F.wordRatio (u k)
  ratio_pos k := F.wordRatio_pos (u k)
  ratio_lt_one k := F.wordRatio_lt_one (hu k)
  lipschitz k := F.lipschitzWith_wordMap (u k)

@[simp]
theorem wordSystem_apply (u : κ → List ι) (hu : ∀ k, u k ≠ []) (k : κ) :
    F.wordSystem u hu k = F.wordMap (u k) :=
  (rfl)

@[simp]
theorem wordSystem_ratio (u : κ → List ι) (hu : ∀ k, u k ≠ []) (k : κ) :
    (F.wordSystem u hu).ratio k = F.wordRatio (u k) :=
  (rfl)

/-- The composites of nonempty words in a similarity system form a similarity system. -/
theorem IsSimilarity.wordSystem (hF : F.IsSimilarity) (u : κ → List ι) (hu : ∀ k, u k ≠ []) :
    (F.wordSystem u hu).IsSimilarity :=
  ⟨fun k ↦ hF.dist_wordMap (u k)⟩

/-- If the images of an attractor under a family of nonempty words cover it, then it is an attractor
of the system of these words. -/
theorem IsAttractor.wordSystem (hK : F.IsAttractor K) {u : κ → List ι} (hu : ∀ k, u k ≠ [])
    (hcover : K ⊆ ⋃ k, F.wordMap (u k) '' K) : (F.wordSystem u hu).IsAttractor K where
  isCompact := hK.isCompact
  nonempty := hK.nonempty
  iUnion_image_eq := (iUnion_subset fun k ↦ hK.wordMap_image_subset (u k)).antisymm hcover

/-- Let `v` and `w` be words of length at most `n`, neither a prefix of the other, such that the
image of an attractor `K` under `v` lies in its image under `w`. Then `K` is also an attractor of
the system of the words of length `n` that do not extend `v`. -/
theorem IsAttractor.wordSystem_not_prefix (hK : F.IsAttractor K) (hvw : ¬v <+: w) (hwv : ¬w <+: v)
    (h : F.wordMap v '' K ⊆ F.wordMap w '' K) {n : ℕ} (hw : w.length ≤ n)
    (hn : ∀ u : {u : Fin n → ι // ¬v <+: List.ofFn u}, List.ofFn u.val ≠ []) :
    (F.wordSystem (fun u : {u : Fin n → ι // ¬v <+: List.ofFn u} ↦ List.ofFn u.val) hn).IsAttractor
      K := by
  refine hK.wordSystem hn fun x hx ↦ ?_
  suffices ∃ u : List ι, u.length = n ∧ ¬v <+: u ∧ x ∈ F.wordMap u '' K by
    obtain ⟨u, rfl, hvu, hxu⟩ := this
    exact mem_iUnion.2 ⟨⟨u.get, by rwa [List.ofFn_get]⟩, by rwa [List.ofFn_get]⟩
  obtain ⟨u, hun, hxu⟩ := hK.exists_mem_wordMap_image hx n
  by_cases hvu : v <+: u
  · -- `x` lies in the image under `v`, hence in that under `w`, hence under an extension of `w`.
    obtain ⟨t, rfl⟩ := hvu
    rw [wordMap_append, image_comp] at hxu
    obtain ⟨y, hy, rfl⟩ := h (image_mono (hK.wordMap_image_subset t) hxu)
    obtain ⟨t', ht', hyt⟩ := hK.exists_mem_wordMap_image hy (n - w.length)
    refine ⟨w ++ t', by simp [ht', hw], fun hv ↦ ?_, ?_⟩
    · exact (List.prefix_or_prefix_of_prefix hv (List.prefix_append w t')).elim hvw hwv
    · rw [wordMap_append, image_comp]
      exact mem_image_of_mem _ hyt
  · exact ⟨u, hun, hvu, hxu⟩

/-! ### The dimension drops -/

namespace IsAttractor

variable [Fintype ι] {s : ℝ}

/-- **Overlapping images lower the dimension.** Let `K` be an attractor of a system with finitely
many maps and `∑ i, F.ratio i ^ s = 1`. If the image of `K` under a word `v` lies in its image under
a word `w`, and neither word is a prefix of the other, then the upper box-counting dimension of `K`
is less than `s`. -/
theorem upperBoxDim_lt_of_wordMap_image_subset (hK : F.IsAttractor K)
    (hs : ∑ i, F.ratio i ^ s = 1) (hvw : ¬v <+: w) (hwv : ¬w <+: v)
    (h : F.wordMap v '' K ⊆ F.wordMap w '' K) : upperBoxDim K < ENNReal.ofReal s := by
  classical
  -- The words of length `n` that do not extend `v` have the attractor `K`.
  set n := max v.length w.length
  have hv₀ : v ≠ [] := fun hv ↦ hvw (hv ▸ List.nil_prefix)
  have hn₀ : n ≠ 0 := by simp [n, hv₀]
  have hne (u : Fin n → ι) : List.ofFn u ≠ [] := by simpa using hn₀
  have hG := hK.wordSystem_not_prefix hvw hwv h (n := n) (le_max_right _ _) fun u ↦ hne u
  set G := F.wordSystem (fun u : {u : Fin n → ι // ¬v <+: List.ofFn u} ↦ List.ofFn u.val)
    fun u ↦ hne u
  have : Nonempty {u : Fin n → ι // ¬v <+: List.ofFn u} := hG.nonempty_index
  obtain ⟨t, ht, -⟩ := NNReal.existsUnique_sum_rpow_eq_one G.ratio_pos G.ratio_lt_one
  -- A word of length `n` that extends `v` is missing in the sum over the ratios of `G`.
  obtain ⟨i⟩ := hK.nonempty_index
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ι, List.ofFn a = v ++ List.replicate (n - v.length) i := by
    have hl : (v ++ List.replicate (n - v.length) i).length = n := by simp [n]
    exact ⟨fun k ↦ (v ++ List.replicate (n - v.length) i).get (k.cast hl.symm),
      List.ext_get (by simp [n]) (by simp)⟩
  have hlt : ∑ u, G.ratio u ^ s < 1 := by
    calc ∑ u, G.ratio u ^ s
        = ∑ u : Fin n → ι with ¬v <+: List.ofFn u, F.wordRatio (List.ofFn u) ^ s :=
          (Finset.sum_subtype _ (by simp) fun u ↦ F.wordRatio (List.ofFn u) ^ s).symm
      _ < ∑ u : Fin n → ι, F.wordRatio (List.ofFn u) ^ s :=
          Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) (Finset.mem_univ a)
            (by simp [ha]) (NNReal.rpow_pos (F.wordRatio_pos _)) fun _ _ _ ↦ zero_le
      _ = 1 := by rw [F.sum_wordRatio_ofFn_rpow, hs, one_pow]
  have hts : t < s :=
    (NNReal.strictAnti_sum_rpow G.ratio_pos G.ratio_lt_one).lt_iff_gt.1 (hlt.trans_eq ht.symm)
  exact (hG.upperBoxDim_le ht).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (NNReal.nonneg_of_sum_rpow_eq_one G.ratio_lt_one ht)).2 hts)

/-- If the image of an attractor `K` under a word lies in its image under another word, and neither
word is a prefix of the other, then `K` has `s`-dimensional Hausdorff measure zero, where
`∑ i, F.ratio i ^ s = 1`. -/
theorem hausdorffMeasure_eq_zero_of_wordMap_image_subset [MeasurableSpace X] [BorelSpace X]
    (hK : F.IsAttractor K) (hs : ∑ i, F.ratio i ^ s = 1) (hvw : ¬v <+: w) (hwv : ¬w <+: v)
    (h : F.wordMap v '' K ⊆ F.wordMap w '' K) : μH[s] K = 0 := by
  lift s to ℝ≥0 using NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  refine hausdorffMeasure_of_dimH_lt ((dimH_le_upperBoxDim K).trans_lt ?_)
  simpa using hK.upperBoxDim_lt_of_wordMap_image_subset hs hvw hwv h

end IsAttractor

/-! ### Exact overlaps in similarity systems -/

/-- In a similarity system on a space with more than one point, two different words with the same
composite map are not prefixes of each other. -/
theorem IsSimilarity.not_prefix_of_wordMap_eq [Nontrivial X] (hF : F.IsSimilarity) (hvw : v ≠ w)
    (h : F.wordMap v = F.wordMap w) : ¬v <+: w := by
  rintro ⟨u, rfl⟩
  have hu : u ≠ [] := by simpa using hvw
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  -- The composite of `u` is the identity, but it multiplies distances by a factor less than `1`.
  have hid (z : X) : F.wordMap u z = z :=
    F.wordMap_injective hF.injective v (by simpa using (congrFun h z).symm)
  have hd := hF.dist_wordMap u x y
  rw [hid, hid] at hd
  have : (F.wordRatio u : ℝ) < 1 := by exact_mod_cast F.wordRatio_lt_one hu
  nlinarith [dist_pos.2 hxy]

/-- **Exact overlaps lower the dimension.** Let `K` be an attractor of a similarity system with
finitely many maps on a space with more than one point, and `∑ i, F.ratio i ^ s = 1`. If two
different words have the same composite map, then the upper box-counting dimension of `K` is less
than `s`. -/
theorem IsAttractor.upperBoxDim_lt_of_wordMap_eq [Fintype ι] [Nontrivial X] {s : ℝ}
    (hK : F.IsAttractor K) (hF : F.IsSimilarity) (hs : ∑ i, F.ratio i ^ s = 1) (hvw : v ≠ w)
    (h : F.wordMap v = F.wordMap w) : upperBoxDim K < ENNReal.ofReal s :=
  hK.upperBoxDim_lt_of_wordMap_image_subset hs (hF.not_prefix_of_wordMap_eq hvw h)
    (hF.not_prefix_of_wordMap_eq hvw.symm h.symm) (by rw [h])

/-- **Exact overlaps violate the open set condition.** If two different words of a similarity system
on a space with more than one point have the same composite map, then the system does not satisfy
the open set condition. -/
theorem IsSimilarity.not_openSetCondition_of_wordMap_eq [Nontrivial X] (hF : F.IsSimilarity)
    (hvw : v ≠ w) (h : F.wordMap v = F.wordMap w) : ¬F.OpenSetCondition := fun hO ↦ by
  obtain ⟨U, -, hU₀, hU, hdisj⟩ := openSetCondition_iff.1 hO
  have hd := disjoint_wordMap_image (fun i ↦ (hF.injective i).injOn) hU hdisj
    (hF.not_prefix_of_wordMap_eq hvw h) (hF.not_prefix_of_wordMap_eq hvw.symm h.symm)
  rw [h, disjoint_self] at hd
  exact (hU₀.image _).ne_empty hd

end TauCeti.IFS
