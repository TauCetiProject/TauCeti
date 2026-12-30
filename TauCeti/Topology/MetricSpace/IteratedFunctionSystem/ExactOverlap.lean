/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.OpenSetCondition

import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Dimension

/-!
# Exact overlaps lower the dimension of an attractor

Let `F : TauCeti.IFS ι X` be an iterated function system with finitely many maps, `K` an attractor
of `F` and `s` a real number with `∑ i, F.ratio i ^ s = 1`. The dimensions of `K` are at most `s`.
They are strictly smaller if the image of `K` under some word `v` lies in its image under a word `w`
and neither word is a prefix of the other
(`TauCeti.IFS.IsAttractor.upperBoxDim_lt_of_wordMap_image_subset`). Then `K` has `s`-dimensional
Hausdorff measure zero (`TauCeti.IFS.IsAttractor.hausdorffMeasure_eq_zero_of_wordMap_image_subset`).

Suppose now that the space has more than one point and that the maps are injective, as those of a
similarity system are. If the system has an *exact overlap*, that is, two different words with the
same composite map, then neither word is a prefix of the other, so the dimension of `K` is less than
`s` (`TauCeti.IFS.IsAttractor.upperBoxDim_lt_of_wordMap_eq`), and the open set condition fails
(`TauCeti.IFS.not_openSetCondition_of_wordMap_eq`).

The reason is that the words that extend `v` are not needed to cover `K`: for every `n > 0`, the
words of length `n` that do not extend `v` give a system (`TauCeti.IFS.wordSystem`) with the same
attractor `K` (`TauCeti.IFS.IsAttractor.wordSystem_not_prefix`). For large `n`, the `s`-th powers of
its ratios sum to less than `1`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, sections 2.1 and 9.6.
-/

public section

open Function MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti.IFS

variable {ι X : Type*} [MetricSpace X] {F : IFS ι X} {K : Set X} {v w : List ι}

/-! ### The words that do not extend a given word -/

/-- Let `v` and `w` be words, neither a prefix of the other, such that the image of an attractor `K`
under `v` lies in its image under `w`. Then, for every `n > 0`, `K` is also an attractor of the
system of the words of length `n` that do not extend `v`. -/
theorem IsAttractor.wordSystem_not_prefix (hK : F.IsAttractor K) (hvw : ¬v <+: w) (hwv : ¬w <+: v)
    (h : F.wordMap v '' K ⊆ F.wordMap w '' K) {n : ℕ} (hn : 0 < n) :
    (F.wordSystem (fun u : {u : Fin n → ι // ¬v <+: List.ofFn u} ↦ List.ofFn u.val)
      fun _ ↦ List.ofFn_eq_nil_iff.not.2 hn.ne').IsAttractor K := by
  refine hK.wordSystem _ fun x hx ↦ ?_
  suffices ∃ u : List ι, u.length = n ∧ ¬v <+: u ∧ x ∈ F.wordMap u '' K by
    obtain ⟨u, rfl, hvu, hxu⟩ := this
    exact mem_iUnion.2 ⟨⟨u.get, by rwa [List.ofFn_get]⟩, by rwa [List.ofFn_get]⟩
  obtain ⟨u, hun, hxu⟩ := hK.exists_mem_wordMap_image hx n
  by_cases hvu : v <+: u
  · -- `x` lies in the image under `v`, hence in that under `w`, hence under an extension `w ++ t'`
    -- of `w`, of which we take the first `n` letters.
    obtain ⟨t, rfl⟩ := hvu
    rw [wordMap_append, image_comp] at hxu
    obtain ⟨y, hy, rfl⟩ := h (image_mono (hK.wordMap_image_subset t) hxu)
    obtain ⟨t', ht', z, hz, rfl⟩ := hK.exists_mem_wordMap_image hy n
    refine ⟨(w ++ t').take n, by simp [ht'], fun hv ↦ ?_,
      F.wordMap ((w ++ t').drop n) z, hK.wordMap_image_subset _ (mem_image_of_mem _ hz), ?_⟩
    · exact (List.prefix_or_prefix_of_prefix (hv.trans (List.take_prefix _ _))
        (List.prefix_append w t')).elim hvw hwv
    · rw [wordMap_take_wordMap_drop, wordMap_append, comp_apply]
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
  have hn₀ : 0 < n := lt_max_of_lt_left (List.length_pos_iff.2 hv₀)
  have hG := hK.wordSystem_not_prefix hvw hwv h hn₀
  set G := F.wordSystem (fun u : {u : Fin n → ι // ¬v <+: List.ofFn u} ↦ List.ofFn u.val)
    fun _ ↦ List.ofFn_eq_nil_iff.not.2 hn₀.ne'
  have : Nonempty {u : Fin n → ι // ¬v <+: List.ofFn u} := hG.nonempty_index
  obtain ⟨t, ht, -⟩ := NNReal.existsUnique_sum_rpow_eq_one G.ratio_pos G.ratio_lt_one
  -- A word of length `n` that extends `v` is missing in the sum over the ratios of `G`.
  obtain ⟨i⟩ := hK.nonempty_index
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ι, List.ofFn a = v ++ List.replicate (n - v.length) i := by
    have hl : (v ++ List.replicate (n - v.length) i).length = n := by simp [n]
    exact ⟨_, (List.ofFn_congr hl _).symm.trans (List.ofFn_get _)⟩
  have hlt : ∑ u, G.ratio u ^ s < 1 := by
    calc ∑ u, G.ratio u ^ s
        = ∑ u : Fin n → ι with ¬v <+: List.ofFn u, F.wordRatio (List.ofFn u) ^ s :=
          by simpa only [G, wordSystem_ratio] using (Finset.sum_subtype _ (by simp)
            fun u : Fin n → ι ↦ F.wordRatio (List.ofFn u) ^ s).symm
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

/-! ### Exact overlaps in systems of injective maps -/

/-- In a system of injective maps on a space with more than one point, two different words with the
same composite map are not prefixes of each other. -/
theorem not_prefix_of_wordMap_eq [Nontrivial X] (hinj : ∀ i, Injective (F i)) (hvw : v ≠ w)
    (h : F.wordMap v = F.wordMap w) : ¬v <+: w := by
  rintro ⟨u, rfl⟩
  have hu : u ≠ [] := by simpa using hvw
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  -- The composite of `u` is the identity, but it is a contraction, with at most one fixed point.
  have hid (z : X) : IsFixedPt (F.wordMap u) z :=
    F.wordMap_injective hinj v (by simpa using (congrFun h z).symm)
  have hc : ContractingWith (F.wordRatio u) (F.wordMap u) :=
    ⟨F.wordRatio_lt_one hu, F.lipschitzWith_wordMap u⟩
  exact hxy (hc.fixedPoint_unique' (hid x) (hid y))

/-- **Exact overlaps lower the dimension.** Let `K` be an attractor of a system with finitely many
maps, all injective, on a space with more than one point, and `∑ i, F.ratio i ^ s = 1`. If two
different words have the same composite map, then the upper box-counting dimension of `K` is less
than `s`. -/
theorem IsAttractor.upperBoxDim_lt_of_wordMap_eq [Fintype ι] [Nontrivial X] {s : ℝ}
    (hK : F.IsAttractor K) (hinj : ∀ i, Injective (F i)) (hs : ∑ i, F.ratio i ^ s = 1)
    (hvw : v ≠ w) (h : F.wordMap v = F.wordMap w) : upperBoxDim K < ENNReal.ofReal s :=
  hK.upperBoxDim_lt_of_wordMap_image_subset hs (not_prefix_of_wordMap_eq hinj hvw h)
    (not_prefix_of_wordMap_eq hinj hvw.symm h.symm) (by rw [h])

/-- **Exact overlaps violate the open set condition.** If two different words of a system of
injective maps on a space with more than one point have the same composite map, then the system does
not satisfy the open set condition. -/
theorem not_openSetCondition_of_wordMap_eq [Nontrivial X] (hinj : ∀ i, Injective (F i))
    (hvw : v ≠ w) (h : F.wordMap v = F.wordMap w) : ¬F.OpenSetCondition := fun hO ↦ by
  obtain ⟨U, -, hU₀, hU, hdisj⟩ := openSetCondition_iff.1 hO
  have hd := disjoint_wordMap_image (fun i ↦ (hinj i).injOn) hU hdisj
    (not_prefix_of_wordMap_eq hinj hvw h) (not_prefix_of_wordMap_eq hinj hvw.symm h.symm)
  rw [h, disjoint_self] at hd
  exact (hU₀.image _).ne_empty hd

end TauCeti.IFS
