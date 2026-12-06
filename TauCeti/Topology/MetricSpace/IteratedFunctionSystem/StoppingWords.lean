/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Dimension

import Mathlib.Data.Set.Finite.List
import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation

/-!
# Stopping words of an iterated function system

For an iterated function system `F : TauCeti.IFS ι X` and a scale `ρ`, the *stopping words*
`F.stoppingWords ρ` are the words `w` whose ratio `F.wordRatio w` is at most `ρ` while the ratio of
the longest proper prefix `w.dropLast` is greater than `ρ`. There are none unless `0 < ρ < 1`, and
finitely many when there are finitely many maps (`TauCeti.IFS.finite_stoppingWords`). Their ratios
are comparable: each lies in the interval `(ρ · min rᵢ, ρ]`
(`TauCeti.IFS.mul_iInf_ratio_lt_wordRatio`). No stopping word is a proper prefix of another
(`TauCeti.IFS.eq_of_prefix_of_mem_stoppingWords`), and for `0 < ρ < 1` and finitely many maps every
sequence of indices has exactly one of them as a prefix
(`TauCeti.IFS.existsUnique_ofFn_mem_stoppingWords`). So the images of an attractor under the
stopping words cover it (`TauCeti.IFS.IsAttractor.iUnion_stoppingWords_image_eq`) by sets of
diameter at most `ρ` times its diameter.

For a real `s` with `∑ i, F.ratio i ^ s = 1`, the `s`-th powers of the ratios of the stopping
words sum to `1` (`TauCeti.IFS.sum_wordRatio_rpow_stoppingWords`), so there are at most
`(ρ · min rᵢ)^(-s)` of them (`TauCeti.IFS.encard_stoppingWords_le`). This is the count behind the
upper bounds for the box-counting dimension of an attractor.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, proof of Theorem 2.2.2 and
  Lemma 2.2.4.
* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  section 5.1.
-/

public section

open Set
open scoped NNReal ENNReal

namespace TauCeti.IFS

variable {ι X : Type*} [MetricSpace X] (F : IFS ι X) {ρ : ℝ≥0} {v w : List ι}

/-- The *stopping words* of `F` at scale `ρ`: the words whose ratio is at most `ρ` and whose
longest proper prefix `w.dropLast` has ratio greater than `ρ`. -/
def stoppingWords (ρ : ℝ≥0) : Set (List ι) :=
  {w | F.wordRatio w ≤ ρ ∧ ρ < F.wordRatio w.dropLast}

variable {F}

@[simp]
theorem mem_stoppingWords :
    w ∈ F.stoppingWords ρ ↔ F.wordRatio w ≤ ρ ∧ ρ < F.wordRatio w.dropLast :=
  Iff.rfl

/-- Outside the interval `(0, 1)` there are no stopping words: no word has ratio at most `0`, and
no word has ratio greater than `1`. -/
theorem stoppingWords_eq_empty_of_notMem_Ioo (hρ : ρ ∉ Ioo 0 1) : F.stoppingWords ρ = ∅ :=
  eq_empty_of_forall_notMem fun w hw ↦ hρ
    ⟨(F.wordRatio_pos w).trans_le hw.1, hw.2.trans_le (F.wordRatio_le_one _)⟩

/-- The empty word is not a stopping word, its ratio `1` being equal to that of its longest proper
prefix, itself. -/
theorem ne_nil_of_mem_stoppingWords (hw : w ∈ F.stoppingWords ρ) : w ≠ [] := by
  rintro rfl
  simp only [mem_stoppingWords, List.dropLast_nil, wordRatio_nil] at hw
  exact hw.1.not_gt hw.2

/-- A stopping word at scale `ρ` has ratio greater than `ρ` times the least ratio of the system. -/
theorem mul_iInf_ratio_lt_wordRatio (hw : w ∈ F.stoppingWords ρ) :
    ρ * ⨅ i, F.ratio i < F.wordRatio w := by
  have hne := ne_nil_of_mem_stoppingWords hw
  rw [← List.dropLast_concat_getLast hne, wordRatio_append, wordRatio_cons, wordRatio_nil,
    mul_one]
  calc ρ * ⨅ i, F.ratio i ≤ ρ * F.ratio (w.getLast hne) :=
        mul_le_mul_of_nonneg_left (ciInf_le (OrderBot.bddBelow _) _) ρ.coe_nonneg
    _ < F.wordRatio w.dropLast * F.ratio (w.getLast hne) :=
        mul_lt_mul_of_pos_right hw.2 (F.ratio_pos _)

/-- No stopping word is a proper prefix of another. -/
theorem eq_of_prefix_of_mem_stoppingWords (hv : v ∈ F.stoppingWords ρ)
    (hw : w ∈ F.stoppingWords ρ) (h : v <+: w) : v = w := by
  obtain ⟨u, rfl⟩ := h
  rcases eq_or_ne u [] with rfl | hu
  · exact (List.append_nil v).symm
  rw [mem_stoppingWords, List.dropLast_append_of_ne_nil hu] at hw
  exact absurd ((F.wordRatio_le_of_prefix (List.prefix_append v u.dropLast)).trans hv.1)
    hw.2.not_ge

/-- Every word whose ratio is at most `ρ < 1` has a stopping word at scale `ρ` as a prefix. -/
theorem exists_mem_stoppingWords_prefix (hρ : ρ < 1) (hv : F.wordRatio v ≤ ρ) :
    ∃ w ∈ F.stoppingWords ρ, w <+: v := by
  induction v using List.reverseRecOn with
  | nil => exact absurd hv (by simpa using hρ)
  | append_singleton u i ih =>
    by_cases hu : F.wordRatio u ≤ ρ
    · obtain ⟨w, hw, hwu⟩ := ih hu
      exact ⟨w, hw, hwu.trans (List.prefix_append u [i])⟩
    · exact ⟨u ++ [i], ⟨hv, by simpa using hu⟩, List.prefix_rfl⟩

variable (F) in
/-- For finitely many maps, there are finitely many stopping words at each scale. -/
theorem finite_stoppingWords [Finite ι] (ρ : ℝ≥0) : (F.stoppingWords ρ).Finite := by
  rcases eq_zero_or_pos ρ with rfl | hρ
  · exact finite_empty.subset fun w hw ↦ ((F.wordRatio_pos w).trans_le hw.1).false
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hρ F.maxRatio_lt_one
  refine (List.finite_length_le ι N).subset fun w hw ↦ ?_
  rw [mem_ofPred_eq]
  by_contra! hlen
  have hdrop : N ≤ w.dropLast.length := by
    rw [List.length_dropLast]
    omega
  exact hN.not_gt (hw.2.trans_le ((F.wordRatio_le_maxRatio_pow _).trans
    (pow_le_pow_of_le_one zero_le F.maxRatio_le_one hdrop)))

/-- A word `w` equals `[ω 0, …, ω (w.length - 1)]` exactly when it is a prefix of
`[ω 0, …, ω (n - 1)]`, for any `n ≥ w.length`. -/
private theorem ofFn_eq_iff_prefix_ofFn (ω : ℕ → ι) {n : ℕ} (hn : w.length ≤ n) :
    List.ofFn (fun k : Fin w.length ↦ ω k) = w ↔ w <+: List.ofFn fun k : Fin n ↦ ω k := by
  refine ⟨fun hw ↦ List.prefix_iff_eq_take.2 ?_, fun h ↦ ?_⟩
  · conv_lhs => rw [← hw]
    exact List.ext_getElem (by simp [hn]) fun i _ _ ↦ by simp
  · exact List.ext_getElem (by simp) fun i _ hi ↦ by simp [h.getElem hi]

/-- For `0 < ρ < 1` and finitely many maps, every sequence of indices `ω` has exactly one stopping
word at scale `ρ` as a prefix. -/
theorem existsUnique_ofFn_mem_stoppingWords [Finite ι] (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ω : ℕ → ι) :
    ∃! w, w ∈ F.stoppingWords ρ ∧ List.ofFn (fun k : Fin w.length ↦ ω k) = w := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hρ₀ F.maxRatio_lt_one
  have hv : F.wordRatio (List.ofFn fun k : Fin N ↦ ω k) ≤ ρ :=
    ((F.wordRatio_le_maxRatio_pow _).trans_eq (by simp)).trans hN.le
  obtain ⟨w, hw, hwv⟩ := exists_mem_stoppingWords_prefix hρ₁ hv
  have hwω := (ofFn_eq_iff_prefix_ofFn ω hwv.length_le).2 (by simpa using hwv)
  refine ⟨w, ⟨hw, hwω⟩, ?_⟩
  -- Two stopping words that are both prefixes of `ω` are comparable, hence equal.
  rintro w' ⟨hw', hw'ω⟩
  have h₁ := (ofFn_eq_iff_prefix_ofFn ω (le_max_left w.length w'.length)).1 hwω
  have h₂ := (ofFn_eq_iff_prefix_ofFn ω (le_max_right w.length w'.length)).1 hw'ω
  rcases le_total w.length w'.length with h | h
  · exact (eq_of_prefix_of_mem_stoppingWords hw hw' (List.prefix_of_prefix_length_le h₁ h₂ h)).symm
  · exact eq_of_prefix_of_mem_stoppingWords hw' hw (List.prefix_of_prefix_length_le h₂ h₁ h)

/-- Let `s` satisfy `∑ i, F.ratio i ^ s = 1`. For `0 < ρ < 1` the `s`-th powers of the ratios of
the stopping words at scale `ρ` sum to `1` (Bishop and Peres, Lemma 2.2.4(i)). -/
theorem sum_wordRatio_rpow_stoppingWords [Fintype ι] (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {s : ℝ}
    (hs : ∑ i, F.ratio i ^ s = 1) :
    ∑ w ∈ (F.finite_stoppingWords ρ).toFinset, F.wordRatio w ^ s = 1 :=
  F.sum_wordRatio_rpow_eq_one hs fun ω ↦ by
    simpa using existsUnique_ofFn_mem_stoppingWords hρ₀ hρ₁ ω

/-- Let `s` satisfy `∑ i, F.ratio i ^ s = 1`. There are at most `(ρ · min rᵢ)^(-s)` stopping words
at scale `ρ`: for `0 < ρ < 1` each of them has ratio greater than `ρ · min rᵢ` and the `s`-th powers
of their ratios sum to `1`, and otherwise there are none. -/
theorem encard_stoppingWords_le [Fintype ι] {s : ℝ} (hs : ∑ i, F.ratio i ^ s = 1) :
    ((F.stoppingWords ρ).encard : ℝ≥0∞) ≤ (((ρ * ⨅ i, F.ratio i)⁻¹ ^ s : ℝ≥0) : ℝ≥0∞) := by
  by_cases hρ : ρ ∈ Ioo 0 1
  swap
  · rw [stoppingWords_eq_empty_of_notMem_Ioo hρ, encard_empty, ENat.toENNReal_zero]
    exact zero_le
  obtain ⟨hρ₀, hρ₁⟩ := hρ
  have hs₀ : 0 ≤ s := NNReal.nonneg_of_sum_rpow_eq_one F.ratio_lt_one hs
  have : Nonempty ι := by
    by_contra h
    simp [not_nonempty_iff.1 h] at hs
  have hc := F.iInf_ratio_pos
  have hP : ((F.finite_stoppingWords ρ).toFinset.card : ℝ≥0) * (ρ * ⨅ i, F.ratio i) ^ s ≤ 1 := by
    rw [← sum_wordRatio_rpow_stoppingWords hρ₀ hρ₁ hs, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw ↦ NNReal.rpow_le_rpow
      (mul_iInf_ratio_lt_wordRatio ((F.finite_stoppingWords ρ).mem_toFinset.1 hw)).le hs₀
  rw [(F.finite_stoppingWords ρ).encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
    ← ENNReal.coe_natCast, ENNReal.coe_le_coe, NNReal.inv_rpow,
    NNReal.le_inv_iff_mul_le (NNReal.rpow_pos (mul_pos hρ₀ hc)).ne']
  exact hP

end TauCeti.IFS

namespace TauCeti.IFS.IsAttractor

variable {ι X : Type*} [MetricSpace X] {F : IFS ι X} {K : Set X} {ρ : ℝ≥0}

/-- For `0 < ρ < 1` and finitely many maps, an attractor is the union of its images under the
stopping words at scale `ρ`. -/
theorem iUnion_stoppingWords_image_eq [Finite ι] (hK : F.IsAttractor K) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) : ⋃ w ∈ F.stoppingWords ρ, F.wordMap w '' K = K := by
  refine (iUnion₂_subset fun w _ ↦ hK.wordMap_image_subset w).antisymm fun x hx ↦ ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hρ₀ F.maxRatio_lt_one
  obtain ⟨v, rfl, hxv⟩ := hK.exists_mem_wordMap_image hx N
  obtain ⟨w, hw, u, rfl⟩ :=
    exists_mem_stoppingWords_prefix hρ₁ ((F.wordRatio_le_maxRatio_pow v).trans hN.le)
  rw [wordMap_append, image_comp] at hxv
  exact mem_iUnion₂.2 ⟨w, hw, image_mono (hK.wordMap_image_subset u) hxv⟩

end TauCeti.IFS.IsAttractor
