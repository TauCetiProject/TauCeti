/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.BoxCountingDimension

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Hutchinson
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Disjoint
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.SMulAdd

/-!
# The dimensions of Cantor sets

For `0 < c ≤ 1/2`, the symmetric Cantor set of ratio `c` is the nonempty compact set `K ⊆ ℝ` with
`K = c • K ∪ (c • K + (1 - c))`: it is obtained from `[0, 1]` by keeping, at each step, the
two outer intervals of proportion `c` of each interval. This file proves that its Hausdorff
dimension and both of its box-counting dimensions equal `log 2 / log (1 / c)`, and deduces the
values `log 2 / log 3` for Mathlib's middle-thirds `cantorSet`, which is the case `c = 1/3`.

## Main statements

* `TauCeti.dimH_symmetricCantor`, `TauCeti.lowerBoxDim_symmetricCantor`,
  `TauCeti.upperBoxDim_symmetricCantor`: the three dimensions of the symmetric Cantor set of ratio
  `c` are `log 2 / log c⁻¹`.
* `TauCeti.dimH_cantorSet`, `TauCeti.lowerBoxDim_cantorSet`, `TauCeti.upperBoxDim_cantorSet`: the
  three dimensions of `cantorSet` are `log 2 / log 3`. In particular `dimH cantorSet < 1`
  (`TauCeti.dimH_cantorSet_lt_one`).
* `TauCeti.hausdorffMeasure_cantorSet_pos`, `TauCeti.hausdorffMeasure_cantorSet_lt_top`: the
  Hausdorff measure of `cantorSet` in the dimension `log 2 / log 3` is positive and finite. The same
  holds for the symmetric Cantor sets (`TauCeti.hausdorffMeasure_symmetricCantor_pos`,
  `TauCeti.hausdorffMeasure_symmetricCantor_lt_top`).
* `TauCeti.eq_cantorSet_of_image_union_image_eq`: `cantorSet` is the only nonempty compact set `K`
  with `K = K / 3 ∪ (2 + K) / 3`.

## Implementation notes

The set `K` is the attractor of the similarity system `x ↦ c x`, `x ↦ c x + (1 - c)` on `ℝ`, both
of ratio `c`, and `s = log 2 / log c⁻¹` is the solution of `2 c ^ s = 1`. The set `K` lies in
`[0, 1]`, by comparing its least and greatest elements with their images. For `c < 1/2` the two
images of `K` lie in the disjoint intervals `[0, c]` and `[1 - c, 1]`, so the theorem on
attractors with disjoint images (`TauCeti.IFS.IsAttractor.hausdorffMeasure_pos_of_disjoint`) gives
`0 < μH[s] K`. For `c = 1/2` the images touch; then `K = [0, 1]` by uniqueness of the attractor,
and `s = 1`. In both cases `μH[s] K` is also finite, so `dimH K = s`, and the upper box-counting
dimension is at most `s` (`TauCeti.IFS.IsAttractor.upperBoxDim_le`) and at least `dimH K`, which
pins both box-counting dimensions.

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Example 1.1.3.
-/

public section

open Metric MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti

variable {c : ℝ} {K : Set ℝ}

/-- The similarity system `x ↦ c x`, `x ↦ c x + (1 - c)` on `ℝ`, with both ratios equal to `c`.
For `c ≤ 1/2` its attractor is the symmetric Cantor set of ratio `c`. -/
private noncomputable def cantorIFS (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) : IFS Bool ℝ :=
  smulAddIFS (fun _ ↦ c) (fun b ↦ cond b (1 - c) 0) (fun _ ↦ hc₀.ne')
    (fun _ ↦ by rwa [Real.norm_of_nonneg hc₀.le])

@[simp]
private theorem cantorIFS_apply_false (hc₀ : 0 < c) (hc₁ : c < 1) :
    cantorIFS c hc₀ hc₁ false = fun x ↦ c * x := by
  ext x
  simp [cantorIFS]

@[simp]
private theorem cantorIFS_apply_true (hc₀ : 0 < c) (hc₁ : c < 1) :
    cantorIFS c hc₀ hc₁ true = fun x ↦ c * x + (1 - c) := by
  ext x
  simp [cantorIFS]

private theorem cantorIFS_ratio (hc₀ : 0 < c) (hc₁ : c < 1) (b : Bool) :
    (cantorIFS c hc₀ hc₁).ratio b = c.toNNReal := by
  rw [cantorIFS, smulAddIFS_ratio, Real.toNNReal_eq_nnNorm_of_nonneg hc₀.le]

private theorem cantorIFS_isSimilarity (hc₀ : 0 < c) (hc₁ : c < 1) :
    (cantorIFS c hc₀ hc₁).IsSimilarity :=
  isSimilarity_smulAddIFS _ _ _ _

private theorem iUnion_cantorIFS_image (hc₀ : 0 < c) (hc₁ : c < 1) (A : Set ℝ) :
    ⋃ b, cantorIFS c hc₀ hc₁ b '' A =
      (fun x ↦ c * x) '' A ∪ (fun x ↦ c * x + (1 - c)) '' A := by
  rw [union_comm, union_eq_iUnion]
  exact iUnion_congr fun b ↦ by
    cases b <;> simp only [cantorIFS_apply_false, cantorIFS_apply_true, Bool.cond_false,
      Bool.cond_true]

/-- A nonempty compact set equal to the union of its images under `x ↦ c x` and
`x ↦ c x + (1 - c)` is an attractor of `cantorIFS c`. -/
private theorem isAttractor_cantorIFS (hc₀ : 0 < c) (hc₁ : c < 1) (hK : IsCompact K)
    (hne : K.Nonempty) (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    (cantorIFS c hc₀ hc₁).IsAttractor K :=
  ⟨hK, hne, (iUnion_cantorIFS_image hc₀ hc₁ K).trans heq⟩

/-- The exponent `log 2 / log c⁻¹` solves the Moran equation `c ^ s + c ^ s = 1` of
`cantorIFS c`. -/
private theorem sum_cantorIFS_ratio_rpow (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∑ b, (cantorIFS c hc₀ hc₁).ratio b ^ (Real.log 2 / Real.log c⁻¹) = 1 := by
  have hlog : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc₀ hc₁.ne
  have hpow : c ^ (Real.log 2 / Real.log c⁻¹) = 2⁻¹ := by
    have h : Real.log c * (Real.log 2 / -Real.log c) = -Real.log 2 := by field_simp
    rw [Real.rpow_def_of_pos hc₀, Real.log_inv, h, Real.exp_neg, Real.exp_log two_pos]
  ext
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, NNReal.coe_add, NNReal.coe_rpow, NNReal.coe_one,
    cantorIFS_ratio]
  rw [Real.coe_toNNReal _ hc₀.le, hpow]
  norm_num

/-- A nonempty compact set equal to the union of its images under `x ↦ c x` and
`x ↦ c x + (1 - c)`, for `0 < c < 1`, lies in `[0, 1]`. -/
private theorem subset_Icc_of_eq_union_image (hc₀ : 0 < c) (hc₁ : c < 1) (hK : IsCompact K)
    (hne : K.Nonempty) (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    K ⊆ Icc 0 1 := by
  -- The least element `m` is the image of some `y ≥ m`, so `m ≥ c * m`; dually for the greatest.
  have hm : 0 ≤ sInf K := by
    rcases heq.ge (hK.sInf_mem hne) with ⟨y, hy, hmy⟩ | ⟨y, hy, hmy⟩ <;>
    · have := csInf_le hK.bddBelow hy
      nlinarith
  have hM : sSup K ≤ 1 := by
    rcases heq.ge (hK.sSup_mem hne) with ⟨y, hy, hMy⟩ | ⟨y, hy, hMy⟩ <;>
    · have := le_csSup hK.bddAbove hy
      nlinarith
  exact fun x hx ↦ ⟨hm.trans (csInf_le hK.bddBelow hx), (le_csSup hK.bddAbove hx).trans hM⟩

/-- The symmetric Cantor set of ratio `c < 1/2`: its images under `x ↦ c x` and
`x ↦ c x + (1 - c)` are disjoint. -/
private theorem pairwise_disjoint_cantorIFS_image (hc₀ : 0 < c) (hc : c < 1 / 2)
    (hK : IsCompact K) (hne : K.Nonempty)
    (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    Pairwise fun i j ↦
      Disjoint (cantorIFS c hc₀ (by linarith) i '' K) (cantorIFS c hc₀ (by linarith) j '' K) := by
  have hsub := subset_Icc_of_eq_union_image hc₀ (by linarith) hK hne heq
  have hd : Disjoint ((fun x ↦ c * x + (1 - c)) '' K) ((fun x ↦ c * x) '' K) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have := hsub hx
    have := hsub hy
    simp only [mem_Icc] at *
    nlinarith
  intro i j hij
  cases i <;> cases j <;> simp only [cantorIFS_apply_false, cantorIFS_apply_true]
  exacts [absurd rfl hij, hd.symm, hd, absurd rfl hij]

/-- The symmetric Cantor set of ratio `1/2` is the interval `[0, 1]`, since that is also an
attractor. -/
private theorem eq_Icc_of_eq_union_image (hK : IsCompact K) (hne : K.Nonempty)
    (heq : (fun x ↦ 1 / 2 * x) '' K ∪ (fun x ↦ 1 / 2 * x + (1 - 1 / 2)) '' K = K) :
    K = Icc 0 1 := by
  refine (isAttractor_cantorIFS (by norm_num) (by norm_num) hK hne heq).unique
    (isAttractor_cantorIFS _ _ isCompact_Icc (nonempty_Icc.2 zero_le_one) ?_)
  rw [image_mul_left_Icc' (by norm_num), image_affine_Icc (by norm_num)]
  norm_num

/-- A compact set `K ⊆ ℝ` equal to the union of its images under `x ↦ c x` and
`x ↦ c x + (1 - c)`, for `0 < c < 1`, has finite Hausdorff measure in the dimension
`log 2 / log c⁻¹`. -/
theorem hausdorffMeasure_symmetricCantor_lt_top (hc₀ : 0 < c) (hc₁ : c < 1) (hK : IsCompact K)
    (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    μH[Real.log 2 / Real.log c⁻¹] K < ∞ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact (isAttractor_cantorIFS hc₀ hc₁ hK hne heq).hausdorffMeasure_lt_top
      (sum_cantorIFS_ratio_rpow hc₀ hc₁)

/-- A nonempty compact set `K ⊆ ℝ` equal to the union of its images under `x ↦ c x` and
`x ↦ c x + (1 - c)`, for `0 < c ≤ 1/2`, has positive Hausdorff measure in the dimension
`log 2 / log c⁻¹`. -/
theorem hausdorffMeasure_symmetricCantor_pos (hc₀ : 0 < c) (hc : c ≤ 1 / 2) (hK : IsCompact K)
    (hne : K.Nonempty) (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    0 < μH[Real.log 2 / Real.log c⁻¹] K := by
  rcases hc.lt_or_eq with hc | rfl
  · exact (isAttractor_cantorIFS hc₀ (by linarith) hK hne heq).hausdorffMeasure_pos_of_disjoint
      (cantorIFS_isSimilarity hc₀ _) (pairwise_disjoint_cantorIFS_image hc₀ hc hK hne heq)
      (sum_cantorIFS_ratio_rpow hc₀ _)
  · rw [eq_Icc_of_eq_union_image hK hne heq]
    norm_num [hausdorffMeasure_real]

/-- *The Hausdorff dimension of a symmetric Cantor set.* For `0 < c ≤ 1/2`, a nonempty compact set
`K ⊆ ℝ` equal to the union of its images under `x ↦ c x` and `x ↦ c x + (1 - c)` has Hausdorff
dimension `log 2 / log c⁻¹`. For `c = 1/2` the set is `[0, 1]`. -/
theorem dimH_symmetricCantor (hc₀ : 0 < c) (hc : c ≤ 1 / 2) (hK : IsCompact K)
    (hne : K.Nonempty) (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    dimH K = ENNReal.ofReal (Real.log 2 / Real.log c⁻¹) := by
  have hc₁ : c < 1 := by linarith
  have h₀ := (hausdorffMeasure_symmetricCantor_pos hc₀ hc hK hne heq).ne'
  have h₁ := (hausdorffMeasure_symmetricCantor_lt_top hc₀ hc₁ hK heq).ne
  rw [← Real.coe_toNNReal (Real.log 2 / Real.log c⁻¹) (div_nonneg (Real.log_nonneg one_le_two)
    (Real.log_nonneg ((one_le_inv₀ hc₀).2 hc₁.le)))] at h₀ h₁
  exact dimH_of_hausdorffMeasure_ne_zero_ne_top h₀ h₁

/-- *The upper box-counting dimension of a symmetric Cantor set.* For `0 < c ≤ 1/2`, a nonempty
compact set `K ⊆ ℝ` equal to the union of its images under `x ↦ c x` and `x ↦ c x + (1 - c)` has
upper box-counting dimension `log 2 / log c⁻¹`. -/
theorem upperBoxDim_symmetricCantor (hc₀ : 0 < c) (hc : c ≤ 1 / 2) (hK : IsCompact K)
    (hne : K.Nonempty) (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    upperBoxDim K = ENNReal.ofReal (Real.log 2 / Real.log c⁻¹) :=
  le_antisymm
    ((isAttractor_cantorIFS hc₀ (by linarith) hK hne heq).upperBoxDim_le
      (sum_cantorIFS_ratio_rpow hc₀ _))
    ((dimH_symmetricCantor hc₀ hc hK hne heq).symm.trans_le (dimH_le_upperBoxDim K))

/-- *The lower box-counting dimension of a symmetric Cantor set.* For `0 < c ≤ 1/2`, a nonempty
compact set `K ⊆ ℝ` equal to the union of its images under `x ↦ c x` and `x ↦ c x + (1 - c)` has
lower box-counting dimension `log 2 / log c⁻¹`. -/
theorem lowerBoxDim_symmetricCantor (hc₀ : 0 < c) (hc : c ≤ 1 / 2) (hK : IsCompact K)
    (hne : K.Nonempty) (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    lowerBoxDim K = ENNReal.ofReal (Real.log 2 / Real.log c⁻¹) :=
  le_antisymm
    (lowerBoxDim_le_upperBoxDim.trans_eq (upperBoxDim_symmetricCantor hc₀ hc hK hne heq))
    ((dimH_symmetricCantor hc₀ hc hK hne heq).symm.trans_le (dimH_le_lowerBoxDim K))

/-- Mathlib's `cantorSet_eq_union_halves`, with the maps written as `x ↦ c x` and
`x ↦ c x + (1 - c)` for `c = 1/3`. -/
private theorem cantorSet_eq_union_image :
    (fun x ↦ 1 / 3 * x) '' cantorSet ∪ (fun x ↦ 1 / 3 * x + (1 - 1 / 3)) '' cantorSet =
      cantorSet := by
  conv_rhs => rw [cantorSet_eq_union_halves]
  congr 1 <;> exact image_congr fun x _ ↦ by ring

/-- *The Hausdorff dimension of the Cantor set.* The middle-thirds Cantor set has Hausdorff
dimension `log 2 / log 3`. -/
theorem dimH_cantorSet : dimH cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  simpa using dimH_symmetricCantor (by norm_num) (by norm_num) isCompact_cantorSet
    ⟨0, zero_mem_cantorSet⟩ cantorSet_eq_union_image

/-- The middle-thirds Cantor set has Hausdorff dimension less than `1`. -/
theorem dimH_cantorSet_lt_one : dimH cantorSet < 1 := by
  rw [dimH_cantorSet, ENNReal.ofReal_lt_one, div_lt_one (Real.log_pos (by norm_num))]
  exact Real.log_lt_log two_pos (by norm_num)

/-- *The upper box-counting dimension of the Cantor set.* The middle-thirds Cantor set has upper
box-counting dimension `log 2 / log 3`. -/
theorem upperBoxDim_cantorSet :
    upperBoxDim cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  simpa using upperBoxDim_symmetricCantor (by norm_num) (by norm_num) isCompact_cantorSet
    ⟨0, zero_mem_cantorSet⟩ cantorSet_eq_union_image

/-- *The lower box-counting dimension of the Cantor set.* The middle-thirds Cantor set has lower
box-counting dimension `log 2 / log 3`. -/
theorem lowerBoxDim_cantorSet :
    lowerBoxDim cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  simpa using lowerBoxDim_symmetricCantor (by norm_num) (by norm_num) isCompact_cantorSet
    ⟨0, zero_mem_cantorSet⟩ cantorSet_eq_union_image

/-- A nonempty compact set equal to the union of its images under `x ↦ x / 3` and
`x ↦ (2 + x) / 3` is the middle-thirds Cantor set. -/
theorem eq_cantorSet_of_image_union_image_eq (hK : IsCompact K) (hne : K.Nonempty)
    (heq : (· / 3) '' K ∪ (fun x ↦ (2 + x) / 3) '' K = K) : K = cantorSet := by
  refine (isAttractor_cantorIFS (c := 1 / 3) (by norm_num) (by norm_num) hK hne ?_).unique
    (isAttractor_cantorIFS _ _ isCompact_cantorSet ⟨0, zero_mem_cantorSet⟩ cantorSet_eq_union_image)
  conv_rhs => rw [← heq]
  congr 1 <;> exact image_congr fun x _ ↦ by ring

/-- The middle-thirds Cantor set has finite Hausdorff measure in its dimension `log 2 / log 3`. -/
theorem hausdorffMeasure_cantorSet_lt_top : μH[Real.log 2 / Real.log 3] cantorSet < ∞ := by
  simpa using hausdorffMeasure_symmetricCantor_lt_top (by norm_num) (by norm_num)
    isCompact_cantorSet cantorSet_eq_union_image

/-- The middle-thirds Cantor set has positive Hausdorff measure in its dimension
`log 2 / log 3`. -/
theorem hausdorffMeasure_cantorSet_pos : 0 < μH[Real.log 2 / Real.log 3] cantorSet := by
  simpa using hausdorffMeasure_symmetricCantor_pos (by norm_num) (by norm_num)
    isCompact_cantorSet ⟨0, zero_mem_cantorSet⟩ cantorSet_eq_union_image

end TauCeti
