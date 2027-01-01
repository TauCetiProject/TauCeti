/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.SelfSimilarMeasure
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.NaturalMeasure
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.SMulAdd

/-!
# The dimensions and Hausdorff measures of Cantor sets

For `0 < c ≤ 1/2`, the symmetric Cantor set of ratio `c` is the nonempty compact set `K ⊆ ℝ` with
`K = c • K ∪ (c • K + (1 - c))`: it is obtained from `[0, 1]` by keeping, at each step, the
two outer intervals of proportion `c` of each interval. This file proves that its Hausdorff measure
in the dimension `s = log 2 / log (1 / c)` is exactly `1`, so that its Hausdorff dimension and both
of its box-counting dimensions equal `s`. For Mathlib's middle-thirds `cantorSet`, which is the case
`c = 1/3`, the dimension is `log 2 / log 3`.

## Main definitions

* `TauCeti.symmetricCantorIFS`: the similarity system `x ↦ c x`, `x ↦ c x + (1 - c)` on `ℝ`.

## Main statements

* `TauCeti.hausdorffMeasure_symmetricCantor`, `TauCeti.hausdorffMeasure_cantorSet`: the Hausdorff
  measure of the symmetric Cantor set in its dimension is `1`.
* `TauCeti.hausdorffMeasure_symmetricCantor_inter_le`: in this measure, the part of the symmetric
  Cantor set in any set `t` has mass at most `(diam t) ^ s`.
* `TauCeti.IFS.IsSelfSimilarMeasure.eq_hausdorffMeasure_restrict_symmetricCantor`: the self-similar
  measure with equal weights is the restriction of the Hausdorff measure.
* `TauCeti.dimH_symmetricCantor`, `TauCeti.lowerBoxDim_symmetricCantor`,
  `TauCeti.upperBoxDim_symmetricCantor`: the three dimensions of the symmetric Cantor set of ratio
  `c` are `log 2 / log c⁻¹`.
* `TauCeti.dimH_cantorSet`, `TauCeti.lowerBoxDim_cantorSet`, `TauCeti.upperBoxDim_cantorSet`: the
  three dimensions of `cantorSet` are `log 2 / log 3`. In particular `dimH cantorSet < 1`
  (`TauCeti.dimH_cantorSet_lt_one`).
* `TauCeti.eq_cantorSet_of_image_union_image_eq`: `cantorSet` is the only nonempty compact set `K`
  with `K = K / 3 ∪ (2 + K) / 3`.

## Implementation notes

The set `K` is the attractor of `symmetricCantorIFS c`, and `s` is the solution of `2 c ^ s = 1`.
The upper bound `μH[s] K ≤ 1` holds for the attractor of every system in its similarity dimension,
because `K ⊆ [0, 1]`. For the lower bound let `μ` be the self-similar probability measure of the
system with equal weights. It suffices that `μ [u, v] ≤ (v - u) ^ s` for all `u ≤ v`. If `[u, v]`
meets at most one of `[0, c]` and `[1 - c, 1]`, the invariance of `μ` rescales it to an interval
that is longer by the factor `1 / c`, and halves the excess of the mass over the `s`-th power of the
length. If `[u, v]` meets both, it consists of end pieces of lengths `a, b ≤ c` and of a gap of
length `1 - 2 c`. The mass is then at most `a ^ s + b ^ s`, by the bound for intervals with an end
at `0` or `1`, and this is at most `(a + b + 1 - 2 c) ^ s` by concavity. For `c = 1/3` these are the
classical statements that the Cantor function is Hölder continuous with exponent `log 2 / log 3` and
constant `1`, and that the Cantor set has Hausdorff measure `1`.

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Example 1.1.3.
* K. J. Falconer, *The Geometry of Fractal Sets*, Cambridge University Press, 1985, Theorem 1.14
  (the Hausdorff measure of the middle-thirds Cantor set).
-/

public section

open Metric MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti

variable {c : ℝ} {K : Set ℝ}

/-! ### The system -/

/-- The similarity system `x ↦ c x`, `x ↦ c x + (1 - c)` on `ℝ`, with both ratios equal to `c`.
For `c ≤ 1/2` its attractor is the symmetric Cantor set of ratio `c`. -/
noncomputable def symmetricCantorIFS (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) : IFS Bool ℝ :=
  smulAddIFS (fun _ ↦ c) (fun b ↦ cond b (1 - c) 0) (fun _ ↦ hc₀.ne')
    (fun _ ↦ by rwa [Real.norm_of_nonneg hc₀.le])

@[simp]
theorem symmetricCantorIFS_false (hc₀ : 0 < c) (hc₁ : c < 1) :
    symmetricCantorIFS c hc₀ hc₁ false = fun x ↦ c * x := by
  ext x
  simp [symmetricCantorIFS]

@[simp]
theorem symmetricCantorIFS_true (hc₀ : 0 < c) (hc₁ : c < 1) :
    symmetricCantorIFS c hc₀ hc₁ true = fun x ↦ c * x + (1 - c) := by
  ext x
  simp [symmetricCantorIFS]

@[simp]
theorem symmetricCantorIFS_ratio (hc₀ : 0 < c) (hc₁ : c < 1) (b : Bool) :
    (symmetricCantorIFS c hc₀ hc₁).ratio b = c.toNNReal := by
  rw [symmetricCantorIFS, smulAddIFS_ratio, Real.toNNReal_eq_nnNorm_of_nonneg hc₀.le]

/-- The maps `x ↦ c x` and `x ↦ c x + (1 - c)` form a similarity system. -/
theorem isSimilarity_symmetricCantorIFS (hc₀ : 0 < c) (hc₁ : c < 1) :
    (symmetricCantorIFS c hc₀ hc₁).IsSimilarity :=
  isSimilarity_smulAddIFS _ _ _ _

/-- The attractors of `symmetricCantorIFS c` are the nonempty compact sets equal to the union of
their images under `x ↦ c x` and `x ↦ c x + (1 - c)`. -/
theorem isAttractor_symmetricCantorIFS_iff (hc₀ : 0 < c) (hc₁ : c < 1) :
    (symmetricCantorIFS c hc₀ hc₁).IsAttractor K ↔ IsCompact K ∧ K.Nonempty ∧
      (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K := by
  rw [IFS.isAttractor_iff, union_comm, union_eq_iUnion]
  have (b : Bool) : symmetricCantorIFS c hc₀ hc₁ b '' K =
      cond b ((fun x ↦ c * x + (1 - c)) '' K) ((fun x ↦ c * x) '' K) := by
    cases b <;> simp only [symmetricCantorIFS_false, symmetricCantorIFS_true,
      Bool.cond_false, Bool.cond_true]
  simp only [this]

private theorem rpow_log_two_div_log_inv (hc₀ : 0 < c) (hc₁ : c < 1) :
    c ^ (Real.log 2 / Real.log c⁻¹) = 1 / 2 := by
  have hlog : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc₀ hc₁.ne
  have h : Real.log c * (Real.log 2 / -Real.log c) = -Real.log 2 := by field_simp
  rw [Real.rpow_def_of_pos hc₀, Real.log_inv, h, Real.exp_neg, Real.exp_log two_pos, one_div]

/-- The exponent `log 2 / log c⁻¹` is the similarity dimension of `symmetricCantorIFS c`: it solves
the Moran equation `c ^ s + c ^ s = 1`. -/
theorem sum_symmetricCantorIFS_ratio_rpow (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∑ b, (symmetricCantorIFS c hc₀ hc₁).ratio b ^ (Real.log 2 / Real.log c⁻¹) = 1 := by
  ext
  simp only [symmetricCantorIFS_ratio, Fintype.sum_bool, NNReal.coe_add, NNReal.coe_rpow,
    Real.coe_toNNReal _ hc₀.le, rpow_log_two_div_log_inv hc₀ hc₁, NNReal.coe_one]
  norm_num

/-- An attractor of `symmetricCantorIFS c` lies in `[0, 1]`, which the two maps preserve. -/
private theorem subset_Icc_of_isAttractor {hc₀ : 0 < c} {hc₁ : c < 1}
    (hK : (symmetricCantorIFS c hc₀ hc₁).IsAttractor K) : K ⊆ Icc 0 1 := by
  refine hK.subset_of_isClosed isClosed_Icc (nonempty_Icc.2 zero_le_one) fun b x hx ↦ ?_
  have h₀ := mul_nonneg hc₀.le hx.1
  have h₁ := mul_le_mul_of_nonneg_left hx.2 hc₀.le
  cases b
  · simp only [symmetricCantorIFS_false, mem_Icc]
    constructor <;> linarith
  · simp only [symmetricCantorIFS_true, mem_Icc]
    constructor <;> linarith

/-! ### The Hausdorff measure in the similarity dimension -/

private theorem div_rpow_eq_two_mul (hc₀ : 0 < c) {s y : ℝ} (hcs : c ^ s = 1 / 2) (hy : 0 ≤ y) :
    (y / c) ^ s = 2 * y ^ s := by
  rw [Real.div_rpow hy hc₀.le, hcs]
  ring

/-- A quantity that is at most `1`, and at most `e / 2` as soon as it is at most `e ≥ 0`, is not
positive. Self-similarity is used in this form. -/
private theorem nonpos_of_forall_le_half {α : Type*} {P : α → Prop} {f : α → ℝ}
    (h₁ : ∀ a, P a → f a ≤ 1)
    (h : ∀ e, 0 ≤ e → (∀ a, P a → f a ≤ e) → ∀ a, P a → f a ≤ e / 2) {a : α} (ha : P a) :
    f a ≤ 0 := by
  have key (n : ℕ) : ∀ a, P a → f a ≤ (1 / 2) ^ n := by
    induction n with
    | zero => simpa using h₁
    | succ n ih => simpa [pow_succ, div_eq_mul_inv] using h _ (by positivity) ih
  exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le
    (one_half_lt_one (α := ℝ))) fun n ↦ key n a ha

/-- The inequality behind the sharp mass bound: two end pieces of lengths `a, b ≤ c` of an interval
of length `a + b + (1 - 2 c)`, separated by the gap of length `1 - 2 c`. -/
private theorem rpow_add_rpow_le (hc₀ : 0 < c) (hc : c ≤ 1 / 2) {s a b : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s ≤ 1) (hcs : c ^ s = 1 / 2) (ha₀ : 0 ≤ a) (ha : a ≤ c) (hb₀ : 0 ≤ b) (hb : b ≤ c) :
    a ^ s + b ^ s ≤ (a + b + (1 - 2 * c)) ^ s := by
  have hmid := (Real.concaveOn_rpow hs₀ hs₁).2 (mem_Ici.2 ha₀) (mem_Ici.2 hb₀)
    one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [smul_eq_mul, ← mul_add] at hmid
  have hscale := div_rpow_eq_two_mul hc₀ hcs (show 0 ≤ 1 / 2 * (a + b) by positivity)
  calc a ^ s + b ^ s ≤ (1 / 2 * (a + b) / c) ^ s := by linarith
    _ ≤ (a + b + (1 - 2 * c)) ^ s := by
      refine Real.rpow_le_rpow (by positivity) ?_ hs₀
      rw [div_le_iff₀ hc₀]
      nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * c by linarith) (show 0 ≤ 2 * c - a - b by linarith)]

section Mass

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℝ}

/-- A self-similar probability measure of `symmetricCantorIFS c` is carried by `[0, 1]`, so masses
may be compared there. -/
private theorem measureReal_le_of_inter_Icc_subset {hc₀ : 0 < c} {hc₁ : c < 1}
    (hμ : (symmetricCantorIFS c hc₀ hc₁).IsSelfSimilarMeasure (fun _ ↦ 2⁻¹) μ) {A B : Set ℝ}
    (h : A ∩ Icc 0 1 ⊆ B) : μ.real A ≤ μ.real B := by
  have hK := (symmetricCantorIFS c hc₀ hc₁).isAttractor_attractor
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hK.ae_mem hμ] with x hx hxA
  exact h ⟨hxA, subset_Icc_of_isAttractor hK hx⟩

private theorem measureReal_Icc_eq {hc₀ : 0 < c} {hc₁ : c < 1}
    (hμ : (symmetricCantorIFS c hc₀ hc₁).IsSelfSimilarMeasure (fun _ ↦ 2⁻¹) μ) (u v : ℝ) :
    μ.real (Icc u v) = (μ.real (Icc (u / c) (v / c)) +
      μ.real (Icc ((u - (1 - c)) / c) ((v - (1 - c)) / c))) / 2 := by
  have h₀ : (fun x ↦ c * x) ⁻¹' Icc u v = Icc (u / c) (v / c) := preimage_const_mul_Icc₀ _ _ hc₀
  have h₁ : (fun x ↦ c * x + (1 - c)) ⁻¹' Icc u v =
      Icc ((u - (1 - c)) / c) ((v - (1 - c)) / c) := by
    ext x
    simp only [mem_preimage, mem_Icc, div_le_iff₀' hc₀, le_div_iff₀' hc₀, sub_le_iff_le_add,
      le_sub_iff_add_le]
  rw [measureReal_def, hμ.measure_eq measurableSet_Icc, Fintype.sum_bool, symmetricCantorIFS_true,
    symmetricCantorIFS_false, h₀, h₁, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← measureReal_def]
  ring

/-- An interval disjoint from `[0, 1]` has no mass. -/
private theorem measureReal_Icc_nonpos {hc₀ : 0 < c} {hc₁ : c < 1}
    (hμ : (symmetricCantorIFS c hc₀ hc₁).IsSelfSimilarMeasure (fun _ ↦ 2⁻¹) μ) {u v : ℝ}
    (h : v < 0 ∨ 1 < u) : μ.real (Icc u v) ≤ 0 := by
  rw [← measureReal_empty (μ := μ)]
  refine measureReal_le_of_inter_Icc_subset hμ fun y hy ↦ ?_
  rcases h with h | h
  · exact (hy.2.1.trans hy.1.2).not_gt h
  · exact (hy.1.1.trans hy.2.2).not_gt h

/-- The mass of `[0, x]` is at most `x ^ s`. -/
private theorem measureReal_Icc_zero_le {hc₀ : 0 < c} {hc₁ : c < 1} (hc : c ≤ 1 / 2) (hs₀ : 0 < s)
    (hs₁ : s ≤ 1) (hcs : c ^ s = 1 / 2)
    (hμ : (symmetricCantorIFS c hc₀ hc₁).IsSelfSimilarMeasure (fun _ ↦ 2⁻¹) μ) {x : ℝ}
    (hx : 0 ≤ x) : μ.real (Icc 0 x) ≤ x ^ s := by
  refine sub_nonpos.1 (nonpos_of_forall_le_half (P := (0 ≤ ·))
    (f := fun x ↦ μ.real (Icc 0 x) - x ^ s) (fun x hx ↦ ?_) (fun e he ih x hx ↦ ?_) hx)
  · linarith [Real.rpow_nonneg hx s, measureReal_le_one (μ := μ) (s := Icc 0 x)]
  rcases le_total 1 x with hx₂ | hx₂
  · linarith [Real.one_le_rpow hx₂ hs₀.le, measureReal_le_one (μ := μ) (s := Icc 0 x)]
  rw [measureReal_Icc_eq hμ]
  rcases lt_or_ge x (1 - c) with hx₁ | hx₁
  · have h₁ := ih (x / c) (by positivity)
    have h₂ := measureReal_Icc_nonpos hμ (u := (0 - (1 - c)) / c)
      (.inl (div_neg_of_neg_of_pos (sub_neg.2 hx₁) hc₀))
    rw [div_rpow_eq_two_mul hc₀ hcs hx] at h₁
    rw [zero_div]
    linarith
  · have h₂ : μ.real (Icc ((0 - (1 - c)) / c) ((x - (1 - c)) / c)) ≤
        μ.real (Icc 0 ((x - (1 - c)) / c)) :=
      measureReal_le_of_inter_Icc_subset hμ fun y hy ↦ ⟨hy.2.1, hy.1.2⟩
    have h₃ := ih ((x - (1 - c)) / c) (div_nonneg (sub_nonneg.2 hx₁) hc₀.le)
    have h₄ := rpow_add_rpow_le hc₀ hc hs₀.le hs₁ hcs hc₀.le le_rfl (sub_nonneg.2 hx₁)
      (by linarith)
    rw [div_rpow_eq_two_mul hc₀ hcs (sub_nonneg.2 hx₁)] at h₃
    rw [hcs, show c + (x - (1 - c)) + (1 - 2 * c) = x by ring] at h₄
    linarith [measureReal_le_one (μ := μ) (s := Icc (0 / c) (x / c))]

omit [IsProbabilityMeasure μ] in
/-- The reflection `x ↦ 1 - x` exchanges the two maps, so it preserves self-similarity with equal
weights. -/
private theorem isSelfSimilarMeasure_map_one_sub {hc₀ : 0 < c} {hc₁ : c < 1}
    (hμ : (symmetricCantorIFS c hc₀ hc₁).IsSelfSimilarMeasure (fun _ ↦ 2⁻¹) μ) :
    (symmetricCantorIFS c hc₀ hc₁).IsSelfSimilarMeasure (fun _ ↦ 2⁻¹) (μ.map (1 - ·)) := by
  refine IFS.isSelfSimilarMeasure_iff.2 fun A hA ↦ ?_
  have hm : Measurable fun x : ℝ ↦ 1 - x := by fun_prop
  have hF (b : Bool) : MeasurableSet (symmetricCantorIFS c hc₀ hc₁ b ⁻¹' A) :=
    ((symmetricCantorIFS c hc₀ hc₁).continuous b).measurable hA
  have h₀ (x : ℝ) : 1 - c * x = c * (1 - x) + (1 - c) := by ring
  have h₁ (x : ℝ) : 1 - (c * x + (1 - c)) = c * (1 - x) := by ring
  rw [Measure.map_apply hm hA, hμ.measure_eq (hm hA), Fintype.sum_bool, Fintype.sum_bool,
    Measure.map_apply hm (hF _), Measure.map_apply hm (hF _), add_comm]
  simp only [symmetricCantorIFS_false, symmetricCantorIFS_true, preimage_preimage, h₀, h₁]

/-- The mass of `[1 - x, 1]` is at most `x ^ s`. -/
private theorem measureReal_Icc_one_sub_le {hc₀ : 0 < c} {hc₁ : c < 1} (hc : c ≤ 1 / 2)
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hcs : c ^ s = 1 / 2)
    (hμ : (symmetricCantorIFS c hc₀ hc₁).IsSelfSimilarMeasure (fun _ ↦ 2⁻¹) μ) {x : ℝ}
    (hx : 0 ≤ x) : μ.real (Icc (1 - x) 1) ≤ x ^ s := by
  have hm : Measurable fun x : ℝ ↦ 1 - x := by fun_prop
  have h := measureReal_Icc_zero_le hc hs₀ hs₁ hcs (isSelfSimilarMeasure_map_one_sub hμ) hx
  rwa [map_measureReal_apply hm measurableSet_Icc, preimage_const_sub_Icc, sub_zero] at h

/-- The mass of an interval meeting both `(-∞, c]` and `[1 - c, ∞)` is at most the `s`-th power of
its length. Each half of the measure sees one end piece of the interval. -/
private theorem measureReal_Icc_le_of_le_of_le {hc₀ : 0 < c} {hc₁ : c < 1} (hc : c ≤ 1 / 2)
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hcs : c ^ s = 1 / 2)
    (hμ : (symmetricCantorIFS c hc₀ hc₁).IsSelfSimilarMeasure (fun _ ↦ 2⁻¹) μ) {u v : ℝ}
    (hu : u ≤ c) (hv : 1 - c ≤ v) : μ.real (Icc u v) ≤ (v - u) ^ s := by
  have hu' : 0 ≤ c - u := sub_nonneg.2 hu
  have hv' : 0 ≤ v - (1 - c) := sub_nonneg.2 hv
  have hend {a : ℝ} (ha : 0 ≤ a) {t : Set ℝ} (ht : μ.real t ≤ (a / c) ^ s) :
      μ.real t ≤ 2 * (min a c) ^ s := by
    rcases le_total a c with h | h
    · rwa [min_eq_left h, ← div_rpow_eq_two_mul hc₀ hcs ha]
    · rw [min_eq_right h, hcs]
      exact measureReal_le_one.trans_eq (by norm_num)
  have h₁ : μ.real (Icc (u / c) (v / c)) ≤ 2 * (min (c - u) c) ^ s := by
    refine hend hu' (le_trans ?_ (measureReal_Icc_one_sub_le hc hs₀ hs₁ hcs hμ (by positivity)))
    refine measureReal_le_of_inter_Icc_subset hμ fun y hy ↦ mem_Icc.2 ⟨?_, hy.2.2⟩
    rw [sub_div, div_self hc₀.ne', sub_sub_cancel]
    exact hy.1.1
  have h₂ : μ.real (Icc ((u - (1 - c)) / c) ((v - (1 - c)) / c)) ≤
      2 * (min (v - (1 - c)) c) ^ s := by
    refine hend hv' (le_trans ?_ (measureReal_Icc_zero_le hc hs₀ hs₁ hcs hμ (by positivity)))
    exact measureReal_le_of_inter_Icc_subset hμ fun y hy ↦ ⟨hy.2.1, hy.1.2⟩
  have hu₀ := le_min hu' hc₀.le
  have hv₀ := le_min hv' hc₀.le
  rw [measureReal_Icc_eq hμ]
  calc _ ≤ (min (c - u) c) ^ s + (min (v - (1 - c)) c) ^ s := by linarith
    _ ≤ (min (c - u) c + min (v - (1 - c)) c + (1 - 2 * c)) ^ s :=
      rpow_add_rpow_le hc₀ hc hs₀.le hs₁ hcs hu₀ (min_le_right _ _) hv₀ (min_le_right _ _)
    _ ≤ (v - u) ^ s := Real.rpow_le_rpow (by linarith)
      (by linarith [min_le_left (c - u) c, min_le_left (v - (1 - c)) c]) hs₀.le

/-- The mass of an interval is at most the `s`-th power of its length. -/
private theorem measureReal_Icc_le {hc₀ : 0 < c} {hc₁ : c < 1} (hc : c ≤ 1 / 2) (hs₀ : 0 < s)
    (hs₁ : s ≤ 1) (hcs : c ^ s = 1 / 2)
    (hμ : (symmetricCantorIFS c hc₀ hc₁).IsSelfSimilarMeasure (fun _ ↦ 2⁻¹) μ) {u v : ℝ}
    (huv : u ≤ v) : μ.real (Icc u v) ≤ (v - u) ^ s := by
  refine sub_nonpos.1 (nonpos_of_forall_le_half (P := fun p : ℝ × ℝ ↦ p.1 ≤ p.2)
    (f := fun p ↦ μ.real (Icc p.1 p.2) - (p.2 - p.1) ^ s) (fun p hp ↦ ?_) (fun e he ih p hp ↦ ?_)
    (a := (u, v)) huv)
  · linarith [Real.rpow_nonneg (sub_nonneg.2 hp) s, measureReal_le_one (μ := μ) (s := Icc p.1 p.2)]
  obtain ⟨u, v⟩ := p
  dsimp only at hp ⊢
  rcases lt_or_ge v (1 - c) with hv | hv
  · have h₁ := ih (u / c, v / c) (by dsimp only; gcongr)
    have h₂ := measureReal_Icc_nonpos hμ (u := (u - (1 - c)) / c)
      (.inl (div_neg_of_neg_of_pos (sub_neg.2 hv) hc₀))
    rw [← sub_div, div_rpow_eq_two_mul hc₀ hcs (sub_nonneg.2 hp)] at h₁
    rw [measureReal_Icc_eq hμ]
    linarith
  rcases lt_or_ge c u with hu | hu
  · have h₁ := ih ((u - (1 - c)) / c, (v - (1 - c)) / c) (by dsimp only; gcongr)
    have h₂ := measureReal_Icc_nonpos hμ (v := v / c) (.inr ((one_lt_div hc₀).2 hu))
    rw [← sub_div, sub_sub_sub_cancel_right, div_rpow_eq_two_mul hc₀ hcs (sub_nonneg.2 hp)] at h₁
    rw [measureReal_Icc_eq hμ]
    linarith
  linarith [measureReal_Icc_le_of_le_of_le hc hs₀ hs₁ hcs hμ hu hv]

/-- A self-similar probability measure of `symmetricCantorIFS c` with equal weights gives every set
mass at most the power `log 2 / log c⁻¹` of its diameter. -/
private theorem measure_le_ediam_rpow {hc₀ : 0 < c} {hc₁ : c < 1} (hc : c ≤ 1 / 2)
    (hμ : (symmetricCantorIFS c hc₀ hc₁).IsSelfSimilarMeasure (fun _ ↦ 2⁻¹) μ) (t : Set ℝ) :
    μ t ≤ ediam t ^ (Real.log 2 / Real.log c⁻¹) := by
  have hc₂ : 2 ≤ c⁻¹ := (le_inv_comm₀ two_pos hc₀).2 (by simpa using hc)
  have hlog : 0 < Real.log c⁻¹ := Real.log_pos (by linarith)
  have hs₀ : 0 < Real.log 2 / Real.log c⁻¹ := div_pos (Real.log_pos one_lt_two) hlog
  have hs₁ : Real.log 2 / Real.log c⁻¹ ≤ 1 :=
    (div_le_one hlog).2 (Real.log_le_log two_pos hc₂)
  by_cases ht : Bornology.IsBounded t
  · have hle : sInf t ≤ sSup t := Real.sInf_le_sSup t ht.bddBelow ht.bddAbove
    refine (measure_mono (subset_Icc_csInf_csSup ht.bddBelow ht.bddAbove)).trans ?_
    rw [Real.ediam_eq ht, ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 hle) hs₀.le,
      ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_Icc_le hc hs₀ hs₁ (rpow_log_two_div_log_inv hc₀ hc₁) hμ hle)
  · rw [ediam_eq_top_iff_unbounded.2 ht, ENNReal.top_rpow_of_pos hs₀]
    exact le_top

end Mass

/-- The weights `2⁻¹` are the powers of the ratios in the similarity dimension. -/
private theorem coe_symmetricCantorIFS_ratio_rpow (hc₀ : 0 < c) (hc₁ : c < 1) :
    (fun b ↦ ((symmetricCantorIFS c hc₀ hc₁).ratio b : ℝ≥0∞) ^ (Real.log 2 / Real.log c⁻¹)) =
      fun _ ↦ 2⁻¹ := by
  ext b
  rw [symmetricCantorIFS_ratio, ← ENNReal.ofReal, ENNReal.ofReal_rpow_of_pos hc₀,
    rpow_log_two_div_log_inv hc₀ hc₁, one_div, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]

/-- A compact set `K ⊆ ℝ` equal to the union of its images under `x ↦ c x` and
`x ↦ c x + (1 - c)`, for `0 < c < 1`, has finite Hausdorff measure in the dimension
`log 2 / log c⁻¹`. -/
theorem hausdorffMeasure_symmetricCantor_lt_top (hc₀ : 0 < c) (hc₁ : c < 1) (hK : IsCompact K)
    (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    μH[Real.log 2 / Real.log c⁻¹] K < ∞ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact ((isAttractor_symmetricCantorIFS_iff hc₀ hc₁).2 ⟨hK, hne, heq⟩).hausdorffMeasure_lt_top
      (sum_symmetricCantorIFS_ratio_rpow hc₀ hc₁)

/-- **The Hausdorff measure of a symmetric Cantor set.** For `0 < c ≤ 1/2`, a nonempty compact set
`K ⊆ ℝ` equal to the union of its images under `x ↦ c x` and `x ↦ c x + (1 - c)` has Hausdorff
measure exactly `1` in its dimension `log 2 / log c⁻¹`. So `[0, 1]`, which contains `K` and has the
same diameter, is an optimal cover of `K`. -/
theorem hausdorffMeasure_symmetricCantor (hc₀ : 0 < c) (hc : c ≤ 1 / 2) (hK : IsCompact K)
    (hne : K.Nonempty) (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    μH[Real.log 2 / Real.log c⁻¹] K = 1 := by
  have hc₁ : c < 1 := by linarith
  have hA := (isAttractor_symmetricCantorIFS_iff hc₀ hc₁).2 ⟨hK, hne, heq⟩
  have hs := sum_symmetricCantorIFS_ratio_rpow hc₀ hc₁
  apply le_antisymm
  · calc μH[Real.log 2 / Real.log c⁻¹] K ≤ ediam K ^ (Real.log 2 / Real.log c⁻¹) :=
          hA.hausdorffMeasure_le hs
      _ ≤ ediam (Icc (0 : ℝ) 1) ^ (Real.log 2 / Real.log c⁻¹) :=
          ENNReal.rpow_le_rpow (ediam_mono (subset_Icc_of_isAttractor hA))
            (div_nonneg (Real.log_nonneg one_le_two)
              (Real.log_nonneg ((one_le_inv₀ hc₀).2 hc₁.le)))
      _ = 1 := by simp
  · obtain ⟨μ, ⟨_, hμ⟩, -⟩ := hA.existsUnique_isSelfSimilarMeasure (p := fun _ ↦ 2⁻¹)
      (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])
    rw [← hA.measure_eq_one hμ]
    exact Measure.le_hausdorffMeasure _ μ 1 one_pos (fun t _ ↦ measure_le_ediam_rpow hc hμ t) K

/-- **The natural measure of a symmetric Cantor set.** For `0 < c ≤ 1/2`, the self-similar
probability measure of `symmetricCantorIFS c` with equal weights is the restriction to the attractor
of the Hausdorff measure of dimension `log 2 / log c⁻¹`, with no normalising factor. -/
theorem IFS.IsSelfSimilarMeasure.eq_hausdorffMeasure_restrict_symmetricCantor {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {hc₀ : 0 < c} {hc₁ : c < 1}
    (hμ : (symmetricCantorIFS c hc₀ hc₁).IsSelfSimilarMeasure (fun _ ↦ 2⁻¹) μ) (hc : c ≤ 1 / 2)
    (hK : (symmetricCantorIFS c hc₀ hc₁).IsAttractor K) :
    μ = (μH[Real.log 2 / Real.log c⁻¹]).restrict K := by
  obtain ⟨hK', hne, heq⟩ := (isAttractor_symmetricCantorIFS_iff hc₀ hc₁).1 hK
  have h := hausdorffMeasure_symmetricCantor hc₀ hc hK' hne heq
  rw [← coe_symmetricCantorIFS_ratio_rpow hc₀ hc₁] at hμ
  rw [hμ.eq_inv_smul_hausdorffMeasure_restrict hK (by rw [h]; exact one_ne_zero), h, inv_one,
    one_smul]

/-- **Sharp mass bound for symmetric Cantor sets.** For `0 < c < 1` and `s = log 2 / log c⁻¹`, let
`K ⊆ ℝ` be a compact set equal to the union of its images under `x ↦ c x` and `x ↦ c x + (1 - c)`.
Then the part of `K` in any set `t` has `s`-dimensional Hausdorff measure at most `(diam t) ^ s`.
For `c ≤ 1/2` and `t = K` this is an equality. For `c > 1/2` the measure is `0`, since `s > 1`. -/
theorem hausdorffMeasure_symmetricCantor_inter_le (hc₀ : 0 < c) (hc₁ : c < 1) (hK : IsCompact K)
    (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) (t : Set ℝ) :
    μH[Real.log 2 / Real.log c⁻¹] (t ∩ K) ≤ ediam t ^ (Real.log 2 / Real.log c⁻¹) := by
  rcases lt_or_ge (1 / 2) c with hc | hc
  · have hs : 1 < Real.log 2 / Real.log c⁻¹ :=
      (one_lt_div (Real.log_pos ((one_lt_inv₀ hc₀).2 hc₁))).2
        (Real.log_lt_log (by positivity) ((inv_lt_comm₀ hc₀ two_pos).2 (by simpa using hc)))
    rw [Real.hausdorffMeasure_of_finrank_lt (by rwa [Module.finrank_self, Nat.cast_one])]
    exact zero_le
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hA := (isAttractor_symmetricCantorIFS_iff hc₀ hc₁).2 ⟨hK, hne, heq⟩
  obtain ⟨μ, ⟨_, hμ⟩, -⟩ := hA.existsUnique_isSelfSimilarMeasure (p := fun _ ↦ 2⁻¹)
    (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])
  rw [← Measure.restrict_apply' hK.measurableSet,
    ← hμ.eq_hausdorffMeasure_restrict_symmetricCantor hc hA]
  exact measure_le_ediam_rpow hc hμ t

/-! ### Dimensions -/

/-- *The Hausdorff dimension of a symmetric Cantor set.* For `0 < c ≤ 1/2`, a nonempty compact set
`K ⊆ ℝ` equal to the union of its images under `x ↦ c x` and `x ↦ c x + (1 - c)` has Hausdorff
dimension `log 2 / log c⁻¹`. For `c = 1/2` the set is `[0, 1]`. -/
theorem dimH_symmetricCantor (hc₀ : 0 < c) (hc : c ≤ 1 / 2) (hK : IsCompact K)
    (hne : K.Nonempty) (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    dimH K = ENNReal.ofReal (Real.log 2 / Real.log c⁻¹) := by
  have hc₁ : c < 1 := by linarith
  have h := hausdorffMeasure_symmetricCantor hc₀ hc hK hne heq
  rw [← Real.coe_toNNReal (Real.log 2 / Real.log c⁻¹) (div_nonneg (Real.log_nonneg one_le_two)
    (Real.log_nonneg ((one_le_inv₀ hc₀).2 hc₁.le)))] at h
  exact dimH_of_hausdorffMeasure_ne_zero_ne_top (h.trans_ne one_ne_zero)
    (h.trans_ne ENNReal.one_ne_top)

/-- *The upper box-counting dimension of a symmetric Cantor set.* For `0 < c ≤ 1/2`, a nonempty
compact set `K ⊆ ℝ` equal to the union of its images under `x ↦ c x` and `x ↦ c x + (1 - c)` has
upper box-counting dimension `log 2 / log c⁻¹`. -/
theorem upperBoxDim_symmetricCantor (hc₀ : 0 < c) (hc : c ≤ 1 / 2) (hK : IsCompact K)
    (hne : K.Nonempty) (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    upperBoxDim K = ENNReal.ofReal (Real.log 2 / Real.log c⁻¹) :=
  le_antisymm
    (((isAttractor_symmetricCantorIFS_iff hc₀ (by linarith)).2 ⟨hK, hne, heq⟩).upperBoxDim_le
      (sum_symmetricCantorIFS_ratio_rpow hc₀ _))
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
  refine ((isAttractor_symmetricCantorIFS_iff (c := 1 / 3) (by norm_num) (by norm_num)).2
    ⟨hK, hne, ?_⟩).unique ((isAttractor_symmetricCantorIFS_iff _ _).2
      ⟨isCompact_cantorSet, ⟨0, zero_mem_cantorSet⟩, cantorSet_eq_union_image⟩)
  conv_rhs => rw [← heq]
  congr 1 <;> exact image_congr fun x _ ↦ by ring

/-- **The Hausdorff measure of the Cantor set.** The middle-thirds Cantor set has Hausdorff measure
exactly `1` in its dimension `log 2 / log 3`. -/
@[simp]
theorem hausdorffMeasure_cantorSet : μH[Real.log 2 / Real.log 3] cantorSet = 1 := by
  simpa using hausdorffMeasure_symmetricCantor (by norm_num) (by norm_num) isCompact_cantorSet
    ⟨0, zero_mem_cantorSet⟩ cantorSet_eq_union_image

end TauCeti
