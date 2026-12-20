/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Privacy.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
import TauCeti.Statistics.Learning.Privacy.Mechanisms

/-!
# Differential privacy: the sparse vector technique

Given queries `f 0, f 1, …` on data sets and a threshold `T`, the algorithm **AboveThreshold**
(Dwork–Roth, *The algorithmic foundations of differential privacy*, 2014, Algorithm 1, p. 57) adds
Laplace noise of scale `2/ε` to `T` and independent Laplace noise of scale `4/ε` to each query
value, and reports the first query whose noisy value reaches the noisy threshold. Its output is the
index `j < k` of that query, or `k` if none of the first `k` queries reaches the threshold.

For queries of sensitivity at most one it is `ε`-differentially private, whatever the number `k` of
queries. The proof shifts the noise: if it halts at `j` on the data set `D`, then it halts at `j` on
a neighbouring data set `D'` once the noisy threshold is raised by `1` and the `j`-th query noise by
`2`, and the shift changes the law of the noise by at most the factor `e^(ε/2) e^(ε/2)`. The same
shift, without a query noise, handles the output `k`.

The queries are fixed in advance. Every answer before the halt is "below", so the queries of an
adaptive analyst are determined along the run as well.

## Main definitions

* `TauCeti.aboveThresholdIndex q ν t`: the halting index for query values `q`, query noise `ν` and
  noisy threshold `t`.
* `TauCeti.aboveThreshold f T ε k D`: the law of the halting index on the first `k` queries at the
  data set `D`, the zero measure for `ε ≤ 0`.

## Main results

* `TauCeti.aboveThresholdIndex_eq_iff`: the halting index is `j` exactly when `j ≤ k`, the noisy
  values before `j` are below the threshold, and the `j`-th one is not if `j < k`;
  `TauCeti.aboveThresholdIndex_le`, `TauCeti.measurable_aboveThresholdIndex`.
* `TauCeti.isProbabilityMeasure_aboveThreshold`, `TauCeti.aboveThreshold_of_nonpos`,
  `TauCeti.aboveThreshold_apply`: basic properties of the mechanism.
* `TauCeti.isDifferentiallyPrivate_aboveThreshold`: privacy (Dwork–Roth, Thm 3.23, p. 57).
* `TauCeti.measureReal_aboveThreshold_le`: accuracy with error `8 (log k + log (2 / β)) / ε` and
  failure probability `β`, when only the last query can come near the threshold (Dwork–Roth,
  Thm 3.24, p. 59).
* `TauCeti.aboveThreshold_spec`: the conjunction of the two.

The accuracy proof is adapted from `CKSD.one_sub_le_measureReal_aboveThreshold_accurate` in
B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Learning/Algorithms.lean`, which is stated for random variables carrying the Laplace laws.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

open Probability (laplaceMeasure)

variable {α X : Type*} {n k : ℕ}

/-! ### The halting index -/

/-- The halting index of AboveThreshold on the query values `q 0, …, q (k - 1)` with noisy threshold
`t` and query noise `ν`: the first `i < k` with `t ≤ q i + ν i`, and `k` if there is none. -/
def aboveThresholdIndex (q ν : Fin k → ℝ) (t : ℝ) : ℕ :=
  open scoped Classical in
  if h : ∃ i : ℕ, ∃ hi : i < k, t ≤ q ⟨i, hi⟩ + ν ⟨i, hi⟩ then Nat.find h else k

/-- **Characterization of the halting index**: it is `j` exactly when `j ≤ k`, all noisy query
values before `j` are below the threshold, and the `j`-th one is not if `j < k`. -/
theorem aboveThresholdIndex_eq_iff {q ν : Fin k → ℝ} {t : ℝ} {j : ℕ} :
    aboveThresholdIndex q ν t = j ↔ j ≤ k ∧ (∀ i : Fin k, (i : ℕ) < j → q i + ν i < t) ∧
      ∀ h : j < k, t ≤ q ⟨j, h⟩ + ν ⟨j, h⟩ := by
  classical
  rw [aboveThresholdIndex]
  split_ifs with h
  · rw [Nat.find_eq_iff]
    constructor
    · rintro ⟨⟨hj, hjt⟩, hlt⟩
      exact ⟨hj.le, fun i hi ↦ not_le.1 fun hle ↦ hlt i hi ⟨i.isLt, hle⟩, fun _ ↦ hjt⟩
    · rintro ⟨hj, hlt, hjt⟩
      have hjk : j < k := hj.lt_of_ne <| by
        rintro rfl
        obtain ⟨i, hi, hle⟩ := h
        exact (hlt ⟨i, hi⟩ hi).not_ge hle
      exact ⟨⟨hjk, hjt hjk⟩, fun i hi ⟨hik, hle⟩ ↦ (hlt ⟨i, hik⟩ hi).not_ge hle⟩
  · push Not at h
    constructor
    · rintro rfl
      exact ⟨le_rfl, fun i _ ↦ h i i.isLt, fun hk ↦ (lt_irrefl k hk).elim⟩
    · rintro ⟨hj, -, hjt⟩
      exact (hj.eq_of_not_lt fun hjk ↦ (h j hjk).not_ge (hjt hjk)).symm

/-- The halting index is at most the number of queries. -/
theorem aboveThresholdIndex_le (q ν : Fin k → ℝ) (t : ℝ) : aboveThresholdIndex q ν t ≤ k :=
  (aboveThresholdIndex_eq_iff.1 rfl).1

/-- The halting index is a measurable function of the threshold and the query noise. -/
theorem measurable_aboveThresholdIndex (q : Fin k → ℝ) :
    Measurable fun p : ℝ × (Fin k → ℝ) ↦ aboveThresholdIndex q p.2 p.1 := by
  refine measurable_to_countable' fun j ↦ ?_
  simp only [Set.preimage, Set.mem_singleton_iff, aboveThresholdIndex_eq_iff]
  measurability

/-! ### The mechanism -/

/-- **AboveThreshold** (Dwork–Roth, Algorithm 1): the law of the halting index on the query values
`f 0 D, …, f (k - 1) D`, with noisy threshold `T + Lap(2/ε)` and independent query noises
`Lap(4/ε)`. For `ε ≤ 0` it is the zero measure. -/
def aboveThreshold (f : ℕ → α → ℝ) (T ε : ℝ) (k : ℕ) (D : α) : Measure ℕ :=
  ((laplaceMeasure T (2 / ε)).prod (Measure.pi fun _ : Fin k ↦ laplaceMeasure 0 (4 / ε))).map
    fun p ↦ aboveThresholdIndex (fun i : Fin k ↦ f i D) p.2 p.1

/-- The defining formula of AboveThreshold. -/
theorem aboveThreshold_def (f : ℕ → α → ℝ) (T ε : ℝ) (k : ℕ) (D : α) :
    aboveThreshold f T ε k D =
      ((laplaceMeasure T (2 / ε)).prod (Measure.pi fun _ : Fin k ↦ laplaceMeasure 0 (4 / ε))).map
        fun p ↦ aboveThresholdIndex (fun i : Fin k ↦ f i D) p.2 p.1 :=
  (rfl)

/-- For `ε ≤ 0`, where the Laplace laws of the noise are zero, AboveThreshold is zero. -/
theorem aboveThreshold_of_nonpos (f : ℕ → α → ℝ) (T : ℝ) {ε : ℝ} (hε : ε ≤ 0) (k : ℕ) (D : α) :
    aboveThreshold f T ε k D = 0 := by
  rw [aboveThreshold_def, Probability.laplaceMeasure_of_nonpos (b := 2 / ε)
    (div_nonpos_of_nonneg_of_nonpos zero_le_two hε), Measure.zero_prod, Measure.map_zero]

/-- For `ε > 0` AboveThreshold releases probability measures. -/
theorem isProbabilityMeasure_aboveThreshold (f : ℕ → α → ℝ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (D : α) : IsProbabilityMeasure (aboveThreshold f T ε k D) := by
  have := Probability.isProbabilityMeasure_laplaceMeasure (b := 2 / ε) (by positivity) T
  have := Probability.isProbabilityMeasure_laplaceMeasure (b := 4 / ε) (by positivity) 0
  rw [aboveThreshold_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_aboveThresholdIndex _).aemeasurable).2 inferInstance

/-- AboveThreshold releases either zero measures or probability measures. -/
instance isZeroOrProbabilityMeasure_aboveThreshold (f : ℕ → α → ℝ) (T ε : ℝ) (k : ℕ) (D : α) :
    IsZeroOrProbabilityMeasure (aboveThreshold f T ε k D) := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [aboveThreshold_of_nonpos f T hε]
    infer_instance
  · have := isProbabilityMeasure_aboveThreshold f T hε k D
    infer_instance

/-- The probability of a set of halting indices under AboveThreshold, in terms of the noise. -/
theorem aboveThreshold_apply (f : ℕ → α → ℝ) (T ε : ℝ) (k : ℕ) (D : α) (A : Set ℕ) :
    aboveThreshold f T ε k D A =
      (laplaceMeasure T (2 / ε)).prod (Measure.pi fun _ : Fin k ↦ laplaceMeasure 0 (4 / ε))
        ((fun p ↦ aboveThresholdIndex (fun i : Fin k ↦ f i D) p.2 p.1) ⁻¹' A) := by
  rw [aboveThreshold_def, Measure.map_apply (measurable_aboveThresholdIndex _) .of_discrete]

/-! ### Privacy -/

/-- Adding `1` to the noisy threshold and `2` to at most one query noise, the `j`-th, multiplies
the law of the noise by at most `e^ε`, as a measure. -/
private theorem map_shift_noise_le (T ε : ℝ) (k j : ℕ) :
    ((laplaceMeasure T (2 / ε)).prod (Measure.pi fun _ : Fin k ↦ laplaceMeasure 0 (4 / ε))).map
        (Prod.map (· + 1) fun ν (i : Fin k) ↦ ν i + if (i : ℕ) = j then 2 else 0) ≤
      ENNReal.ofReal (Real.exp ε) •
        (laplaceMeasure T (2 / ε)).prod (Measure.pi fun _ : Fin k ↦ laplaceMeasure 0 (4 / ε)) := by
  rcases le_or_gt ε 0 with hε | hε
  · simp [div_nonpos_of_nonneg_of_nonpos zero_le_two hε]
  set s : Fin k → ℝ := fun i ↦ if (i : ℕ) = j then 2 else 0
  have hs : ∑ i, |s i - 0| ≤ 2 := by
    simp only [s, sub_zero]
    rcases lt_or_ge j k with hj | hj
    · rw [Finset.sum_eq_single ⟨j, hj⟩ (by simp +contextual [Fin.ext_iff]) (by simp)]
      simp
    · rw [Finset.sum_eq_zero fun i _ ↦ by simp [(i.isLt.trans_le hj).ne]]
      exact zero_le_two
  have h₁ : laplaceMeasure (T + 1) (2 / ε) ≤
      ENNReal.ofReal (Real.exp (ε / 2)) • laplaceMeasure T (2 / ε) := by
    refine (Probability.laplaceMeasure_le_smul (T + 1) T (2 / ε)).trans_eq ?_
    simp
  have h₂ : (Measure.pi fun i : Fin k ↦ laplaceMeasure (s i) (4 / ε)) ≤
      ENNReal.ofReal (Real.exp (ε / 2)) • Measure.pi fun _ : Fin k ↦ laplaceMeasure 0 (4 / ε) := by
    have h := laplaceMechanism_le_smul (α := Fin k → ℝ) (fun x ↦ x) (4 / ε) s 0
    simp only [laplaceMechanism_def, Pi.zero_apply] at h
    have hsum : (∑ i, |s i - 0|) / (4 / ε) ≤ ε / 2 :=
      (div_le_div_of_nonneg_right hs (by positivity)).trans_eq (by field_simp; norm_num)
    exact h.trans (by gcongr)
  have hmap : (Measure.pi fun _ : Fin k ↦ laplaceMeasure 0 (4 / ε)).map (fun ν i ↦ ν i + s i) =
      Measure.pi fun i : Fin k ↦ laplaceMeasure (s i) (4 / ε) := by
    rw [Measure.pi_map_pi (f := fun i x ↦ x + s i) fun _ ↦ by fun_prop]
    simp
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hmap,
    Probability.laplaceMeasure_map_add_const]
  refine (Measure.prod_mono h₁ h₂).trans_eq ?_
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, add_halves]

/-- **Privacy of AboveThreshold** (Dwork–Roth, Thm 3.23): for queries of sensitivity at most one,
the halting index of AboveThreshold is `ε`-differentially private, for every number of queries. For
`ε ≤ 0` this holds because the mechanism is the zero measure. -/
theorem isDifferentiallyPrivate_aboveThreshold [DecidableEq X] (f : ℕ → (Fin n → X) → ℝ) (T ε : ℝ)
    (k : ℕ) (hsens : ∀ i < k, ∀ D D', hammingDist D D' ≤ 1 → |f i D - f i D'| ≤ 1) :
    IsDifferentiallyPrivate (aboveThreshold f T ε k) ε 0 := by
  refine (isDifferentiallyPrivate_iff_measure_le (fun _ ↦ inferInstance) le_rfl).2
    fun D D' hD A _ ↦ ?_
  rw [ENNReal.ofReal_zero, add_zero, ← Measure.tsum_indicator_apply_singleton _ A .of_discrete,
    ← Measure.tsum_indicator_apply_singleton (aboveThreshold f T ε k D') A .of_discrete,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j ↦ ?_
  by_cases hj : j ∈ A
  swap
  · simp [hj]
  rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj, aboveThreshold_apply, aboveThreshold_apply]
  -- shifting the threshold by `1` and the `j`-th query noise by `2` maps the event for `D` into
  -- the event for `D'`
  have hmeas : Measurable (Prod.map (· + 1) fun (ν : Fin k → ℝ) i ↦
      ν i + if (i : ℕ) = j then (2 : ℝ) else 0 : ℝ × (Fin k → ℝ) → _) := by fun_prop
  refine le_trans (measure_mono ?_) (((Measure.le_map_apply hmeas.aemeasurable _).trans
    (map_shift_noise_le T ε k j _)).trans_eq (by rw [smul_apply, smul_eq_mul]))
  rintro ⟨t, ν⟩ h
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Prod.map_apply,
    aboveThresholdIndex_eq_iff] at h ⊢
  refine ⟨h.1, fun i hi ↦ ?_, fun hjk ↦ ?_⟩
  · have h₁ := h.2.1 i hi
    have h₂ := abs_le.1 (hsens i i.isLt D D' hD)
    rw [ite_eq_right hi.ne]
    linarith
  · have h₁ := h.2.2 hjk
    have h₂ := abs_le.1 (hsens j hjk D D' hD)
    simp only [ite_true]
    linarith

/-! ### Accuracy -/

/-- If the threshold noise and all query noises are at most `a / 2` in absolute value, and only the
last query value can reach `T - a`, then the halting index is at least `k - 1`, a query at which
the mechanism halts has value at least `T - a`, and the earlier ones have value at most `T + a`. -/
private theorem aboveThresholdIndex_accurate {q : ℕ → ℝ} {ν : Fin k → ℝ} {t T a : ℝ}
    (ht : |t - T| ≤ a / 2) (hν : ∀ i, |ν i| ≤ a / 2) (hlow : ∀ i < k - 1, q i < T - a) {j : ℕ}
    (hj : aboveThresholdIndex (fun i : Fin k ↦ q i) ν t = j) :
    k - 1 ≤ j ∧ (j < k → T - a ≤ q j) ∧ ∀ i < j, i < k → q i ≤ T + a := by
  obtain ⟨-, hbelow, habove⟩ := aboveThresholdIndex_eq_iff.1 hj
  have ht := abs_le.1 ht
  have hhalt (hjk : j < k) : T - a ≤ q j := by
    linarith [habove hjk, abs_le.1 (hν ⟨j, hjk⟩)]
  refine ⟨not_lt.1 fun hlt ↦ ?_, hhalt, fun i hij hik ↦ ?_⟩
  · exact (hlow j hlt).not_ge (hhalt (by omega))
  · linarith [hbelow ⟨i, hik⟩ hij, abs_le.1 (hν ⟨i, hik⟩)]

/-- The probability that the threshold noise or one of the `k` query noises exceeds `a / 2` in
absolute value is at most `(k + 1) exp (-(a ε / 8))`. For `ε ≤ 0` the left side is `0`, and for
`ε > 0` and `a < 0` the right side is more than `1`. -/
private theorem measureReal_noise_le (T ε a : ℝ) (k : ℕ) :
    ((laplaceMeasure T (2 / ε)).prod (Measure.pi fun _ : Fin k ↦ laplaceMeasure 0 (4 / ε))).real
        {p | ¬ (|p.1 - T| ≤ a / 2 ∧ ∀ i, |p.2 i| ≤ a / 2)} ≤
      (k + 1) * Real.exp (-(a * ε / 8)) := by
  rcases le_or_gt ε 0 with hε | hε
  · simp only [Probability.laplaceMeasure_of_nonpos
      (div_nonpos_of_nonneg_of_nonpos zero_le_two hε), Measure.zero_prod, measureReal_zero_apply]
    positivity
  have := Probability.isProbabilityMeasure_laplaceMeasure (b := 2 / ε) (by positivity) T
  have := Probability.isProbabilityMeasure_laplaceMeasure (b := 4 / ε) (by positivity) 0
  rcases lt_or_ge a 0 with ha | ha
  · refine measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (by simp) ?_)
    have := mul_neg_of_neg_of_pos ha hε
    exact Real.one_le_exp (by linarith)
  set P := (laplaceMeasure T (2 / ε)).prod (Measure.pi fun _ : Fin k ↦ laplaceMeasure 0 (4 / ε))
  have ht : P.real {p | a / 2 < |p.1 - T|} ≤ Real.exp (-(a * ε / 8)) := by
    refine (measurePreserving_fst.measureReal_preimage (s := {x | a / 2 < |x - T|})
      (measurableSet_lt (by fun_prop) (by fun_prop)).nullMeasurableSet).trans_le ?_
    rw [Probability.measureReal_lt_abs_sub_laplaceMeasure (by positivity) T (by positivity),
      Real.exp_le_exp, neg_div, neg_le_neg_iff, div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  have hν (i : Fin k) : P.real {p | a / 2 < |p.2 i|} = Real.exp (-(a * ε / 8)) := by
    refine (((measurePreserving_eval (fun _ : Fin k ↦ laplaceMeasure 0 (4 / ε)) i).comp
      measurePreserving_snd).measureReal_preimage (s := {x | a / 2 < |x|})
      (measurableSet_lt (by fun_prop) (by fun_prop)).nullMeasurableSet).trans ?_
    have h := Probability.measureReal_lt_abs_sub_laplaceMeasure (b := 4 / ε) (by positivity) 0
      (t := a / 2) (by positivity)
    simp only [sub_zero] at h
    rw [h, neg_div, div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
    norm_num
  have hset : {p : ℝ × (Fin k → ℝ) | ¬ (|p.1 - T| ≤ a / 2 ∧ ∀ i, |p.2 i| ≤ a / 2)} =
      {p | a / 2 < |p.1 - T|} ∪ ⋃ i, {p | a / 2 < |p.2 i|} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, not_and_or, not_forall, not_le]
  calc P.real _ ≤ Real.exp (-(a * ε / 8)) + ∑ _i : Fin k, Real.exp (-(a * ε / 8)) := by
        rw [hset]
        refine (measureReal_union_le _ _).trans (add_le_add ht ?_)
        exact (measureReal_iUnion_fintype_le _).trans_eq (Finset.sum_congr rfl fun i _ ↦ hν i)
    _ = (k + 1) * Real.exp (-(a * ε / 8)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The choice of the error in AboveThreshold: `(k + 1) exp (-(log k + log (2 / β))) ≤ β`. For
`k ≥ 1` the exponential is `β / (2 k)`. -/
private theorem add_one_mul_exp_neg_log_add_log_le {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (k + 1) * Real.exp (-(Real.log k + Real.log (2 / β))) ≤ β := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero, Real.log_zero, zero_add, zero_add, one_mul, ← Real.log_inv,
      Real.exp_log (by positivity), inv_div]
    linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_inv, Real.exp_log (by positivity),
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_div_assoc', mul_div_cancel₀ _ hβ.ne']
  linarith

/-- **Accuracy of AboveThreshold** (Dwork–Roth, Thm 3.24). Let `β > 0` and
`α = 8 (log k + log (2 / β)) / ε`. If among the first `k` queries only the last can have value at
least `T - α`, then the probability of the following event is at most `β`: the halting index `j` is
less than `k - 1`, or `j < k` and the query at which the mechanism halts has value less than
`T - α`, or an earlier query has value greater than `T + α`. For `ε ≤ 0`, where the mechanism is the
zero measure, and for `k = 0` or `β ≥ 1` the bound is trivial. -/
theorem measureReal_aboveThreshold_le (f : ℕ → α → ℝ) (T ε : ℝ) {β : ℝ} (hβ : 0 < β)
    (k : ℕ) (D : α) (hlow : ∀ i < k - 1, f i D < T - 8 * (Real.log k + Real.log (2 / β)) / ε) :
    (aboveThreshold f T ε k D).real {j | ¬ (k - 1 ≤ j ∧
      (j < k → T - 8 * (Real.log k + Real.log (2 / β)) / ε ≤ f j D) ∧
      ∀ i < j, i < k → f i D ≤ T + 8 * (Real.log k + Real.log (2 / β)) / ε)} ≤ β := by
  rcases le_or_gt ε 0 with hε | hε
  · simpa [aboveThreshold_of_nonpos f T hε] using hβ.le
  have hnoise := measureReal_noise_le T ε (8 * (Real.log k + Real.log (2 / β)) / ε) k
  rw [div_mul_cancel₀ _ hε.ne', mul_div_cancel_left₀ _ (by norm_num)] at hnoise
  rw [measureReal_def, aboveThreshold_apply, ← measureReal_def]
  refine (measureReal_mono ?_).trans (hnoise.trans (add_one_mul_exp_neg_log_add_log_le hβ k))
  -- if all noises are at most `α / 2` in absolute value, the halting index is accurate
  exact fun p hp hgood ↦ hp (aboveThresholdIndex_accurate hgood.1 hgood.2 hlow rfl)

/-- **The sparse vector technique** (Dwork–Roth, Thm 3.23 and Thm 3.24): AboveThreshold on queries
of sensitivity at most one is `ε`-differentially private for every number of queries, and when
among the first `k` queries only the last can reach `T - α`, where
`α = 8 (log k + log (2 / β)) / ε`, it is `(α, β)`-accurate in the sense of
`TauCeti.measureReal_aboveThreshold_le`. -/
theorem aboveThreshold_spec [DecidableEq X] (f : ℕ → (Fin n → X) → ℝ) (T ε : ℝ)
    (hsens : ∀ i D D', hammingDist D D' ≤ 1 → |f i D - f i D'| ≤ 1) :
    (∀ k, IsDifferentiallyPrivate (aboveThreshold f T ε k) ε 0) ∧
      ∀ (k : ℕ) (β : ℝ), 0 < β → ∀ D : Fin n → X,
        (∀ i < k - 1, f i D < T - 8 * (Real.log k + Real.log (2 / β)) / ε) →
        (aboveThreshold f T ε k D).real {j | ¬ (k - 1 ≤ j ∧
          (j < k → T - 8 * (Real.log k + Real.log (2 / β)) / ε ≤ f j D) ∧
          ∀ i < j, i < k → f i D ≤ T + 8 * (Real.log k + Real.log (2 / β)) / ε)} ≤ β :=
  ⟨fun k ↦ isDifferentiallyPrivate_aboveThreshold f T ε k fun i _ ↦ hsens i,
    fun k _ hβ D hlow ↦ measureReal_aboveThreshold_le f T ε hβ k D hlow⟩

end TauCeti
