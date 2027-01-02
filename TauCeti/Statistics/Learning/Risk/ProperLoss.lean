/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
public import TauCeti.InformationTheory.ConditionalLabelEntropy
public import TauCeti.InformationTheory.LabelEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.KLFun
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Real

/-!
# Proper losses: logarithmic loss and Brier score

A scoring rule `L : (ι → ℝ) → ι → ℝ` assigns a loss `L q j` when a predictive distribution `q` is
reported and outcome `j` occurs. Under outcome weights `p`, the expected loss is
`expectedLoss L p q = ∑ j, p j * L q j`. A loss is *proper* on `S` if truthful reporting `q = p`
minimizes expected loss over `S`, and *strictly proper* if `q = p` is the unique minimizer. The
Bayes risk `p ↦ expectedLoss L p p` is concave on any convex `S` for a proper loss and strictly
concave for a strictly proper loss.

This file formalizes the two canonical strictly proper losses on finite outcome types:

* **Logarithmic loss** (`logLoss q j = -Real.log (q j)`): for nonnegative `p`, `q` with
  `∑ j, q j ≤ ∑ j, p j` and `0 < p j → 0 < q j`, cross-entropy decomposes into Shannon entropy plus
  relative entropy (`TauCeti.crossEntropy_eq_entropy_add_relEntropy`) and equals entropy iff
  `q = p` (`TauCeti.crossEntropy_eq_entropy_iff`). In `ℝ≥0∞`, using `TauCeti.atomInformation`
  identifies excess expected log loss over all of `simplex ι` with `InformationTheory.klDiv`
  (`TauCeti.ennCrossEntropy_eq_entropy_add_klDiv`).
* **Brier loss** (`brierLoss q j = ∑ k, (q k - if k = j then 1 else 0) ^ 2`): for `∑ j, p j = 1`
  and any `q : ι → ℝ`, the Bayes risk is `1 - ∑ k, p k ^ 2` and the excess expected Brier loss is
  `∑ k, (q k - p k) ^ 2` (`TauCeti.brierScore_sub_eq`).

## Main definitions

* `TauCeti.expectedLoss`, `TauCeti.IsProperLossOn`, `TauCeti.IsStrictlyProperLossOn`
* `TauCeti.logLoss`, `TauCeti.brierLoss`

## Main results

* `TauCeti.IsProperLossOn.concaveOn_bayesRisk`,
  `TauCeti.IsStrictlyProperLossOn.strictConcaveOn_bayesRisk`
* `TauCeti.crossEntropy_eq_entropy_add_relEntropy`, `TauCeti.crossEntropy_eq_entropy_iff`,
  `TauCeti.isStrictlyProperLossOn_logLoss`, `TauCeti.strictConcaveOn_shannonEntropy`,
  `TauCeti.strictConcaveOn_shannonEntropy_simplex`
* `TauCeti.klDiv_sum_ofReal_smul_dirac`, `TauCeti.ennCrossEntropy_eq_entropy_add_klDiv`,
  `TauCeti.entropy_le_ennCrossEntropy`, `TauCeti.ennCrossEntropy_eq_entropy_iff`
* `TauCeti.brierScore_sub_eq`, `TauCeti.expectedLoss_brierLoss_self`,
  `TauCeti.isStrictlyProperLossOn_brierLoss`, `TauCeti.strictConcaveOn_one_sub_sum_sq`,
  `TauCeti.strictConcaveOn_one_sub_sum_sq_simplex`
* `TauCeti.integral_loss_eq_expectedLoss`,
  `TauCeti.integral_logLoss_eq_labelEntropy_add_relEntropy`, `TauCeti.integral_brierLoss_sub_eq`

## References

* L. Breiman, J. H. Friedman, R. A. Olshen, C. J. Stone, *Classification and Regression Trees*,
  Wadsworth, 1984, Proposition 4.19, p. 122.
* T. Gneiting, A. E. Raftery, *Strictly proper scoring rules, prediction, and estimation*,
  J. Amer. Statist. Assoc. 102 (2007), 359–378.
-/

public section

open MeasureTheory InformationTheory Finset Set
open scoped ENNReal

namespace TauCeti

/-! ### General proper losses -/

section ProperLoss

variable {ι : Type*} [Fintype ι]

/-- The expected loss `∑ j, p j * L q j` of reporting `q` under outcome weights `p`. -/
def expectedLoss (L : (ι → ℝ) → ι → ℝ) (p q : ι → ℝ) : ℝ := ∑ j, p j * L q j

/-- The defining formula of `expectedLoss`. -/
theorem expectedLoss_def (L : (ι → ℝ) → ι → ℝ) (p q : ι → ℝ) :
    expectedLoss L p q = ∑ j, p j * L q j := (rfl)

/-- Expected loss is additive in the outcome weight vector. -/
theorem expectedLoss_add_left (L : (ι → ℝ) → ι → ℝ) (p₁ p₂ q : ι → ℝ) :
    expectedLoss L (p₁ + p₂) q = expectedLoss L p₁ q + expectedLoss L p₂ q := by
  simp only [expectedLoss_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Expected loss is homogeneous in the outcome weight vector. -/
theorem expectedLoss_smul_left (L : (ι → ℝ) → ι → ℝ) (a : ℝ) (p q : ι → ℝ) :
    expectedLoss L (a • p) q = a * expectedLoss L p q := by
  simp only [expectedLoss_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- A loss `L` is **proper** on `S` if truthful reporting minimizes expected loss over `S`. -/
def IsProperLossOn (L : (ι → ℝ) → ι → ℝ) (S : Set (ι → ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, expectedLoss L p p ≤ expectedLoss L p q

/-- A loss `L` is **strictly proper** on `S` if truthful reporting uniquely minimizes expected
loss over `S`. -/
def IsStrictlyProperLossOn (L : (ι → ℝ) → ι → ℝ) (S : Set (ι → ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, q ≠ p → expectedLoss L p p < expectedLoss L p q

/-- Restricting the domain preserves properness. -/
theorem IsProperLossOn.mono {L : (ι → ℝ) → ι → ℝ} {S S' : Set (ι → ℝ)}
    (hL : IsProperLossOn L S) (hS : S' ⊆ S) : IsProperLossOn L S' :=
  fun p hp q hq ↦ hL p (hS hp) q (hS hq)

/-- Restricting the domain preserves strict properness. -/
theorem IsStrictlyProperLossOn.mono {L : (ι → ℝ) → ι → ℝ} {S S' : Set (ι → ℝ)}
    (hL : IsStrictlyProperLossOn L S) (hS : S' ⊆ S) : IsStrictlyProperLossOn L S' :=
  fun p hp q hq hne ↦ hL p (hS hp) q (hS hq) hne

/-- Every strictly proper loss is proper. -/
theorem IsStrictlyProperLossOn.isProperLossOn {L : (ι → ℝ) → ι → ℝ} {S : Set (ι → ℝ)}
    (hL : IsStrictlyProperLossOn L S) : IsProperLossOn L S := fun p hp q hq ↦ by
  rcases eq_or_ne q p with rfl | hne
  · exact le_rfl
  · exact (hL p hp q hq hne).le

/-- For a proper loss on `S`, every `p ∈ S` minimizes `expectedLoss L p` over `S`. -/
theorem IsProperLossOn.isMinOn_expectedLoss {L : (ι → ℝ) → ι → ℝ} {S : Set (ι → ℝ)}
    (hL : IsProperLossOn L S) {p : ι → ℝ} (hp : p ∈ S) : IsMinOn (expectedLoss L p) S p :=
  isMinOn_iff.2 fun q hq ↦ hL p hp q hq

/-- For a strictly proper loss on `S`, `expectedLoss L p q = expectedLoss L p p` iff `q = p`. -/
theorem IsStrictlyProperLossOn.expectedLoss_eq_iff {L : (ι → ℝ) → ι → ℝ} {S : Set (ι → ℝ)}
    (hL : IsStrictlyProperLossOn L S) {p q : ι → ℝ} (hp : p ∈ S) (hq : q ∈ S) :
    expectedLoss L p q = expectedLoss L p p ↔ q = p :=
  ⟨fun h ↦ by_contra fun hne ↦ (hL p hp q hq hne).ne' h, fun h ↦ by rw [h]⟩

/-- For a strictly proper loss on `S`, the unique minimizer of `expectedLoss L p` on `S` is `p`. -/
theorem IsStrictlyProperLossOn.isMinOn_expectedLoss_iff {L : (ι → ℝ) → ι → ℝ} {S : Set (ι → ℝ)}
    (hL : IsStrictlyProperLossOn L S) {p q : ι → ℝ} (hp : p ∈ S) (hq : q ∈ S) :
    IsMinOn (expectedLoss L p) S q ↔ q = p :=
  ⟨fun hmin ↦ (hL.expectedLoss_eq_iff hp hq).1
    (le_antisymm (isMinOn_iff.1 hmin p hp) (hL.isProperLossOn p hp q hq)),
    fun h ↦ by rw [h]; exact hL.isProperLossOn.isMinOn_expectedLoss hp⟩

private theorem expectedLoss_const_mul_add (L : (ι → ℝ) → ι → ℝ) (c : ℝ) (b p r : ι → ℝ) :
    expectedLoss (fun q j ↦ c * L q j + b j) p r =
      c * expectedLoss L p r + ∑ j, p j * b j := by
  simp only [expectedLoss_def, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegative scaling and adding an outcome-dependent baseline preserve properness. -/
theorem IsProperLossOn.const_mul_add {L : (ι → ℝ) → ι → ℝ} {S : Set (ι → ℝ)}
    (hL : IsProperLossOn L S) {c : ℝ} (hc : 0 ≤ c) (b : ι → ℝ) :
    IsProperLossOn (fun q j ↦ c * L q j + b j) S := by
  intro p hp q hq
  rw [expectedLoss_const_mul_add, expectedLoss_const_mul_add]
  linarith [mul_le_mul_of_nonneg_left (hL p hp q hq) hc]

/-- Strictly positive scaling and adding an outcome-dependent baseline preserve strict
properness. -/
theorem IsStrictlyProperLossOn.const_mul_add {L : (ι → ℝ) → ι → ℝ} {S : Set (ι → ℝ)}
    (hL : IsStrictlyProperLossOn L S) {c : ℝ} (hc : 0 < c) (b : ι → ℝ) :
    IsStrictlyProperLossOn (fun q j ↦ c * L q j + b j) S := by
  intro p hp q hq hne
  rw [expectedLoss_const_mul_add, expectedLoss_const_mul_add]
  linarith [mul_lt_mul_of_pos_left (hL p hp q hq hne) hc]

/-- **Concavity of the Bayes risk.** For any proper loss `L` on a convex set `S`, the Bayes risk
`p ↦ expectedLoss L p p` is concave on `S`. -/
theorem IsProperLossOn.concaveOn_bayesRisk {L : (ι → ℝ) → ι → ℝ} {S : Set (ι → ℝ)}
    (hL : IsProperLossOn L S) (hS : Convex ℝ S) :
    ConcaveOn ℝ S fun p ↦ expectedLoss L p p := by
  refine ⟨hS, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hp : a • p₁ + b • p₂ ∈ S := hS hp₁ hp₂ ha hb hab
  simp only [smul_eq_mul]
  rw [expectedLoss_add_left, expectedLoss_smul_left, expectedLoss_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (hL p₁ hp₁ _ hp) ha)
    (mul_le_mul_of_nonneg_left (hL p₂ hp₂ _ hp) hb)

/-- **Strict concavity of the Bayes risk.** For any strictly proper loss `L` on a convex set `S`,
the Bayes risk `p ↦ expectedLoss L p p` is strictly concave on `S`. -/
theorem IsStrictlyProperLossOn.strictConcaveOn_bayesRisk {L : (ι → ℝ) → ι → ℝ} {S : Set (ι → ℝ)}
    (hL : IsStrictlyProperLossOn L S) (hS : Convex ℝ S) :
    StrictConcaveOn ℝ S fun p ↦ expectedLoss L p p := by
  refine ⟨hS, fun p₁ hp₁ p₂ hp₂ hne a b ha hb hab ↦ ?_⟩
  have hp : a • p₁ + b • p₂ ∈ S := hS hp₁ hp₂ ha.le hb.le hab
  simp only [smul_eq_mul]
  rw [expectedLoss_add_left, expectedLoss_smul_left, expectedLoss_smul_left]
  exact add_lt_add
    (mul_lt_mul_of_pos_left
      (hL p₁ hp₁ _ hp fun h ↦ hne (left_mem_openSegment_iff.1 ⟨a, b, ha, hb, hab, h⟩)) ha)
    (mul_lt_mul_of_pos_left
      (hL p₂ hp₂ _ hp fun h ↦ hne (right_mem_openSegment_iff.1 ⟨a, b, ha, hb, hab, h⟩)) hb)

/-- For a finite measure `P` and a finite-valued label `Y` with measurable fibres, the Bochner
integral of a loss `L q (Y ω)` equals the expected loss under the fibre masses
`j ↦ P.real (Y ⁻¹' {j})`. -/
theorem integral_loss_eq_expectedLoss {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (L : (ι → ℝ) → ι → ℝ) (q : ι → ℝ)
    {Y : Ω → ι} (hY : ∀ j, MeasurableSet (Y ⁻¹' {j})) :
    ∫ ω, L q (Y ω) ∂P = expectedLoss L (fun j ↦ P.real (Y ⁻¹' {j})) q := by
  let : MeasurableSpace ι := ⊤
  rw [integral_comp_eq_sum_measureReal_preimage_singleton (measurable_to_countable' hY).aemeasurable
    (L q), expectedLoss_def]
  simp only [smul_eq_mul]

end ProperLoss

/-! ### Logarithmic loss, cross-entropy, and relative entropy -/

section LogarithmicLoss

/-- The real logarithmic loss `-Real.log (q j)` of a report `q` on outcome `j`. -/
noncomputable def logLoss {ι : Type*} (q : ι → ℝ) (j : ι) : ℝ := -Real.log (q j)

/-- The defining formula of `logLoss`. -/
theorem logLoss_def {ι : Type*} (q : ι → ℝ) (j : ι) : logLoss q j = -Real.log (q j) := (rfl)

private theorem mul_log_div_sub_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a → 0 < b) : 0 ≤ a * Real.log (a / b) - (a - b) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [hb]
  · have hb' := hab ha'
    have hkl : b * klFun (a / b) = a * Real.log (a / b) - (a - b) := by
      rw [mul_klFun_div hb'.ne', Real.log_div ha'.ne' hb'.ne']; ring
    rw [← hkl]
    exact mul_nonneg hb'.le (klFun_nonneg (div_nonneg ha hb'.le))

private theorem mul_log_div_sub_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hab : 0 < a → 0 < b) :
    a * Real.log (a / b) - (a - b) = 0 ↔ b = a := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  · have hb' := hab ha'
    have hkl : b * klFun (a / b) = a * Real.log (a / b) - (a - b) := by
      rw [mul_klFun_div hb'.ne', Real.log_div ha'.ne' hb'.ne']; ring
    rw [← hkl, mul_eq_zero, or_iff_right hb'.ne',
      klFun_eq_zero_iff (div_nonneg ha hb'.le), div_eq_one_iff_eq hb'.ne', eq_comm]

variable {ι : Type*} [Fintype ι]

/-- The expected logarithmic loss is the cross-entropy `-∑ j, p j * Real.log (q j)`. -/
theorem expectedLoss_logLoss (p q : ι → ℝ) :
    expectedLoss logLoss p q = -∑ j, p j * Real.log (q j) := by
  simp only [expectedLoss_def, logLoss_def, mul_neg, Finset.sum_neg_distrib]

/-- **Algebraic cross-entropy decomposition.** Whenever `q j ≠ 0` at every coordinate where
`p j ≠ 0`, `-∑ j, p j * log (q j) = -∑ j, p j * log (p j) + ∑ j, p j * log (p j / q j)`.
No sign or normalization assumptions on `p` or `q` are needed for the identity alone. -/
theorem neg_sum_mul_log_eq_add_sum_mul_log_div (p q : ι → ℝ) (hpq : ∀ j, p j ≠ 0 → q j ≠ 0) :
    -∑ j, p j * Real.log (q j) =
      -∑ j, p j * Real.log (p j) + ∑ j, p j * Real.log (p j / q j) := by
  have hterm (j : ι) :
      p j * Real.log (p j) - p j * Real.log (p j / q j) = p j * Real.log (q j) := by
    rcases eq_or_ne (p j) 0 with hp | hp
    · simp [hp]
    · rw [Real.log_div hp (hpq j hp)]
      ring
  have hsum : (∑ j, p j * Real.log (p j)) - ∑ j, p j * Real.log (p j / q j) =
      ∑ j, p j * Real.log (q j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  linarith

/-- **Gibbs' inequality.** For nonnegative vectors `p`, `q` with `∑ j, q j ≤ ∑ j, p j` and
`0 < q j` whenever `0 < p j`, the relative entropy sum `∑ j, p j * Real.log (p j / q j)` is
nonnegative. -/
theorem sum_mul_log_div_nonneg {p q : ι → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hq0 : ∀ j, 0 ≤ q j)
    (hsum : ∑ j, q j ≤ ∑ j, p j) (hpq : ∀ j, 0 < p j → 0 < q j) :
    0 ≤ ∑ j, p j * Real.log (p j / q j) := by
  have hzero : ∀ j ∈ (Finset.univ : Finset ι), q j = 0 → p j = 0 := fun j _ hqj ↦
    le_antisymm (not_lt.1 fun hpj ↦ (hpq j hpj).ne' hqj) (hp0 j)
  refine le_trans ?_
    (sum_mul_log_div_le_of_nonneg (s := Finset.univ) (fun j _ ↦ hp0 j) (fun j _ ↦ hq0 j) hzero)
  rcases (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hq0 j).eq_or_lt with hQ | hQ
  · rw [← hQ, div_zero, Real.log_zero, mul_zero]
  · exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ hp0 j)
      (Real.log_nonneg ((one_le_div hQ).2 hsum))

/-- **Equality case of Gibbs' inequality.** Under `0 ≤ p`, `0 ≤ q`, `∑ j, q j ≤ ∑ j, p j`, and
`0 < p j → 0 < q j`, the relative entropy `∑ j, p j * Real.log (p j / q j)` vanishes if and only
if `q = p`. -/
theorem sum_mul_log_div_eq_zero_iff {p q : ι → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hq0 : ∀ j, 0 ≤ q j)
    (hsum : ∑ j, q j ≤ ∑ j, p j) (hpq : ∀ j, 0 < p j → 0 < q j) :
    ∑ j, p j * Real.log (p j / q j) = 0 ↔ q = p := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hdecomp :
        (∑ j, p j - ∑ j, q j) + ∑ j, (p j * Real.log (p j / q j) - (p j - q j)) = 0 := by
      simpa only [Finset.sum_sub_distrib, sub_add_sub_cancel, add_sub_cancel] using h
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ p j * Real.log (p j / q j) - (p j - q j) :=
      fun j _ ↦ mul_log_div_sub_nonneg (hp0 j) (hq0 j) (hpq j)
    have hsum0 : ∑ j, (p j * Real.log (p j / q j) - (p j - q j)) = 0 :=
      le_antisymm (by linarith [sub_nonneg.2 hsum]) (Finset.sum_nonneg hnonneg)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum0
    funext j
    exact (mul_log_div_sub_eq_zero_iff (hp0 j) (hpq j)).1 (hzero j (Finset.mem_univ j))
  · rintro rfl
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases eq_or_ne (q j) 0 with hq | hq
    · simp [hq]
    · simp [div_self hq]

/-- **The logarithmic loss is proper.** For nonnegative vectors `p`, `q` with
`∑ j, q j ≤ ∑ j, p j` and `0 < q j` whenever `0 < p j`, the expected logarithmic loss
`-∑ j, p j * Real.log (q j)` equals the Shannon entropy `-∑ j, p j * Real.log (p j)` plus the
relative entropy `∑ j, p j * Real.log (p j / q j)`, and is therefore at least the entropy. -/
theorem crossEntropy_eq_entropy_add_relEntropy (p q : ι → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hq0 : ∀ j, 0 ≤ q j) (hsum : ∑ j, q j ≤ ∑ j, p j)
    (hpq : ∀ j, 0 < p j → 0 < q j) :
    -∑ j, p j * Real.log (q j) =
        -∑ j, p j * Real.log (p j) + ∑ j, p j * Real.log (p j / q j) ∧
      -∑ j, p j * Real.log (p j) ≤ -∑ j, p j * Real.log (q j) := by
  have hne : ∀ j, p j ≠ 0 → q j ≠ 0 :=
    fun j hp ↦ (hpq j ((hp0 j).lt_of_ne' hp)).ne'
  have hdec := neg_sum_mul_log_eq_add_sum_mul_log_div p q hne
  have hkl := sum_mul_log_div_nonneg hp0 hq0 hsum hpq
  exact ⟨hdec, by linarith⟩

/-- **Strict properness of the logarithmic loss.** Under `0 ≤ p`, `0 ≤ q`, `∑ j, q j ≤ ∑ j, p j`,
and `0 < p j → 0 < q j`, the expected logarithmic loss equals the Shannon entropy if and only if
`q = p`. -/
theorem crossEntropy_eq_entropy_iff {p q : ι → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hq0 : ∀ j, 0 ≤ q j)
    (hsum : ∑ j, q j ≤ ∑ j, p j) (hpq : ∀ j, 0 < p j → 0 < q j) :
    -∑ j, p j * Real.log (q j) = -∑ j, p j * Real.log (p j) ↔ q = p := by
  have hdec := (crossEntropy_eq_entropy_add_relEntropy p q hp0 hq0 hsum hpq).1
  rw [hdec, add_eq_left]
  exact sum_mul_log_div_eq_zero_iff hp0 hq0 hsum hpq

/-- A distinct report `q ≠ p` with `0 ≤ q`, `∑ j, q j ≤ ∑ j, p j`, and `0 < p j → 0 < q j`
incurs strictly larger expected logarithmic loss than `p`. -/
theorem entropy_lt_crossEntropy_of_ne {p q : ι → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hq0 : ∀ j, 0 ≤ q j)
    (hsum : ∑ j, q j ≤ ∑ j, p j) (hpq : ∀ j, 0 < p j → 0 < q j) (hne : q ≠ p) :
    -∑ j, p j * Real.log (p j) < -∑ j, p j * Real.log (q j) := by
  have hle := (crossEntropy_eq_entropy_add_relEntropy p q hp0 hq0 hsum hpq).2
  exact lt_of_le_of_ne hle
    (mt (crossEntropy_eq_entropy_iff hp0 hq0 hsum hpq).1 hne ∘ Eq.symm)

/-- The real logarithmic loss is strictly proper on the open probability simplex
`{p ∈ simplex ι | ∀ j, 0 < p j}`. -/
theorem isStrictlyProperLossOn_logLoss :
    IsStrictlyProperLossOn (logLoss (ι := ι)) {p ∈ simplex ι | ∀ j, 0 < p j} := by
  rintro p ⟨hp, _⟩ q ⟨hq, hqpos⟩ hne
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
  rw [expectedLoss_logLoss, expectedLoss_logLoss]
  exact entropy_lt_crossEntropy_of_ne hp0 hq0 (by rw [hp1, hq1]) (fun j _ ↦ hqpos j) hne

/-- The real logarithmic loss is proper on the open probability simplex. -/
theorem isProperLossOn_logLoss :
    IsProperLossOn (logLoss (ι := ι)) {p ∈ simplex ι | ∀ j, 0 < p j} :=
  isStrictlyProperLossOn_logLoss.isProperLossOn

/-- **Strict concavity of Shannon entropy.** The function `p ↦ -∑ j, p j * Real.log (p j)` is
strictly concave on the nonnegative orthant `Set.Ici 0`. -/
theorem strictConcaveOn_shannonEntropy :
    StrictConcaveOn ℝ (Set.Ici 0) fun p : ι → ℝ ↦ -∑ j, p j * Real.log (p j) := by
  have hfun : (fun p : ι → ℝ ↦ -∑ j, p j * Real.log (p j)) =
      fun p ↦ ∑ j, Real.negMulLog (p j) := by
    funext p
    simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  rw [hfun]
  refine ⟨convex_Ici 0, fun p₁ hp₁ p₂ hp₂ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hne
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · simpa only [smul_eq_mul] using
      Real.concaveOn_negMulLog.2 (hp₁ j) (hp₂ j) ha.le hb.le hab
  · simpa only [smul_eq_mul] using
      Real.strictConcaveOn_negMulLog.2 (hp₁ j₀) (hp₂ j₀) hj₀ ha hb hab

/-- The Shannon entropy `p ↦ -∑ j, p j * Real.log (p j)` is strictly concave on the entire closed
probability simplex `simplex ι`. -/
theorem strictConcaveOn_shannonEntropy_simplex :
    StrictConcaveOn ℝ (simplex ι) fun p ↦ -∑ j, p j * Real.log (p j) :=
  strictConcaveOn_shannonEntropy.subset (fun _ hp ↦ (mem_simplex_iff.1 hp).1) (convex_simplex ι)

/-- **Random-variable cross-entropy decomposition.** For a probability measure `P`, a finite-valued
label `Y` with measurable fibres, and nonnegative report `q` with `∑ j, q j ≤ 1` and positive
weight on every label of positive probability, the expected logarithmic loss of `q` decomposes as
the label entropy `labelEntropy P Y` plus the relative entropy, and is at least
`labelEntropy P Y`. -/
theorem integral_logLoss_eq_labelEntropy_add_relEntropy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ι}
    (hY : ∀ j, MeasurableSet (Y ⁻¹' {j})) {q : ι → ℝ} (hq0 : ∀ j, 0 ≤ q j)
    (hq1 : ∑ j, q j ≤ 1) (hpq : ∀ j, 0 < P.real (Y ⁻¹' {j}) → 0 < q j) :
    ∫ ω, logLoss q (Y ω) ∂P =
        labelEntropy P Y + ∑ j, P.real (Y ⁻¹' {j}) * Real.log (P.real (Y ⁻¹' {j}) / q j) ∧
      labelEntropy P Y ≤ ∫ ω, logLoss q (Y ω) ∂P := by
  have hp1 := sum_measureReal_preimage_singleton_eq_one (μ := P) hY
  have hent : labelEntropy P Y = -∑ j, P.real (Y ⁻¹' {j}) * Real.log (P.real (Y ⁻¹' {j})) := by
    simp only [labelEntropy_def, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  rw [integral_loss_eq_expectedLoss logLoss q hY, expectedLoss_logLoss, hent]
  exact crossEntropy_eq_entropy_add_relEntropy (fun j ↦ P.real (Y ⁻¹' {j})) q
    (fun _ ↦ measureReal_nonneg) hq0 (by rw [hp1]; exact hq1) hpq

end LogarithmicLoss

/-! ### Relative entropy via `InformationTheory.klDiv` and extended logarithmic loss -/

section ExtendedLogLoss

variable {ι : Type*} [Fintype ι]

private theorem sum_ofReal_mul_atomInformation_eq_ofReal {p q : ι → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hq1 : ∀ j, 0 < p j → q j ≤ 1) (hpq : ∀ j, 0 < p j → 0 < q j) :
    ∑ j, ENNReal.ofReal (p j) * atomInformation (ENNReal.ofReal (q j)) =
      ENNReal.ofReal (-∑ j, p j * Real.log (q j)) := by
  rw [← Finset.sum_neg_distrib, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases (hp0 j).eq_or_lt with hpj | hpj
    · simp [← hpj]
    · rw [atomInformation_ofReal_of_pos (hpq j hpj), ← ENNReal.ofReal_mul hpj.le, mul_neg]
  · intro j _
    rcases (hp0 j).eq_or_lt with hpj | hpj
    · simp [← hpj]
    · exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hpj.le
        (Real.log_nonpos (hpq j hpj).le (hq1 j hpj)))

section MeasureKL

variable [MeasurableSpace ι]

private theorem sum_ofReal_smul_dirac_univ {p : ι → ℝ} (hp0 : ∀ j, 0 ≤ p j) :
    (∑ k : ι, ENNReal.ofReal (p k) • Measure.dirac k) Set.univ = ENNReal.ofReal (∑ j, p j) := by
  rw [sum_apply, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hp0 j]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private theorem isFiniteMeasure_sum_ofReal_smul_dirac (p : ι → ℝ) :
    IsFiniteMeasure (∑ k : ι, ENNReal.ofReal (p k) • Measure.dirac k) :=
  ⟨by rw [sum_apply]; exact ENNReal.sum_lt_top.2 fun _ _ ↦ by simp⟩

variable [MeasurableSingletonClass ι]

private theorem sum_ofReal_smul_dirac_real_singleton {p : ι → ℝ} {j : ι} (hpj : 0 ≤ p j) :
    (∑ k : ι, ENNReal.ofReal (p k) • Measure.dirac k).real {j} = p j := by
  rw [measureReal_def, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton,
    ENNReal.toReal_ofReal hpj]

private theorem sum_ofReal_smul_dirac_ac_iff (p q : ι → ℝ) :
    (∑ k : ι, ENNReal.ofReal (p k) • Measure.dirac k) ≪
        (∑ k : ι, ENNReal.ofReal (q k) • Measure.dirac k) ↔
      ∀ j, 0 < p j → 0 < q j := by
  refine ⟨fun hac j hpj ↦ by_contra fun hqle ↦ ?_, fun hpq ↦
    absolutelyContinuous_of_forall_singleton_eq_zero fun j hqmeas ↦ ?_⟩
  · have hqmeas : (∑ k : ι, ENNReal.ofReal (q k) • Measure.dirac k) {j} = 0 := by
      rw [← Measure.sum_fintype, Measure.sum_smul_dirac_singleton, ENNReal.ofReal_eq_zero]
      exact not_lt.1 hqle
    have hpmeas := hac hqmeas
    rw [← Measure.sum_fintype, Measure.sum_smul_dirac_singleton, ENNReal.ofReal_eq_zero] at hpmeas
    linarith
  · rw [← Measure.sum_fintype, Measure.sum_smul_dirac_singleton, ENNReal.ofReal_eq_zero] at hqmeas
    rw [← Measure.sum_fintype, Measure.sum_smul_dirac_singleton, ENNReal.ofReal_eq_zero]
    exact not_lt.1 fun hpj ↦ (hpq j hpj).not_ge hqmeas

/-- For nonnegative vectors `p`, `q` of equal total mass with `0 < p j → 0 < q j`, Mathlib's
`InformationTheory.klDiv` of the corresponding weighted Dirac measures equals the finite relative
entropy sum. -/
theorem klDiv_sum_ofReal_smul_dirac {p q : ι → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hq0 : ∀ j, 0 ≤ q j)
    (hsum : ∑ j, p j = ∑ j, q j) (hpq : ∀ j, 0 < p j → 0 < q j) :
    klDiv (∑ k : ι, ENNReal.ofReal (p k) • Measure.dirac k)
        (∑ k : ι, ENNReal.ofReal (q k) • Measure.dirac k) =
      ENNReal.ofReal (∑ j, p j * Real.log (p j / q j)) := by
  have := isFiniteMeasure_sum_ofReal_smul_dirac p
  have := isFiniteMeasure_sum_ofReal_smul_dirac q
  have hac := (sum_ofReal_smul_dirac_ac_iff p q).2 hpq
  have hmass : (∑ k : ι, ENNReal.ofReal (p k) • Measure.dirac k) Set.univ =
      (∑ k : ι, ENNReal.ofReal (q k) • Measure.dirac k) Set.univ := by
    rw [sum_ofReal_smul_dirac_univ hp0, sum_ofReal_smul_dirac_univ hq0, hsum]
  rw [klDiv_eq_ofReal_sum_log_singleton hac, measureReal_def, measureReal_def, hmass,
    add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_ofReal_smul_dirac_real_singleton (hp0 j), sum_ofReal_smul_dirac_real_singleton (hq0 j)]

/-- **Extended cross-entropy decomposition over the entire simplex.** For any probability vectors
`p, q ∈ simplex ι` (with no support restriction), the expected extended logarithmic loss
`∑ j, ENNReal.ofReal (p j) * atomInformation (ENNReal.ofReal (q j))` equals the Shannon entropy of
`p` plus the Kullback–Leibler divergence of the corresponding discrete probability measures. Both
sides equal `⊤` when `q` puts zero probability on an outcome charged by `p`. -/
theorem ennCrossEntropy_eq_entropy_add_klDiv {p q : ι → ℝ}
    (hp : p ∈ simplex ι) (hq : q ∈ simplex ι) :
    ∑ j, ENNReal.ofReal (p j) * atomInformation (ENNReal.ofReal (q j)) =
      ENNReal.ofReal (-∑ j, p j * Real.log (p j)) +
        klDiv (∑ k : ι, ENNReal.ofReal (p k) • Measure.dirac k)
          (∑ k : ι, ENNReal.ofReal (q k) • Measure.dirac k) := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
  by_cases hpq : ∀ j, 0 < p j → 0 < q j
  · have hent0 : 0 ≤ -∑ j, p j * Real.log (p j) := by
      have h : -∑ j, p j * Real.log (p j) = ∑ j, Real.negMulLog (p j) := by
        simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
      rw [h]
      exact Finset.sum_nonneg fun j _ ↦ Real.negMulLog_nonneg (hp0 j)
        (hp1 ▸ Finset.single_le_sum (fun k _ ↦ hp0 k) (Finset.mem_univ j))
    have hkl0 := sum_mul_log_div_nonneg hp0 hq0 (by rw [hp1, hq1]) hpq
    rw [klDiv_sum_ofReal_smul_dirac hp0 hq0 (by rw [hp1, hq1]) hpq,
      ← ENNReal.ofReal_add hent0 hkl0,
      ← (crossEntropy_eq_entropy_add_relEntropy p q hp0 hq0 (by rw [hp1, hq1]) hpq).1]
    exact sum_ofReal_mul_atomInformation_eq_ofReal hp0
      (fun j _ ↦ hq1 ▸ Finset.single_le_sum (fun k _ ↦ hq0 k) (Finset.mem_univ j)) hpq
  · have hnotac : ¬ (∑ k : ι, ENNReal.ofReal (p k) • Measure.dirac k) ≪
        (∑ k : ι, ENNReal.ofReal (q k) • Measure.dirac k) :=
      mt (sum_ofReal_smul_dirac_ac_iff p q).1 hpq
    rw [klDiv_of_not_ac hnotac, add_top]
    push Not at hpq
    obtain ⟨j, hpj, hqj⟩ := hpq
    refine eq_top_iff.2 (le_trans ?_
      (Finset.single_le_sum
        (f := fun k ↦ ENNReal.ofReal (p k) * atomInformation (ENNReal.ofReal (q k)))
        (fun _ _ ↦ bot_le) (Finset.mem_univ j)))
    rw [atomInformation_ofReal_of_nonpos hqj, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpj).ne']

end MeasureKL

/-- The extended logarithmic loss is proper over the entire closed probability simplex. -/
theorem entropy_le_ennCrossEntropy {p q : ι → ℝ} (hp : p ∈ simplex ι) (hq : q ∈ simplex ι) :
    ENNReal.ofReal (-∑ j, p j * Real.log (p j)) ≤
      ∑ j, ENNReal.ofReal (p j) * atomInformation (ENNReal.ofReal (q j)) := by
  let : MeasurableSpace ι := ⊤
  rw [ennCrossEntropy_eq_entropy_add_klDiv hp hq]
  exact le_self_add

/-- **Strict properness of the extended logarithmic loss on the closed simplex.** For
`p, q ∈ simplex ι`, the expected extended logarithmic loss equals the Shannon entropy of `p` if
and only if `q = p`. -/
theorem ennCrossEntropy_eq_entropy_iff {p q : ι → ℝ} (hp : p ∈ simplex ι) (hq : q ∈ simplex ι) :
    ∑ j, ENNReal.ofReal (p j) * atomInformation (ENNReal.ofReal (q j)) =
      ENNReal.ofReal (-∑ j, p j * Real.log (p j)) ↔ q = p := by
  let : MeasurableSpace ι := ⊤
  obtain ⟨hp0, _⟩ := mem_simplex_iff.1 hp
  obtain ⟨hq0, _⟩ := mem_simplex_iff.1 hq
  rw [ennCrossEntropy_eq_entropy_add_klDiv hp hq]
  conv_lhs => rhs; rw [← add_zero (ENNReal.ofReal _)]
  rw [ENNReal.add_right_inj ENNReal.ofReal_ne_top]
  have := isFiniteMeasure_sum_ofReal_smul_dirac p
  have := isFiniteMeasure_sum_ofReal_smul_dirac q
  rw [klDiv_eq_zero_iff]
  refine ⟨fun heq ↦ funext fun j ↦ ?_, fun h ↦ by rw [h]⟩
  have h := congrArg (fun μ : Measure ι ↦ μ.real {j}) heq
  rw [sum_ofReal_smul_dirac_real_singleton (hp0 j),
    sum_ofReal_smul_dirac_real_singleton (hq0 j)] at h
  exact h.symm

end ExtendedLogLoss

/-! ### Brier loss and Brier score excess risk -/

section BrierLoss

variable {ι : Type*} [Fintype ι]

/-- The multiclass **Brier loss** `∑ k, (q k - 1{k = j})²` of a report `q` on outcome `j`. -/
def brierLoss [DecidableEq ι] (q : ι → ℝ) (j : ι) : ℝ :=
  ∑ k, (q k - if k = j then 1 else 0) ^ 2

/-- The defining formula of `brierLoss`. -/
theorem brierLoss_def [DecidableEq ι] (q : ι → ℝ) (j : ι) :
    brierLoss q j = ∑ k, (q k - if k = j then 1 else 0) ^ 2 := (rfl)

/-- The Brier loss is nonnegative. -/
theorem brierLoss_nonneg [DecidableEq ι] (q : ι → ℝ) (j : ι) : 0 ≤ brierLoss q j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Expanding the square in `brierLoss q j` gives `(∑ k, q k ^ 2) - 2 * q j + 1`. -/
theorem brierLoss_eq_sum_sq_sub [DecidableEq ι] (q : ι → ℝ) (j : ι) :
    brierLoss q j = (∑ k, q k ^ 2) - 2 * q j + 1 := by
  have hterm (k : ι) :
      (q k - if k = j then 1 else 0) ^ 2 =
        q k ^ 2 - (if k = j then 2 * q k else 0) + if k = j then 1 else 0 := by
    split_ifs <;> ring
  simp only [brierLoss_def, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- For `∑ j, p j = 1` and any `q : ι → ℝ`, expected Brier loss is
`(∑ k, q k ^ 2) - 2 * (∑ k, p k * q k) + 1`. -/
theorem expectedLoss_brierLoss [DecidableEq ι] {p : ι → ℝ} (q : ι → ℝ) (hp : ∑ j, p j = 1) :
    expectedLoss brierLoss p q = (∑ k, q k ^ 2) - 2 * (∑ k, p k * q k) + 1 := by
  simp only [expectedLoss_def, brierLoss_eq_sum_sq_sub, mul_add, mul_sub, mul_one,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
  rw [Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Bayes risk of the Brier loss (Gini index).** For `∑ j, p j = 1`, the expected Brier loss of
reporting `p` is `1 - ∑ k, p k ^ 2`. -/
theorem expectedLoss_brierLoss_self [DecidableEq ι] {p : ι → ℝ} (hp : ∑ j, p j = 1) :
    expectedLoss brierLoss p p = 1 - ∑ k, p k ^ 2 := by
  rw [expectedLoss_brierLoss p hp,
    Finset.sum_congr rfl fun k _ ↦ (sq (p k)).symm]
  ring

/-- **The Brier loss is proper.** For any vector `p` summing to `1` and any report `q : ι → ℝ`,
the excess expected Brier loss over reporting `p` equals `∑ k, (q k - p k) ^ 2`
(Breiman, Friedman, Olshen, and Stone, Proposition 4.19). -/
theorem brierScore_sub_eq [DecidableEq ι] (p q : ι → ℝ) (hp : ∑ j, p j = 1) :
    (∑ j, p j * ∑ k, (q k - if k = j then 1 else 0) ^ 2) -
        ∑ j, p j * ∑ k, (p k - if k = j then 1 else 0) ^ 2 =
      ∑ k, (q k - p k) ^ 2 := by
  change expectedLoss brierLoss p q - expectedLoss brierLoss p p = ∑ k, (q k - p k) ^ 2
  rw [expectedLoss_brierLoss q hp, expectedLoss_brierLoss_self hp]
  have hrhs : ∑ k, (q k - p k) ^ 2 =
      (∑ k, q k ^ 2) - 2 * (∑ k, p k * q k) + ∑ k, p k ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrhs]
  ring

/-- Expected Brier loss decomposes into the Bayes risk plus the squared Euclidean error. -/
theorem expectedLoss_brierLoss_eq_add_sum_sq [DecidableEq ι] {p : ι → ℝ} (q : ι → ℝ)
    (hp : ∑ j, p j = 1) :
    expectedLoss brierLoss p q = expectedLoss brierLoss p p + ∑ k, (q k - p k) ^ 2 := by
  have h := brierScore_sub_eq p q hp
  change expectedLoss brierLoss p q - expectedLoss brierLoss p p = _ at h; linarith

/-- Reporting the true probabilities minimizes the expected Brier loss over all real reports. -/
theorem expectedLoss_brierLoss_self_le [DecidableEq ι] {p : ι → ℝ} (q : ι → ℝ)
    (hp : ∑ j, p j = 1) : expectedLoss brierLoss p p ≤ expectedLoss brierLoss p q := by
  rw [expectedLoss_brierLoss_eq_add_sum_sq q hp]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Strict properness of the Brier loss.** For `∑ j, p j = 1` and any real report `q`, the
expected Brier loss equals the Bayes risk if and only if `q = p`. -/
theorem expectedLoss_brierLoss_eq_self_iff [DecidableEq ι] {p : ι → ℝ} (q : ι → ℝ)
    (hp : ∑ j, p j = 1) : expectedLoss brierLoss p q = expectedLoss brierLoss p p ↔ q = p := by
  rw [expectedLoss_brierLoss_eq_add_sum_sq q hp, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun k ↦ sub_eq_zero.1 (sq_eq_zero_iff.1 (h k (Finset.mem_univ k))),
    fun h k _ ↦ by simp [h]⟩

/-- The Brier loss is strictly proper on the affine hyperplane `{p : ι → ℝ | ∑ j, p j = 1}`. -/
theorem isStrictlyProperLossOn_brierLoss [DecidableEq ι] :
    IsStrictlyProperLossOn (brierLoss (ι := ι)) {p | ∑ j, p j = 1} := fun _ hp q _ hne ↦
  lt_of_le_of_ne (expectedLoss_brierLoss_self_le q hp)
    (mt (expectedLoss_brierLoss_eq_self_iff q hp).1 hne ∘ Eq.symm)

/-- The Brier loss is strictly proper on the probability simplex `simplex ι`. -/
theorem isStrictlyProperLossOn_brierLoss_simplex [DecidableEq ι] :
    IsStrictlyProperLossOn (brierLoss (ι := ι)) (simplex ι) :=
  isStrictlyProperLossOn_brierLoss.mono fun _ hp ↦ (mem_simplex_iff.1 hp).2

/-- The Gini impurity `p ↦ 1 - ∑ k, p k ^ 2` is strictly concave on all of `ι → ℝ`. -/
theorem strictConcaveOn_one_sub_sum_sq :
    StrictConcaveOn ℝ Set.univ fun p : ι → ℝ ↦ 1 - ∑ k, p k ^ 2 := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hne
  have hsq (x y : ℝ) :
      a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x - y) ^ 2 := by ring
  have hlt : ∑ k, (a * p₁ k + b * p₂ k) ^ 2 < ∑ k, (a * p₁ k ^ 2 + b * p₂ k ^ 2) := by
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · linarith [hsq (p₁ k) (p₂ k),
        mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (p₁ k - p₂ k))]
    · linarith [hsq (p₁ k₀) (p₂ k₀),
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hk₀))]
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    at hlt ⊢
  linarith

/-- The Gini impurity `p ↦ 1 - ∑ k, p k ^ 2` is strictly concave on `simplex ι`. -/
theorem strictConcaveOn_one_sub_sum_sq_simplex :
    StrictConcaveOn ℝ (simplex ι) fun p ↦ 1 - ∑ k, p k ^ 2 :=
  strictConcaveOn_one_sub_sum_sq.subset (Set.subset_univ _) (convex_simplex ι)

/-- **Random-variable Brier score decomposition (mean-squared-error form).** For a probability
measure `P` and a finite-valued label `Y` with measurable fibres, the excess expected Brier loss
of reporting `q` over the true class probabilities `p j = P.real (Y ⁻¹' {j})` equals
`∑ k, (q k - p k) ^ 2` (Breiman, Friedman, Olshen, and Stone, Proposition 4.19). -/
theorem integral_brierLoss_sub_eq [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ι}
    (hY : ∀ j, MeasurableSet (Y ⁻¹' {j})) (q : ι → ℝ) :
    (∫ ω, brierLoss q (Y ω) ∂P) - (∫ ω, brierLoss (fun j ↦ P.real (Y ⁻¹' {j})) (Y ω) ∂P) =
      ∑ k, (q k - P.real (Y ⁻¹' {k})) ^ 2 := by
  rw [integral_loss_eq_expectedLoss brierLoss q hY, integral_loss_eq_expectedLoss brierLoss _ hY]
  exact brierScore_sub_eq (fun j ↦ P.real (Y ⁻¹' {j})) q
    (sum_measureReal_preimage_singleton_eq_one hY)

end BrierLoss

/-- In binary classification (`ι = Bool`), the two-class Brier score of reporting probability `r`
for `true` and `1 - r` for `false` is twice the scalar squared error `η (1 - r)² + (1 - η) r²`. -/
theorem expectedLoss_brierLoss_bool (η r : ℝ) :
    expectedLoss brierLoss (fun b : Bool ↦ if b then η else 1 - η)
        (fun b : Bool ↦ if b then r else 1 - r) =
      2 * (η * (1 - r) ^ 2 + (1 - η) * r ^ 2) := by
  simp only [expectedLoss_def, brierLoss_def, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false]; ring

/-- Binary Brier excess-risk identity: the excess expected squared error of a probability report
`r` over the true probability `η` is `(r - η)²`, with Bayes risk `η (1 - η)`. -/
theorem binary_brierScore_sub_eq (η r : ℝ) :
    (η * (1 - r) ^ 2 + (1 - η) * r ^ 2) - (η * (1 - η) ^ 2 + (1 - η) * η ^ 2) =
      (r - η) ^ 2 := by ring

/-! ### Checks and sharpness counterexamples -/

section Checks

/- Concrete 3-class check: `p = (0.5, 0.3, 0.2)`, `q = (0.2, 0.5, 0.3)` (Brier Bayes risk `0.62`,
Brier excess `0.14`, strict cross-entropy inequality). -/
example :
    let p : Fin 3 → ℝ := ![1 / 2, 3 / 10, 1 / 5]
    let q : Fin 3 → ℝ := ![1 / 5, 1 / 2, 3 / 10]
    (-∑ j, p j * Real.log (q j) =
        -∑ j, p j * Real.log (p j) + ∑ j, p j * Real.log (p j / q j)) ∧
      (-∑ j, p j * Real.log (p j) < -∑ j, p j * Real.log (q j)) ∧
      expectedLoss brierLoss p p = 31 / 50 ∧
      ((∑ j, p j * ∑ k, (q k - if k = j then 1 else 0) ^ 2) -
        ∑ j, p j * ∑ k, (p k - if k = j then 1 else 0) ^ 2 = 7 / 50) := by
  intro p q
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ by fin_cases j <;> norm_num [p]
  have hq0 : ∀ j, 0 ≤ q j := fun j ↦ by fin_cases j <;> norm_num [q]
  have hp1 : ∑ j, p j = 1 := by simp [p, Fin.sum_univ_three]; norm_num
  have hq1 : ∑ j, q j = 1 := by simp [q, Fin.sum_univ_three]; norm_num
  have hpq : ∀ j, 0 < p j → 0 < q j := fun j _ ↦ by fin_cases j <;> norm_num [q]
  have hne : q ≠ p := fun h ↦ by have h0 := congrFun h 0; norm_num [p, q] at h0
  refine ⟨(crossEntropy_eq_entropy_add_relEntropy p q hp0 hq0 (by rw [hp1, hq1]) hpq).1,
    entropy_lt_crossEntropy_of_ne hp0 hq0 (by rw [hp1, hq1]) hpq hne, ?_, ?_⟩
  · rw [expectedLoss_brierLoss_self hp1]; simp [p, Fin.sum_univ_three]; norm_num
  · rw [brierScore_sub_eq p q hp1]; simp [p, q, Fin.sum_univ_three]; norm_num

/- Sharpness of `hpq` in `crossEntropy_eq_entropy_add_relEntropy` (`p = (1/2, 1/2)`, `q = (1, 0)`):
the real cross-entropy falls below entropy while the extended log loss equals `⊤`. -/
example :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let q : Fin 2 → ℝ := ![1, 0]
    p ∈ simplex (Fin 2) ∧ q ∈ simplex (Fin 2) ∧
      -∑ j, p j * Real.log (q j) < -∑ j, p j * Real.log (p j) ∧
      ∑ j, ENNReal.ofReal (p j) * atomInformation (ENNReal.ofReal (q j)) = ⊤ := by
  intro p q
  have hp : p ∈ simplex (Fin 2) := mem_simplex_iff.2
    ⟨fun j ↦ by fin_cases j <;> norm_num [p], by simp [p, Fin.sum_univ_two]; norm_num⟩
  have hq : q ∈ simplex (Fin 2) := mem_simplex_iff.2
    ⟨fun j ↦ by fin_cases j <;> norm_num [q], by simp [q, Fin.sum_univ_two]⟩
  refine ⟨hp, hq, ?_, ?_⟩
  · have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [p, q, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_one,
      Real.log_zero, mul_zero, add_zero, neg_zero, one_div, Real.log_inv]
    linarith
  · rw [ennCrossEntropy_eq_entropy_add_klDiv hp hq]
    have hnotac : ¬ (∑ k : Fin 2, ENNReal.ofReal (p k) • Measure.dirac k) ≪
        (∑ k : Fin 2, ENNReal.ofReal (q k) • Measure.dirac k) := by
      rw [sum_ofReal_smul_dirac_ac_iff p q]
      intro h; have h1 := h 1 (by norm_num [p]); norm_num [q] at h1
    rw [klDiv_of_not_ac hnotac, add_top]

/- Sharpness of `hsum : ∑ j, q j ≤ ∑ j, p j` (`p = (1/2, 1/2)`, `q = (1, 1)`). -/
example :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let q : Fin 2 → ℝ := ![1, 1]
    (∀ j, 0 ≤ p j) ∧ (∀ j, 0 ≤ q j) ∧ (∀ j, 0 < p j → 0 < q j) ∧
      -∑ j, p j * Real.log (q j) < -∑ j, p j * Real.log (p j) := by
  intro p q
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [p], fun j ↦ by fin_cases j <;> norm_num [q],
    fun j _ ↦ by fin_cases j <;> norm_num [q], ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [p, q, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.log_one, mul_zero, add_zero, neg_zero, one_div, Real.log_inv]
  linarith

/- Sharpness of `hq0 : ∀ j, 0 ≤ q j` (`p = (1, 0)`, `q = (2, -1)`). -/
example :
    let p : Fin 2 → ℝ := ![1, 0]
    let q : Fin 2 → ℝ := ![2, -1]
    (∀ j, 0 ≤ p j) ∧ ∑ j, q j = ∑ j, p j ∧ (∀ j, 0 < p j → 0 < q j) ∧
      -∑ j, p j * Real.log (q j) < -∑ j, p j * Real.log (p j) := by
  intro p q
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [p], by simp [p, q, Fin.sum_univ_two]; norm_num,
    fun j hj ↦ by fin_cases j <;> simp [p, q] at hj ⊢, ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [p, q, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, zero_mul, add_zero, Real.log_one, neg_zero]
  linarith

/- Sharpness of `hp0 : ∀ j, 0 ≤ p j` (`p = (-1, 2)`, `q = (1/6, 5/6)`). -/
example :
    let p : Fin 2 → ℝ := ![-1, 2]
    let q : Fin 2 → ℝ := ![1 / 6, 5 / 6]
    (∀ j, 0 ≤ q j) ∧ ∑ j, q j = ∑ j, p j ∧ (∀ j, 0 < p j → 0 < q j) ∧
      -∑ j, p j * Real.log (q j) < -∑ j, p j * Real.log (p j) := by
  intro p q
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [q], by simp [p, q, Fin.sum_univ_two]; norm_num,
    fun j _ ↦ by fin_cases j <;> norm_num [q], ?_⟩
  have hlog : Real.log (6 / 25 : ℝ) < Real.log (1 / 4 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hlhs : -∑ j, p j * Real.log (q j) = Real.log (6 / 25 : ℝ) := by
    simp only [p, q, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : Real.log (6 / 25 : ℝ) = Real.log (1 / 6 : ℝ) - 2 * Real.log (5 / 6 : ℝ) := by
      rw [show (6 / 25 : ℝ) = (1 / 6 : ℝ) / ((5 / 6 : ℝ) ^ 2) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      push_cast; ring
    linarith
  have hrhs : -∑ j, p j * Real.log (p j) = Real.log (1 / 4 : ℝ) := by
    simp only [p, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.log_neg_eq_log, Real.log_one, mul_zero, zero_add]
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast; ring
  linarith

/- Sharpness of `hp : ∑ j, p j = 1` in `brierScore_sub_eq` (`p = (0, 0)`, `q = (1, 0)`). -/
example :
    let p : Fin 2 → ℝ := ![0, 0]
    let q : Fin 2 → ℝ := ![1, 0]
    (∑ j, p j * ∑ k, (q k - if k = j then 1 else 0) ^ 2) -
        ∑ j, p j * ∑ k, (p k - if k = j then 1 else 0) ^ 2 ≠
      ∑ k, (q k - p k) ^ 2 := by
  intro p q; simp [p, q, Fin.sum_univ_two]

/- Exercising `strictConcaveOn_bayesRisk` on the Brier loss and sharpness of
`IsStrictlyProperLossOn` (constant zero loss). -/
example :
    (StrictConcaveOn ℝ (simplex (Fin 2)) fun p ↦ expectedLoss brierLoss p p) ∧
    (let L : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ ↦ 0
    IsProperLossOn L (simplex (Fin 2)) ∧
      ¬ StrictConcaveOn ℝ (simplex (Fin 2)) fun p ↦ expectedLoss L p p) := by
  refine ⟨isStrictlyProperLossOn_brierLoss_simplex.strictConcaveOn_bayesRisk (convex_simplex _), ?_⟩
  intro L
  refine ⟨fun _ _ _ _ ↦ le_rfl, fun hsc ↦ ?_⟩
  let p₁ : Fin 2 → ℝ := ![1, 0]
  let p₂ : Fin 2 → ℝ := ![0, 1]
  have hp₁ : p₁ ∈ simplex (Fin 2) := mem_simplex_iff.2
    ⟨fun j ↦ by fin_cases j <;> norm_num [p₁], by simp [p₁, Fin.sum_univ_two]⟩
  have hp₂ : p₂ ∈ simplex (Fin 2) := mem_simplex_iff.2
    ⟨fun j ↦ by fin_cases j <;> norm_num [p₂], by simp [p₂, Fin.sum_univ_two]⟩
  have hne : p₁ ≠ p₂ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₁, p₂] at h0
  have hlt := hsc.2 hp₁ hp₂ hne (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp [L, expectedLoss_def] at hlt

end Checks

end TauCeti
