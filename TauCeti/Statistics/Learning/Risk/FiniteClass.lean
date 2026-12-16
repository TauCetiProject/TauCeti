/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Risk.Basic
public import TauCeti.Statistics.PACBayes.Risk
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Statistics.PACBayes.Hoeffding

/-!
# Uniform deviations over a finite class and hold-out selection

Let `ℓ : Θ → Z → ℝ` be a loss with values in `[0, 1]`, indexed by a finite class `Θ` of `N`
hypotheses, and let `S` be a sample of `n` independent points with law `P`. Hoeffding's inequality
and a union bound control the deviation of the empirical risk from the risk over the whole class:
some hypothesis has a deviation of at least `ε` with probability at most `2 N exp (-2 n ε²)`. At
confidence level `δ` and for `n ≠ 0`, all deviations are at most `√(log (2 N / δ) / (2 n))` outside
an event of probability at most `δ`.

On that event every hypothesis chosen by minimizing the empirical risk has a risk within
`√(2 log (2 N / δ) / n)` of the smallest risk in the class. This is the guarantee of *hold-out
selection*: the class consists of `N` candidates computed beforehand from a training sample, and
`S` is an independent hold-out sample. The selection rule is not assumed to be measurable; the
probability is then the outer probability of the failure event.

For the `0`–`1` loss these are statements on the empirical error `TauCeti.empiricalError` and the
misclassification probability `TauCeti.classificationError` of a finite family of classifiers.

## Main results

* `TauCeti.PACBayes.measureReal_exists_abs_empiricalRisk_sub_risk_ge_le`: the uniform deviation
  bound `2 N exp (-2 n ε²)`.
* `TauCeti.PACBayes.measureReal_exists_sqrt_lt_abs_empiricalRisk_sub_risk_le`: the uniform
  deviation bound at confidence level `δ`.
* `TauCeti.PACBayes.measureReal_exists_risk_add_sqrt_lt_risk_le`: minimization of the empirical
  risk over a finite class.
* `TauCeti.finiteClass_deviation`, `TauCeti.holdOut_selection`: the first and the third result for
  classifiers.

## References

* L. Devroye, L. Györfi, G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer,
  1996, Theorem 8.3, p. 127.
* The statement of the uniform deviation bound follows B. Braams, `lean-CKSD`
  (<https://github.com/bjbraams/lean-CKSD>), `CKSD/Learning/Generalization/Concentration.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti

namespace PACBayes

variable {Θ Z : Type*} [Fintype Θ] [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
  {ℓ : Θ → Z → ℝ} {n : ℕ}

/-- **Uniform deviation bound for a finite class.** For a loss with values in `[0, 1]` on a finite
class `Θ` and an independent sample of size `n`, the probability that the empirical risk of some
hypothesis deviates from its risk by at least `ε ≥ 0` is at most `2 |Θ| exp (-2 n ε²)`. -/
theorem measureReal_exists_abs_empiricalRisk_sub_risk_ge_le (hm : ∀ θ, AEMeasurable (ℓ θ) P)
    (hb : ∀ θ, ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ P).real {S | ∃ θ, ε ≤ |empiricalRisk ℓ S θ - risk P ℓ θ|} ≤
      2 * Fintype.card Θ * Real.exp (-(2 * n * ε ^ 2)) := by
  rw [ofPred_exists, mul_comm 2, mul_assoc]
  exact Measure.measureReal_iUnion_fintype_le_card_mul _ fun θ ↦
    measureReal_abs_empiricalRisk_sub_risk_ge_le (hm θ) (hb θ) hε

/-- **Uniform deviation bound for a finite class, at confidence level `δ`.** For a loss with values
in `[0, 1]` on a finite class `Θ` and an independent sample of size `n ≠ 0`, the empirical risk of
every hypothesis is within `√(log (2 |Θ| / δ) / (2 n))` of its risk, outside an event of
probability at most `δ`. -/
theorem measureReal_exists_sqrt_lt_abs_empiricalRisk_sub_risk_le (hn : n ≠ 0)
    (hm : ∀ θ, AEMeasurable (ℓ θ) P) (hb : ∀ θ, ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {S | ∃ θ,
      √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < |empiricalRisk ℓ S θ - risk P ℓ θ|} ≤ δ := by
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · simpa using hδ.le
  have h := measure_max_abs_gt_le Finset.univ_nonempty
    (fun θ _ ↦ hasSubgaussianMGF_empiricalRisk_sub_risk hn (hm θ) (hb θ)) (Real.log (2 / δ))
  have hlog : Real.log (2 * Fintype.card Θ / δ) =
      Real.log (Finset.univ : Finset Θ).card + Real.log (2 / δ) := by
    rw [Finset.card_univ, ← Real.log_mul (by simp) (by positivity)]
    congr 1
    ring
  have hδ' : 2 * Real.exp (-Real.log (2 / δ)) = δ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hlevel : 2 * ((4 * n : ℝ≥0)⁻¹ : ℝ≥0) *
      (Real.log (Finset.univ : Finset Θ).card + Real.log (2 / δ)) =
        Real.log (2 * Fintype.card Θ / δ) / (2 * n) := by
    rw [hlog]
    push_cast
    field_simp
    norm_num
  simpa only [hδ', hlevel, Finset.lt_sup'_iff, Finset.mem_univ, true_and] using h

/-- **Empirical risk minimization over a finite class.** For a loss with values in `[0, 1]` on a
finite class `Θ` and an independent sample `S` of size `n ≠ 0`, let `sel S` be a hypothesis of
smallest empirical risk. Outside an event of probability at most `δ`, the risk of `sel S` is at
most `√(2 log (2 |Θ| / δ) / n)` above the risk of every hypothesis. -/
theorem measureReal_exists_risk_add_sqrt_lt_risk_le (hn : n ≠ 0)
    (hm : ∀ θ, AEMeasurable (ℓ θ) P) (hb : ∀ θ, ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) {sel : (Fin n → Z) → Θ}
    (hsel : ∀ S θ, empiricalRisk ℓ S (sel S) ≤ empiricalRisk ℓ S θ) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {S | ∃ θ,
      risk P ℓ θ + √(2 * Real.log (2 * Fintype.card Θ / δ) / n) < risk P ℓ (sel S)} ≤ δ := by
  -- The margin is twice the uniform deviation at level `δ`.
  have hsqrt : √(2 * Real.log (2 * Fintype.card Θ / δ) / n) =
      2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) := by
    rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    congr 1
    field_simp
  refine (measureReal_mono ?_).trans
    (measureReal_exists_sqrt_lt_abs_empiricalRisk_sub_risk_le hn hm hb hδ)
  rintro S ⟨θ, hθ⟩
  by_contra hS
  simp only [mem_ofPred_eq, not_exists, not_lt] at hS
  have := le_add_two_mul_add_of_isApproxMin (risk P ℓ) (empiricalRisk ℓ S) (sel S) _ 0
    (fun θ ↦ by simpa using hsel S θ) hS θ
  rw [add_zero, ← hsqrt] at this
  exact this.not_gt hθ

end PACBayes

variable {X ι : Type*} {n : ℕ}

/-- The empirical error of a classifier is its empirical risk for the `0`–`1` loss. -/
theorem empiricalError_eq_empiricalRisk (φ : ι → X → Bool) (j : ι) (z : Fin n → X × Bool) :
    empiricalError (φ j) z =
      PACBayes.empiricalRisk (fun i w ↦ if φ i w.1 = w.2 then 0 else 1) z j := by
  rw [empiricalError_eq_empiricalMean, empiricalMean_def, PACBayes.empiricalRisk_def]

/-- The `0`–`1` loss has values in `[0, 1]`. -/
private theorem zeroOneLoss_mem_Icc (h : X → Bool) (w : X × Bool) :
    (if h w.1 = w.2 then (0 : ℝ) else 1) ∈ Icc 0 1 := by
  split_ifs <;> simp

variable [MeasurableSpace X]

/-- The error mass of a measurable classifier is its risk for the `0`–`1` loss. -/
theorem classificationError_eq_risk (P : Measure (X × Bool)) {φ : ι → X → Bool} {j : ι}
    (hφ : Measurable (φ j)) :
    classificationError P (φ j) =
      PACBayes.risk P (fun i w ↦ if φ i w.1 = w.2 then 0 else 1) j := by
  rw [classificationError_eq_integral P hφ, PACBayes.risk_def]

variable [Fintype ι]

/-- **Uniform deviation of the empirical errors of a finite class** (Devroye–Györfi–Lugosi,
Theorem 8.3): for finitely many measurable classifiers `φ j` and `n` independent samples, the
probability that the empirical error of some `φ j` deviates from its misclassification probability
by at least `ε ≥ 0` is at most `2 N exp (-2 n ε²)`, with `N` the number of classifiers. -/
theorem finiteClass_deviation (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (φ : ι → X → Bool) (hφ : ∀ j, Measurable (φ j)) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {z | ∃ j, ε ≤ |empiricalError (φ j) z - classificationError P (φ j)|} ≤
      2 * Fintype.card ι * Real.exp (-(2 * n * ε ^ 2)) := by
  simp only [empiricalError_eq_empiricalRisk φ, classificationError_eq_risk P (hφ _)]
  exact PACBayes.measureReal_exists_abs_empiricalRisk_sub_risk_ge_le
    (fun j ↦ (measurable_zeroOneLoss (hφ j)).aemeasurable)
    (fun j ↦ ae_of_all _ (zeroOneLoss_mem_Icc (φ j))) hε

/-- **Hold-out selection.** Let `φ j` be finitely many measurable classifiers, fixed in advance,
and let `φ (sel z)` be one of smallest empirical error on a hold-out sample `z` of size `n ≠ 0`.
With probability at least `1 - δ`, the misclassification probability of `φ (sel z)` is at most
`√(2 log (2 N / δ) / n)` above that of every `φ j`, with `N` the number of classifiers. -/
theorem holdOut_selection (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hn : n ≠ 0)
    (φ : ι → X → Bool) (hφ : ∀ j, Measurable (φ j)) (sel : (Fin n → X × Bool) → ι)
    (hsel : ∀ z j, empiricalError (φ (sel z)) z ≤ empiricalError (φ j) z) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ∃ j,
      classificationError P (φ j) + √(2 * Real.log (2 * Fintype.card ι / δ) / n) <
        classificationError P (φ (sel z))} ≤ δ := by
  simp only [classificationError_eq_risk P (hφ _)]
  exact PACBayes.measureReal_exists_risk_add_sqrt_lt_risk_le hn
    (fun j ↦ (measurable_zeroOneLoss (hφ j)).aemeasurable)
    (fun j ↦ ae_of_all _ (zeroOneLoss_mem_Icc (φ j)))
    (by simpa only [empiricalError_eq_empiricalRisk φ] using hsel) hδ

end TauCeti
