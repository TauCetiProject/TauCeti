/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Rémy Degenne
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Integral
public import TauCeti.Statistics.EValue.EffectiveNull
public import TauCeti.Statistics.EValue.Utility.Maximal

/-!
# Expected logarithms of e-variables and Kullback–Leibler divergences

Let `S` be a set of measures, the null hypothesis, and let `P` be a probability measure, the
alternative. The maximal expected logarithm of an e-variable for `S` under `P` is at most the
Kullback–Leibler integral `∫ log (dP/dμ) dP`, for every σ-finite measure `μ` in the effective null
of `S`, which is the set of the measures under which all e-variables for `S` have integral at most
`1`. This bounds the growth rate of the evidence against `S` by a divergence, and one measure `μ`
for which the bound is attained by an e-variable certifies that this e-variable is optimal. Nothing
is assumed about `S`. If its measures have mass at most `1`, so do those of the effective null,
which are then finite, and the bound is attained by some `μ`, by
`MeasureTheory.Measure.isLeast_klIntegral_maxEVarUtility_log`.

For a null with one finite measure `μ`, the bound for `μ` itself is an equality. In particular the
greatest expected logarithm of an e-variable for a probability measure `Q` is the Kullback–Leibler
divergence from `P` to `Q`.

If `P` is finite with mass `c`, the same statements hold for the integral from `P` to `c • μ`, which
has the mass of `P` if `μ` is a probability measure.

The Kullback–Leibler integral `MeasureTheory.Measure.klIntegral` has no correction for the masses,
unlike `InformationTheory.klDiv`. The difference matters here, because the effective null contains
measures of mass less than `1`. The conditional law `Q[|A]` as an alternative to the null `{Q}`
shows this. For σ-finite `Q`, the maximal expected logarithm is the least Kullback–Leibler integral
from `Q[|A]` to the effective null, attained at the restriction of `Q` to `A`. For arbitrary `Q`, it
is `-log Q(A)` if `0 < Q(A) < ∞`. If `0 < Q(A) < 1`, the divergence `klDiv` from `Q[|A]` to this
restriction is strictly smaller, so weak duality fails for `klDiv`.

## Main statements

* `MeasureTheory.Measure.maxEVarUtility_log_le_klIntegral`: weak duality. The maximal expected
  logarithm is at most the Kullback–Leibler integral to each σ-finite measure of the effective null.
  The version for a finite alternative is
  `MeasureTheory.Measure.maxEVarUtility_log_le_klIntegral_smul`.
* `MeasureTheory.Measure.maxEVarUtility_log_singleton`: for a null with one finite measure, the
  maximal expected logarithm is the Kullback–Leibler integral to this measure. The version for a
  finite alternative is `MeasureTheory.Measure.maxEVarUtility_log_singleton_eq_klIntegral_smul`.
* `MeasureTheory.Measure.maxEVarUtility_log_singleton_eq_klDiv`: for two probability measures, it is
  the Kullback–Leibler divergence.
* `MeasureTheory.Measure.maxEVarUtility_log_cond`, `MeasureTheory.Measure.isLeast_klIntegral_cond`:
  for the null `{Q}` and the alternative `Q[|A]`, the value `-log Q(A)`, if `0 < Q(A) < ∞`, and
  strong duality, if `Q` is σ-finite.
* `MeasureTheory.Measure.klDiv_cond_restrict_lt_maxEVarUtility`: weak duality fails for `klDiv` if
  `0 < Q(A) < 1`.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/EValues/RIPr.lean` by Rémy Degenne, declarations
`maxUtility_le_klIntegral_of_mem_effectiveSet` and `maxUtility_singleton_eq_klDiv`. The statements
for finite alternatives and for conditional laws are not in that file.
-/

public section

open InformationTheory Set TauCeti
open scoped ENNReal ProbabilityTheory

namespace MeasureTheory.Measure

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {P μ : Measure 𝓧} {S : Set (Measure 𝓧)}

/-! ### Weak duality -/

/-- **Weak duality** for a finite alternative `P`: the maximal expected logarithm of an e-variable
for `S` is at most the Kullback–Leibler integral from `P` to `P(𝓧) • μ`, for every σ-finite measure
`μ` of the effective null of `S`. -/
theorem maxEVarUtility_log_le_klIntegral_smul [IsFiniteMeasure P] [SigmaFinite μ]
    (hμ : μ ∈ effectiveSet S) : maxEVarUtility P S .log ≤ klIntegral P (P univ • μ) := by
  have : SigmaFinite (P univ • μ) := by
    rw [← ENNReal.coe_toNNReal (measure_ne_top P univ), ← ENNReal.smul_def]
    infer_instance
  refine maxEVarUtility_le_iff.2 fun X hX ↦ ?_
  simp only [EVarUtility.log_apply]
  refine erealIntegral_log_le_klIntegral hX.measurable.aemeasurable ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  exact mul_le_of_le_one_right' (mem_effectiveSet_iff.1 hμ X hX)

/-- **Weak duality.** For a probability measure `P`, or the zero measure, the maximal expected
logarithm of an e-variable for `S` is at most the Kullback–Leibler integral from `P` to every
σ-finite measure of the effective null of `S`. -/
theorem maxEVarUtility_log_le_klIntegral [IsZeroOrProbabilityMeasure P] [SigmaFinite μ]
    (hμ : μ ∈ effectiveSet S) : maxEVarUtility P S .log ≤ klIntegral P μ := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simp
  simpa using maxEVarUtility_log_le_klIntegral_smul (P := P) hμ

/-! ### A null with one measure -/

/-- For finite measures `P` and `μ`, the maximal expected logarithm under `P` of an e-variable for
`{μ}` is the Kullback–Leibler integral from `P` to `P(𝓧) • μ`. -/
theorem maxEVarUtility_log_singleton_eq_klIntegral_smul (P μ : Measure 𝓧) [IsFiniteMeasure P]
    [IsFiniteMeasure μ] : maxEVarUtility P {μ} .log = klIntegral P (P univ • μ) := by
  refine (maxEVarUtility_log_le_klIntegral_smul (subset_effectiveSet rfl)).antisymm ?_
  rcases eq_zero_or_neZero P with rfl | _
  · simp
  have := μ.smul_finite (measure_ne_top P univ)
  obtain ⟨X, hX, hX_le, h_eq⟩ := exists_erealIntegral_log_eq_klIntegral P (P univ • μ)
  have hX_evar : IsEVar X {μ} := by
    rw [lintegral_smul_measure, smul_eq_mul] at hX_le
    exact isEVar_singleton_iff.2 ⟨hX, (ENNReal.mul_le_mul_iff_right (NeZero.ne _)
      (measure_ne_top P univ)).1 (hX_le.trans_eq (mul_one _).symm)⟩
  simpa [← h_eq] using hX_evar.erealIntegral_le_maxEVarUtility P .log

/-- For a probability measure `P`, or the zero measure, and a finite measure `μ`, the maximal
expected logarithm under `P` of an e-variable for `{μ}` is the Kullback–Leibler integral from `P` to
`μ`. -/
theorem maxEVarUtility_log_singleton (P μ : Measure 𝓧) [IsZeroOrProbabilityMeasure P]
    [IsFiniteMeasure μ] : maxEVarUtility P {μ} .log = klIntegral P μ := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simp
  simpa using maxEVarUtility_log_singleton_eq_klIntegral_smul P μ

/-- **The growth rate against one law is the relative entropy.** For probability measures `P` and
`Q`, the maximal expected logarithm under `P` of an e-variable for `{Q}` is the Kullback–Leibler
divergence from `P` to `Q`. For `Q = 0`, both are infinite. -/
theorem maxEVarUtility_log_singleton_eq_klDiv (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsZeroOrProbabilityMeasure Q] : maxEVarUtility P {Q} .log = klDiv P Q := by
  rw [maxEVarUtility_log_singleton]
  rcases eq_zero_or_isProbabilityMeasure Q with rfl | _
  · simp
  exact klIntegral_eq_klDiv (by simp)

/-! ### A conditional law -/

/-- For the null `{Q}` and the conditional law of an event `A` with `0 < Q(A) < ∞`, the maximal
expected logarithm of an e-variable is `-log Q(A)`. It is attained by the e-variable `1 / Q(A)` on
the measurable hull `toMeasurable Q A` and `0` elsewhere. -/
theorem maxEVarUtility_log_cond (Q : Measure 𝓧) {A : Set 𝓧} (hA : Q A ≠ 0) (hA_top : Q A ≠ ∞) :
    Q[|A].maxEVarUtility {Q} .log = -ENNReal.log (Q A) := by
  have := isFiniteMeasure_restrict.2 hA_top
  refine ((maxEVarUtility_log_le_klIntegral
    (restrict_mem_effectiveSet (subset_effectiveSet rfl) A)).trans_eq
      (Q.klIntegral_cond_restrict hA hA_top)).antisymm ?_
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hA hA_top
  have hB := measurableSet_toMeasurable Q A
  have hX : IsEVar ((toMeasurable Q A).indicator fun _ ↦ (Q A)⁻¹) {Q} := by
    refine isEVar_singleton_iff.2 ⟨measurable_const.indicator hB, ?_⟩
    rw [lintegral_indicator_const hB, measure_toMeasurable, ENNReal.inv_mul_cancel hA hA_top]
  refine le_of_eq_of_le ?_ (hX.erealIntegral_le_maxEVarUtility Q[|A] .log)
  have h_ae : ∀ᵐ x ∂Q[|A], x ∈ toMeasurable Q A := by
    rw [← ProbabilityTheory.cond_toMeasurable_eq]
    exact ProbabilityTheory.ae_cond_mem hB
  rw [erealIntegral_congr_ae (g := fun _ ↦ -ENNReal.log (Q A))]
  · simp
  · filter_upwards [h_ae] with x hx
    simp [hx, ENNReal.log_inv]

/-- Strong duality for the null `{Q}`, with `Q` σ-finite, and the conditional law of an event `A`:
the least Kullback–Leibler integral to the effective null is the maximal expected logarithm. It is
attained at the restriction of `Q` to `A`, which has mass `Q(A)`. If `Q(A)` is `0` or `∞`, then
`Q[|A]` is the zero measure and both sides are `0`. -/
theorem isLeast_klIntegral_cond (Q : Measure 𝓧) [SigmaFinite Q] (A : Set 𝓧) :
    IsLeast (Q[|A].klIntegral '' effectiveSet {Q}) (Q[|A].maxEVarUtility {Q} .log) := by
  refine ⟨⟨_, restrict_mem_effectiveSet (subset_effectiveSet rfl) A, ?_⟩,
    forall_mem_image.2 fun μ hμ ↦ ?_⟩
  swap
  · have : SigmaFinite μ := sigmaFinite_of_le Q (by simpa using hμ)
    exact maxEVarUtility_log_le_klIntegral hμ
  by_cases h : Q[|A] = 0
  · simp [h]
  obtain ⟨hA_top, hA⟩ : Q A ≠ ∞ ∧ Q A ≠ 0 := by simpa [ProbabilityTheory.cond_eq_zero] using h
  rw [Q.klIntegral_cond_restrict hA hA_top, Q.maxEVarUtility_log_cond hA hA_top]

/-- Weak duality fails for Mathlib's `klDiv`: if `0 < Q(A) < 1`, the divergence from the conditional
law of `A` to the restriction of `Q` to `A`, which is in the effective null of `{Q}`, is strictly
smaller than the maximal expected logarithm. -/
theorem klDiv_cond_restrict_lt_maxEVarUtility (Q : Measure 𝓧) {A : Set 𝓧} (hA : Q A ≠ 0)
    (hA_lt : Q A < 1) :
    (klDiv Q[|A] (Q.restrict A) : EReal) < Q[|A].maxEVarUtility {Q} .log := by
  rw [Q.maxEVarUtility_log_cond hA hA_lt.ne_top, ← Q.klIntegral_cond_restrict hA hA_lt.ne_top]
  exact Q.klDiv_cond_restrict_lt_klIntegral hA hA_lt

end MeasureTheory.Measure
