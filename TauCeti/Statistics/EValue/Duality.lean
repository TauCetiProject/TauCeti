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
Kullback–Leibler integral `∫ log (dP/dμ) dP`, for every measure `μ` in the effective null of `S`,
which is the set of the measures under which all e-variables for `S` have integral at most `1`. This
bounds the growth rate of the evidence against `S` by a divergence, and one measure `μ` for which
the bound is attained by an e-variable certifies that this e-variable is optimal.

For a null with one finite measure `μ`, the bound for `μ` itself is an equality. In particular the
greatest expected logarithm of an e-variable for a probability measure `Q` is the Kullback–Leibler
divergence from `P` to `Q`.

If `P` is finite with mass `c`, the same statements hold for the integral from `P` to `c • μ`, which
has the mass of `P` if `μ` is a probability measure.

The Kullback–Leibler integral `MeasureTheory.Measure.klIntegral` has no correction for the masses,
unlike `InformationTheory.klDiv`. The difference matters here, because the effective null contains
measures of mass less than `1`.

## Main statements

* `MeasureTheory.Measure.maxEVarUtility_log_le_klIntegral`: weak duality. The maximal expected
  logarithm is at most the Kullback–Leibler integral to each measure of the effective null. The
  version for a finite alternative is `MeasureTheory.Measure.maxEVarUtility_log_le_klIntegral_smul`.
* `MeasureTheory.Measure.maxEVarUtility_log_singleton`: for a null with one finite measure, the
  maximal expected logarithm is the Kullback–Leibler integral to this measure. The version for a
  finite alternative is `MeasureTheory.Measure.maxEVarUtility_log_singleton_eq_klIntegral_smul`.
* `MeasureTheory.Measure.maxEVarUtility_log_singleton_eq_klDiv`: for two probability measures, it is
  the Kullback–Leibler divergence.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/EValues/RIPr.lean` by Rémy Degenne, declarations
`maxUtility_le_klIntegral_of_mem_effectiveSet` and `maxUtility_singleton_eq_klDiv`. The statements
for finite alternatives are not in that file.
-/

public section

open InformationTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {P μ : Measure 𝓧} {S : Set (Measure 𝓧)}

/-! ### Weak duality -/

/-- **Weak duality** for a finite alternative `P`: the maximal expected logarithm of an e-variable
for `S` is at most the Kullback–Leibler integral from `P` to `P(𝓧) • μ`, for every measure `μ` of
the effective null of `S`. -/
theorem maxEVarUtility_log_le_klIntegral_smul [IsFiniteMeasure P] (hμ : μ ∈ effectiveSet S) :
    maxEVarUtility P S .log ≤ klIntegral P (P univ • μ) := by
  refine maxEVarUtility_le_iff.2 fun X hX ↦ ?_
  simp only [EVarUtility.log_apply]
  refine erealIntegral_log_le_klIntegral hX.measurable.aemeasurable ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  exact mul_le_of_le_one_right' (mem_effectiveSet_iff.1 hμ X hX)

/-- **Weak duality.** For a probability measure `P`, the maximal expected logarithm of an e-variable
for `S` is at most the Kullback–Leibler integral from `P` to every measure of the effective null of
`S`. -/
theorem maxEVarUtility_log_le_klIntegral [IsProbabilityMeasure P] (hμ : μ ∈ effectiveSet S) :
    maxEVarUtility P S .log ≤ klIntegral P μ := by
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

/-- For a probability measure `P` and a finite measure `μ`, the maximal expected logarithm under `P`
of an e-variable for `{μ}` is the Kullback–Leibler integral from `P` to `μ`. -/
theorem maxEVarUtility_log_singleton (P μ : Measure 𝓧) [IsProbabilityMeasure P]
    [IsFiniteMeasure μ] : maxEVarUtility P {μ} .log = klIntegral P μ := by
  simpa using maxEVarUtility_log_singleton_eq_klIntegral_smul P μ

/-- **The growth rate against one law is the relative entropy.** For probability measures `P` and
`Q`, the maximal expected logarithm under `P` of an e-variable for `{Q}` is the Kullback–Leibler
divergence from `P` to `Q`. -/
theorem maxEVarUtility_log_singleton_eq_klDiv (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : maxEVarUtility P {Q} .log = klDiv P Q := by
  rw [maxEVarUtility_log_singleton, klIntegral_eq_klDiv (by simp)]

end MeasureTheory.Measure
