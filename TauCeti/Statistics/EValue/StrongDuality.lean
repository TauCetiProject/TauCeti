/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Integral
public import TauCeti.Statistics.EValue.EffectiveNull
public import TauCeti.Statistics.EValue.Utility.Maximal
import TauCeti.InformationTheory.KullbackLeibler.StrongDuality

/-!
# Strong duality for expected logarithms of e-variables

Let `S` be a set of measures of mass at most `1`, the null hypothesis, and let `P` be a probability
measure, the alternative. The supremum of the expected logarithms under `P` of the e-variables for
`S` is the minimum of the Kullback–Leibler integral `∫ log (dP/dμ) dP` over the measures `μ` in the
effective null of `S`. The minimum is attained by some `μ`; nothing is said here about an e-variable
which attains the supremum. So the supremum of the growth rates of the evidence against `S` is the
divergence from `P` to the effective null, in the sense of the integral without correction for the
masses. Nothing else is assumed about `S`: no common reference measure, convexity or compactness is
required. Both values may be infinite. The equality is also true for `P = 0`, where both values are
`0`.

The effective null cannot be replaced with `S`, and the Kullback–Leibler integral cannot be replaced
with Mathlib's `klDiv`, which is strictly smaller if it is finite and `μ` has mass smaller than
`1`.

If the alternative `P` is only finite, the same holds with `klIntegral P (P(𝓧) • μ)`.

Two consequences do not mention the optimal measure. For a finite measure `P`, the supremum of the
expected logarithms is infinite if and only if `P` has infinite divergence to all the measures of
the effective null. For a probability measure `P`, or `P = 0`, no e-variable has a positive expected
logarithm if and only if `P` is itself in the effective null.

## Main results

* `MeasureTheory.Measure.isLeast_klIntegral_maxEVarUtility_log`,
  `MeasureTheory.Measure.maxEVarUtility_log_eq_iInf_klIntegral_effectiveSet`: strong duality, for a
  measure `P` which is a probability measure or `0`.
* `MeasureTheory.Measure.isLeast_klIntegral_smul_maxEVarUtility_log`,
  `MeasureTheory.Measure.maxEVarUtility_log_eq_iInf_klIntegral_smul`: the same for a finite measure.
* `MeasureTheory.Measure.maxEVarUtility_log_eq_top_iff`,
  `MeasureTheory.Measure.maxEVarUtility_log_eq_zero_iff`: when the supremum of the expected
  logarithms is infinite, for finite `P`, and when it is `0`, for a probability measure `P` or
  `P = 0`.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043, Theorems 3.6 and 3.13.
-/

public section

open InformationTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {P : Measure 𝓧} {S : Set (Measure 𝓧)}

/-- **Strong duality** for a finite alternative `P`. For a null `S` of measures of mass at most `1`,
the supremum of the expected logarithms under `P` of the e-variables for `S` is the least value of
`klIntegral P (P(𝓧) • μ)` over the measures `μ` in the effective null of `S`. The least value is
attained; the supremum need not be. -/
theorem isLeast_klIntegral_smul_maxEVarUtility_log (P : Measure 𝓧) [IsFiniteMeasure P]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) :
    IsLeast ((fun μ ↦ P.klIntegral (P univ • μ)) '' effectiveSet S) (maxEVarUtility P S .log) := by
  have h := (convex_isEVar S).isLeast_klIntegral_iSup_erealIntegral_log (P := P)
    (fun Y hY ↦ hY.measurable.aemeasurable) (isEVar_one_iff.2 hS)
  have hV : maxEVarUtility P S .log =
      ⨆ Y ∈ {X | IsEVar X S}, erealIntegral P fun x ↦ ENNReal.log (Y x) := by
    simp [maxEVarUtility_def]
  rw [← hV] at h
  refine ⟨?_, forall_mem_image.2 fun μ hμ ↦ h.2 (mem_image_of_mem _ fun Y hY ↦ ?_)⟩
  · obtain ⟨μ, hμ, hμ_eq⟩ := h.1
    refine ⟨(P univ)⁻¹ • μ, mem_effectiveSet_iff.2 fun Y hY ↦ ?_, ?_⟩
    · rw [lintegral_smul_measure, smul_eq_mul]
      exact (by gcongr; exact hμ Y hY : _ ≤ (P univ)⁻¹ * P univ).trans (ENNReal.inv_mul_le_one _)
    · rcases eq_or_ne P 0 with rfl | hP
      · simpa using hμ_eq
      · simpa only [smul_smul, ENNReal.mul_inv_cancel (measure_univ_ne_zero.2 hP)
          (measure_ne_top P univ), one_smul] using hμ_eq
  · rw [lintegral_smul_measure, smul_eq_mul]
    exact mul_le_of_le_one_right' (mem_effectiveSet_iff.1 hμ Y hY)

/-- **Strong duality.** For a null `S` of measures of mass at most `1` and a measure `P` which is a
probability measure or `0`, the supremum of the expected logarithms under `P` of the e-variables for
`S` is the least value of `klIntegral P` on the effective null of `S`. The least value is attained,
also if it is infinite; the supremum need not be. -/
theorem isLeast_klIntegral_maxEVarUtility_log (P : Measure 𝓧) [IsZeroOrProbabilityMeasure P]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) :
    IsLeast (P.klIntegral '' effectiveSet S) (maxEVarUtility P S .log) := by
  have h := isLeast_klIntegral_smul_maxEVarUtility_log P hS
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simpa only [klIntegral_zero_left] using h
  · simpa using h

/-- **Strong duality** for a finite alternative `P`, as an equality between a supremum over
e-variables, which is `maxEVarUtility P S .log`, and an infimum over the effective null. The infimum
is attained: see `MeasureTheory.Measure.isLeast_klIntegral_smul_maxEVarUtility_log`. -/
theorem maxEVarUtility_log_eq_iInf_klIntegral_smul (P : Measure 𝓧) [IsFiniteMeasure P]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) :
    maxEVarUtility P S .log = ⨅ μ ∈ effectiveSet S, P.klIntegral (P univ • μ) := by
  rw [← sInf_image]
  exact (isLeast_klIntegral_smul_maxEVarUtility_log P hS).isGLB.sInf_eq.symm

/-- **Strong duality.** For a null `S` of measures of mass at most `1` and a measure `P` which is a
probability measure or `0`, the supremum of the expected logarithms under `P` of the e-variables for
`S` is the infimum of `klIntegral P` over the effective null of `S`. The infimum is attained: see
`MeasureTheory.Measure.isLeast_klIntegral_maxEVarUtility_log`. -/
theorem maxEVarUtility_log_eq_iInf_klIntegral_effectiveSet (P : Measure 𝓧)
    [IsZeroOrProbabilityMeasure P] (hS : ∀ μ ∈ S, μ univ ≤ 1) :
    maxEVarUtility P S .log = ⨅ μ ∈ effectiveSet S, P.klIntegral μ := by
  rw [← sInf_image]
  exact (isLeast_klIntegral_maxEVarUtility_log P hS).isGLB.sInf_eq.symm

/-- For a finite measure `P`, the supremum of the expected logarithms under `P` of the e-variables
for `S` is infinite if and only if the Kullback–Leibler divergence from `P` to every measure of the
effective null of `S` is infinite. -/
theorem maxEVarUtility_log_eq_top_iff [IsFiniteMeasure P] (hS : ∀ μ ∈ S, μ univ ≤ 1) :
    maxEVarUtility P S .log = ⊤ ↔ ∀ μ ∈ effectiveSet S, klDiv P μ = ∞ := by
  rw [maxEVarUtility_log_eq_iInf_klIntegral_smul P hS]
  simp only [iInf_eq_top, klIntegral_eq_top_iff_klDiv_eq_top]
  refine forall₂_congr fun μ hμ ↦ ?_
  have : IsFiniteMeasure μ :=
    ⟨(measure_univ_le_one_of_mem_effectiveSet hS hμ).trans_lt ENNReal.one_lt_top⟩
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hP0 : P univ ≠ 0 := measure_univ_ne_zero.2 hP
  have hac : P ≪ P univ • μ ↔ P ≪ μ :=
    ⟨fun h ↦ h.trans smul_absolutelyContinuous, fun h ↦ h.trans (absolutelyContinuous_smul hP0)⟩
  rw [← not_iff_not, ← ne_eq, ← ne_eq, klDiv_ne_top_iff, klDiv_ne_top_iff, hac]
  refine and_congr_right fun h ↦ ?_
  rw [integrable_congr (llr_smul_right h _ hP0 (measure_ne_top P univ))]
  simpa only [sub_eq_add_neg] using integrable_add_const_iff (c := -Real.log (P univ).toReal)

/-- For a measure `P` which is a probability measure or `0`, the supremum of the expected logarithms
under `P` of the e-variables for `S` is `0`, the value for the constant e-variable `1`, if and only
if `P` is in the effective null of `S`. -/
theorem maxEVarUtility_log_eq_zero_iff [IsZeroOrProbabilityMeasure P]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) : maxEVarUtility P S .log = 0 ↔ P ∈ effectiveSet S := by
  have h := isLeast_klIntegral_maxEVarUtility_log P hS
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · obtain ⟨μ, -, hμ⟩ := h.1
    exact iff_of_true (hμ.symm.trans (klIntegral_zero_left μ)) zero_mem_effectiveSet
  refine ⟨fun h0 ↦ ?_, fun hP ↦ (maxEVarUtility_log_nonneg P hS).antisymm'
    ((h.2 (mem_image_of_mem _ hP)).trans_eq (klIntegral_self P))⟩
  obtain ⟨μ, hμ, hμ0⟩ := h0 ▸ h.1
  have hμ1 : μ univ ≤ 1 := measure_univ_le_one_of_mem_effectiveSet hS hμ
  have : IsFiniteMeasure μ := ⟨hμ1.trans_lt ENNReal.one_lt_top⟩
  have h_eq := coe_klDiv_add_measure_univ_eq_klIntegral_add (P := P) (μ := μ)
  rw [hμ0, zero_add, measure_univ] at h_eq
  have h_le : klDiv P μ + 1 ≤ 0 + 1 := by
    rw [zero_add]
    exact (by exact_mod_cast h_eq : klDiv P μ + 1 = μ univ).trans_le hμ1
  have h_zero : klDiv P μ = 0 :=
    nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h_le)
  rwa [klDiv_eq_zero_iff.1 h_zero]

end MeasureTheory.Measure
