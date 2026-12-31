/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.Statistics.EValue.Basic
public import TauCeti.Statistics.EValue.Utility.Maximal
import TauCeti.MeasureTheory.Integral.EReal.Bind
import TauCeti.MeasureTheory.Integral.EReal.GeometricMean
import TauCeti.MeasureTheory.Integral.EReal.Linear

/-!
# Geometric means of an e-variable for two independent observations

Let `S` and `T` be sets of measures of mass at most `1` on `𝓧` and on `𝓨`, the null hypotheses for
two observations, and let `Z` be an e-variable for the set of the products `μ.prod ν` with `μ ∈ S`
and `ν ∈ T`. For a probability measure `Q` on `𝓨`, the alternative for the second observation, the
geometric mean `x ↦ exp (∫ log Z (x, y) ∂Q)` is, up to a constant factor, an e-variable for `S`. The
factor is `exp (-b)`, where `b` is a real upper bound for the maximal expected logarithm
`MeasureTheory.Measure.maxEVarUtility Q T .log` of an e-variable for `T`.

So the expected logarithm of `Z` for the product of two alternatives is at most the sum of the
maximal expected logarithms for each observation. Nothing is assumed about the existence of an
optimal e-variable for `S` or for `T`, and the maximal expected logarithms may be infinite.

## Main statements

* `TauCeti.IsEVar.exp_neg_mul_exp_erealIntegral_log`: the geometric mean in the second variable of
  an e-variable for the products is, up to a constant factor, an e-variable for `S`.
* `MeasureTheory.Measure.maxEVarUtility_log_prod_le_add`: the bound for two probability measures.
* `MeasureTheory.Measure.maxEVarUtility_log_prod_le_mul_add_mul`: the bound for two finite
  measures, where each term is multiplied by the mass of the other measure.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.
* P. Grünwald, R. de Heide, W. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86 (2024),
  1091–1128.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {S : Set (Measure 𝓧)} {T : Set (Measure 𝓨)} {Z : 𝓧 × 𝓨 → ℝ≥0∞}

/-- Let `Z` be an e-variable for the products of a measure of `S` and a measure of `T`, where these
measures are s-finite, and let `b` be a real upper bound for the maximal expected logarithm of an
e-variable for `T`, under a probability measure `Q`. Then `exp (-b)` times the geometric mean of
`Z (x, ·)` for `Q` is an e-variable for `S`. -/
theorem IsEVar.exp_neg_mul_exp_erealIntegral_log (hZ : IsEVar Z (image2 Measure.prod S T))
    (hS : ∀ μ ∈ S, SFinite μ) (hT : ∀ ν ∈ T, SFinite ν) {Q : Measure 𝓨} [IsProbabilityMeasure Q]
    {b : ℝ} (hb : Q.maxEVarUtility T .log ≤ b) :
    IsEVar (fun x ↦ EReal.exp (-b) *
      EReal.exp (erealIntegral Q (fun y ↦ ENNReal.log (Z (x, y))))) S := by
  have hZm := hZ.measurable
  have hG : Measurable fun x ↦ EReal.exp (erealIntegral Q (fun y ↦ ENNReal.log (Z (x, y)))) :=
    hZm.ennreal_log.erealIntegral_prod_right'.ereal_exp
  refine ⟨by fun_prop, fun μ hμ ↦ ?_⟩
  have := hS μ hμ
  have hZμ : IsEVar (fun y ↦ ∫⁻ x, Z (x, y) ∂μ) T := by
    refine ⟨hZm.lintegral_prod_left', fun ν hν ↦ ?_⟩
    have := hT ν hν
    rw [← lintegral_prod_symm' _ hZm]
    exact hZ.lintegral_le_one (mem_image2_of_mem hμ hν)
  have hZb : erealIntegral Q (fun y ↦ ENNReal.log (∫⁻ x, Z (x, y) ∂μ)) ≤ b := by
    simpa only [EVarUtility.log_apply] using (hZμ.erealIntegral_le_maxEVarUtility Q .log).trans hb
  rw [lintegral_const_mul _ hG]
  calc EReal.exp (-b) * ∫⁻ x, EReal.exp (erealIntegral Q (fun y ↦ ENNReal.log (Z (x, y)))) ∂μ
    _ ≤ EReal.exp (-b) * EReal.exp b := by
      gcongr
      exact (lintegral_exp_erealIntegral_log_le hZm.aemeasurable).trans (EReal.exp_monotone hZb)
    _ = 1 := by
      rw [← EReal.exp_add, ← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
        EReal.exp_zero]

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {S : Set (Measure 𝓧)} {T : Set (Measure 𝓨)}

/-- The maximal expected logarithm of an e-variable for the products of a measure of `S` and a
measure of `T`, under the product of two probability measures `P` and `Q`, is at most the sum of
the maximal expected logarithms for `S` under `P` and for `T` under `Q`. -/
theorem maxEVarUtility_log_prod_le_add (P : Measure 𝓧) [IsProbabilityMeasure P] (Q : Measure 𝓨)
    [IsProbabilityMeasure Q] (hS : ∀ μ ∈ S, μ univ ≤ 1) (hT : ∀ ν ∈ T, ν univ ≤ 1) :
    (P.prod Q).maxEVarUtility (image2 Measure.prod S T) .log ≤
      P.maxEVarUtility S .log + Q.maxEVarUtility T .log := by
  refine maxEVarUtility_le_iff.2 fun Z hZ ↦ ?_
  simp only [EVarUtility.log_apply]
  have hG_meas := hZ.measurable.ennreal_log.erealIntegral_prod_right' (ν := Q)
  have ha := maxEVarUtility_log_nonneg P hS
  have hb := maxEVarUtility_log_nonneg Q hT
  obtain ⟨b, hbQ⟩ : ∃ b, Q.maxEVarUtility T .log = b := ⟨_, rfl⟩
  rw [hbQ] at hb ⊢
  by_cases hb_top : b = ⊤
  · simp [hb_top, EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot ha)]
  lift b to ℝ using ⟨hb_top, ne_bot_of_le_ne_bot EReal.zero_ne_bot hb⟩
  -- A multiple of the geometric mean of `Z (x, ·)` is an e-variable for `S`.
  have hG := hZ.exp_neg_mul_exp_erealIntegral_log
    (fun μ hμ ↦ have : IsFiniteMeasure μ := ⟨(hS μ hμ).trans_lt ENNReal.one_lt_top⟩; inferInstance)
    (fun ν hν ↦ have : IsFiniteMeasure ν := ⟨(hT ν hν).trans_lt ENNReal.one_lt_top⟩; inferInstance)
    hbQ.le
  refine (erealIntegral_prod_le hZ.measurable.ennreal_log.aemeasurable).trans ?_
  by_cases hG_bot : erealIntegral P (fun x ↦ erealIntegral Q (fun y ↦ ENNReal.log (Z (x, y)))) = ⊥
  · simp [hG_bot]
  have h := hG.erealIntegral_le_maxEVarUtility P .log
  simp only [EVarUtility.log_apply, ENNReal.log_mul_add, EReal.log_exp] at h
  rw [erealIntegral_add_of_ne_bot aemeasurable_const hG_meas.aemeasurable
    (by simp [← EReal.coe_neg]) hG_bot] at h
  simp only [erealIntegral_const, probReal_univ, EReal.coe_one, one_mul] at h
  rwa [add_comm, ← sub_eq_add_neg, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot b))
    (.inl (EReal.coe_ne_top b))] at h

/-- The maximal expected logarithm of an e-variable for the products of a measure of `S` and a
measure of `T`, under the product of two finite measures `P` and `Q`, is at most the sum of the
maximal expected logarithms for `S` under `P` and for `T` under `Q`, each multiplied by the mass
of the other measure. -/
theorem maxEVarUtility_log_prod_le_mul_add_mul (P : Measure 𝓧) [IsFiniteMeasure P]
    (Q : Measure 𝓨) [IsFiniteMeasure Q] (hS : ∀ μ ∈ S, μ univ ≤ 1) (hT : ∀ ν ∈ T, ν univ ≤ 1) :
    (P.prod Q).maxEVarUtility (image2 Measure.prod S T) .log ≤
      Q univ * P.maxEVarUtility S .log + P univ * Q.maxEVarUtility T .log := by
  have h_nonneg : 0 ≤ Q univ * P.maxEVarUtility S .log + P univ * Q.maxEVarUtility T .log :=
    add_nonneg (mul_nonneg (EReal.coe_ennreal_nonneg _) (maxEVarUtility_log_nonneg P hS))
      (mul_nonneg (EReal.coe_ennreal_nonneg _) (maxEVarUtility_log_nonneg Q hT))
  rcases eq_zero_or_neZero P with rfl | hP
  · exact maxEVarUtility_le_iff.2 fun Z _ ↦ by simpa only [zero_prod, erealIntegral_zero_measure]
  rcases eq_zero_or_neZero Q with rfl | hQ
  · exact maxEVarUtility_le_iff.2 fun Z _ ↦ by simpa only [prod_zero, erealIntegral_zero_measure]
  -- Normalize the two measures.
  obtain ⟨P', _, hP'⟩ : ∃ P' : Measure 𝓧, IsProbabilityMeasure P' ∧ P = P univ • P' :=
    ⟨(P univ)⁻¹ • P, inferInstance, by
      rw [smul_smul, ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top _ _), one_smul]⟩
  obtain ⟨Q', _, hQ'⟩ : ∃ Q' : Measure 𝓨, IsProbabilityMeasure Q' ∧ Q = Q univ • Q' :=
    ⟨(Q univ)⁻¹ • Q, inferInstance, by
      rw [smul_smul, ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top _ _), one_smul]⟩
  have hp : P univ ≠ ∞ := measure_ne_top _ _
  have hq : Q univ ≠ ∞ := measure_ne_top _ _
  generalize P univ = p at *
  generalize Q univ = q at *
  subst hP' hQ'
  have h_algebra (a b : EReal) :
      (q : EReal) * (p * a) + p * (q * b) = (p * q : ℝ≥0∞) * (a + b) := by
    rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_ennreal_nonneg _)
      (EReal.coe_ennreal_eq_top_iff.not.2 (ENNReal.mul_ne_top hp hq)), EReal.coe_ennreal_mul]
    ac_rfl
  rw [prod_smul_left, prod_smul_right, smul_smul,
    maxEVarUtility_smul_measure (ENNReal.mul_ne_top hp hq), maxEVarUtility_smul_measure hp,
    maxEVarUtility_smul_measure hq, h_algebra]
  exact mul_le_mul_of_nonneg_left (maxEVarUtility_log_prod_le_add P' Q' hS hT)
    (EReal.coe_ennreal_nonneg _)

end MeasureTheory.Measure
