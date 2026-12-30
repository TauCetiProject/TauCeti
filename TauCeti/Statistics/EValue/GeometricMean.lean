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
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.EReal.Bind
import TauCeti.MeasureTheory.Integral.EReal.GeometricMean

/-!
# Geometric means of an e-variable for two independent observations

Let `S` and `T` be sets of measures of mass at most `1` on `𝓧` and on `𝓨`, the null hypotheses for
two observations, and let `Z` be an e-variable for the set of the products `μ.prod ν` with `μ ∈ S`
and `ν ∈ T`. For a probability measure `Q` on `𝓨`, the alternative for the second observation, the
geometric mean `x ↦ exp (∫ log Z (x, y) ∂Q)` is, up to a constant factor, an e-variable for `S`. The
factor is `exp (-b)`, where `b` bounds the expected logarithm for `Q` of every e-variable for `T`.

So the expected logarithm of `Z` for the product of two alternatives is at most the sum of the
maximal expected logarithms for each observation. Nothing is assumed about the existence of an
optimal e-variable for `S` or for `T`, and the maximal expected logarithms may be infinite.

The maximal expected logarithm is written as a supremum of integrals
`MeasureTheory.erealIntegral`, over the functions `X` with `TauCeti.IsEVar X S`.

## Main statements

* `TauCeti.IsEVar.exp_neg_mul_exp_erealIntegral_log`: the geometric mean in the second variable of
  an e-variable for the products is, up to a constant factor, an e-variable for `S`.
* `TauCeti.iSup_erealIntegral_log_prod_le_add`: the bound for two probability measures.
* `TauCeti.iSup_erealIntegral_log_prod_le_mul_add_mul`: the bound for two finite measures, where
  each term is multiplied by the mass of the other measure.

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
measures are s-finite, and let `b` be a real upper bound for the expected logarithms, for a
probability measure `Q`, of the e-variables for `T`. Then `exp (-b)` times the geometric mean of
`Z (x, ·)` for `Q` is an e-variable for `S`. -/
theorem IsEVar.exp_neg_mul_exp_erealIntegral_log (hZ : IsEVar Z (image2 Measure.prod S T))
    (hS : ∀ μ ∈ S, SFinite μ) (hT : ∀ ν ∈ T, SFinite ν) {Q : Measure 𝓨} [IsProbabilityMeasure Q]
    {b : ℝ} (hb : ∀ ⦃Y : 𝓨 → ℝ≥0∞⦄, IsEVar Y T → erealIntegral Q (fun y ↦ ENNReal.log (Y y)) ≤ b) :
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
  rw [lintegral_const_mul _ hG]
  calc EReal.exp (-b) * ∫⁻ x, EReal.exp (erealIntegral Q (fun y ↦ ENNReal.log (Z (x, y)))) ∂μ
    _ ≤ EReal.exp (-b) * EReal.exp b := by
      gcongr
      exact (lintegral_exp_erealIntegral_log_le hZm).trans (EReal.exp_monotone (hb hZμ))
    _ = 1 := by
      rw [← EReal.exp_add, ← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
        EReal.exp_zero]

/-- The maximal expected logarithm of an e-variable for the products of a measure of `S` and a
measure of `T`, against the product of two probability measures `P` and `Q`, is at most the sum of
the maximal expected logarithms for `S` against `P` and for `T` against `Q`. -/
theorem iSup_erealIntegral_log_prod_le_add (P : Measure 𝓧) [IsProbabilityMeasure P] (Q : Measure 𝓨)
    [IsProbabilityMeasure Q] (hS : ∀ μ ∈ S, μ univ ≤ 1) (hT : ∀ ν ∈ T, ν univ ≤ 1) :
    ⨆ (Z : 𝓧 × 𝓨 → ℝ≥0∞) (_ : IsEVar Z (image2 Measure.prod S T)),
        erealIntegral (P.prod Q) (fun z ↦ ENNReal.log (Z z)) ≤
      (⨆ (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S), erealIntegral P (fun x ↦ ENNReal.log (X x))) +
        ⨆ (Y : 𝓨 → ℝ≥0∞) (_ : IsEVar Y T), erealIntegral Q (fun y ↦ ENNReal.log (Y y)) := by
  refine iSup₂_le fun Z hZ ↦ ?_
  have hG_meas := hZ.measurable.ennreal_log.erealIntegral_prod_right' (ν := Q)
  set a := ⨆ (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S), erealIntegral P (fun x ↦ ENNReal.log (X x))
  set b := ⨆ (Y : 𝓨 → ℝ≥0∞) (_ : IsEVar Y T), erealIntegral Q (fun y ↦ ENNReal.log (Y y))
  -- Both suprema are nonnegative, since `1` is an e-variable.
  have ha : 0 ≤ a := le_iSup₂_of_le 1 (isEVar_one_iff.2 hS) (by simp)
  have hb : 0 ≤ b := le_iSup₂_of_le 1 (isEVar_one_iff.2 hT) (by simp)
  have hbY ⦃Y : 𝓨 → ℝ≥0∞⦄ (hY : IsEVar Y T) : erealIntegral Q (fun y ↦ ENNReal.log (Y y)) ≤ b :=
    le_iSup₂ (f := fun (Y : 𝓨 → ℝ≥0∞) (_ : IsEVar Y T) ↦
      erealIntegral Q (fun y ↦ ENNReal.log (Y y))) Y hY
  clear_value b
  by_cases hb_top : b = ⊤
  · simp [hb_top, EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot ha)]
  lift b to ℝ using ⟨hb_top, ne_bot_of_le_ne_bot EReal.zero_ne_bot hb⟩
  -- A multiple of the geometric mean of `Z (x, ·)` is an e-variable for `S`.
  have hG := hZ.exp_neg_mul_exp_erealIntegral_log (Q := Q) (b := b)
    (fun μ hμ ↦ have : IsFiniteMeasure μ := ⟨(hS μ hμ).trans_lt ENNReal.one_lt_top⟩; inferInstance)
    (fun ν hν ↦ have : IsFiniteMeasure ν := ⟨(hT ν hν).trans_lt ENNReal.one_lt_top⟩; inferInstance)
    hbY
  refine (erealIntegral_prod_le hZ.measurable.ennreal_log.aemeasurable).trans ?_
  by_cases hG_bot : erealIntegral P (fun x ↦ erealIntegral Q (fun y ↦ ENNReal.log (Z (x, y)))) = ⊥
  · simp [hG_bot]
  have h := le_iSup₂ (f := fun (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S) ↦
    erealIntegral P (fun x ↦ ENNReal.log (X x))) _ hG
  rw [erealIntegral_log_mul (by fun_prop) hG_meas.ereal_exp.aemeasurable
    (by simp [← EReal.coe_neg, Real.exp_pos]) (by simpa using hG_bot)] at h
  simp only [EReal.log_exp, erealIntegral_const, probReal_univ, EReal.coe_one, one_mul] at h
  rwa [add_comm, ← sub_eq_add_neg, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot b))
    (.inl (EReal.coe_ne_top b))] at h

/-- The maximal expected logarithm of an e-variable for `S` against `c • P`, for a finite constant
`c`, is `c` times the one against `P`. -/
theorem iSup_erealIntegral_log_smul_measure {c : ℝ≥0∞} (hc : c ≠ ∞) (P : Measure 𝓧)
    (S : Set (Measure 𝓧)) :
    ⨆ (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S), erealIntegral (c • P) (fun x ↦ ENNReal.log (X x)) =
      c * ⨆ (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S), erealIntegral P (fun x ↦ ENNReal.log (X x)) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using biSup_const (α := EReal) (a := 0) (s := {X | IsEVar X S}) ⟨0, isEVar_zero⟩
  have hc0' : (0 : EReal) < c := by exact_mod_cast pos_iff_ne_zero.2 hc0
  have hc' : (c : EReal) ≠ ⊤ := by simpa
  simp_rw [EReal.mul_iSup hc0' hc', erealIntegral_def, lintegral_smul_measure, smul_eq_mul,
    EReal.coe_ennreal_mul, EReal.mul_sub_of_nonneg_of_ne_top hc0'.le hc']

/-- The maximal expected logarithm of an e-variable for the products of a measure of `S` and a
measure of `T`, against the product of two finite measures `P` and `Q`, is at most the sum of the
maximal expected logarithms for `S` against `P` and for `T` against `Q`, each multiplied by the mass
of the other measure. -/
theorem iSup_erealIntegral_log_prod_le_mul_add_mul (P : Measure 𝓧) [IsFiniteMeasure P]
    (Q : Measure 𝓨) [IsFiniteMeasure Q] (hS : ∀ μ ∈ S, μ univ ≤ 1) (hT : ∀ ν ∈ T, ν univ ≤ 1) :
    ⨆ (Z : 𝓧 × 𝓨 → ℝ≥0∞) (_ : IsEVar Z (image2 Measure.prod S T)),
        erealIntegral (P.prod Q) (fun z ↦ ENNReal.log (Z z)) ≤
      Q univ * (⨆ (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S), erealIntegral P (fun x ↦ ENNReal.log (X x))) +
        P univ *
          ⨆ (Y : 𝓨 → ℝ≥0∞) (_ : IsEVar Y T), erealIntegral Q (fun y ↦ ENNReal.log (Y y)) := by
  rcases eq_zero_or_neZero P with rfl | hP
  · simpa using fun _ _ ↦ mul_nonneg (EReal.coe_ennreal_nonneg _)
      (le_iSup₂_of_le (f := fun X (_ : IsEVar X S) ↦ (0 : EReal)) 0 isEVar_zero le_rfl)
  rcases eq_zero_or_neZero Q with rfl | hQ
  · simpa using fun _ _ ↦ mul_nonneg (EReal.coe_ennreal_nonneg _)
      (le_iSup₂_of_le (f := fun Y (_ : IsEVar Y T) ↦ (0 : EReal)) 0 isEVar_zero le_rfl)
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
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    iSup_erealIntegral_log_smul_measure (ENNReal.mul_ne_top hp hq),
    iSup_erealIntegral_log_smul_measure hp, iSup_erealIntegral_log_smul_measure hq, ← mul_assoc,
    ← mul_assoc, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_mul, mul_comm q p,
    ← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_ennreal_nonneg _)
      (EReal.coe_ennreal_eq_top_iff.not.2 (ENNReal.mul_ne_top hp hq))]
  exact mul_le_mul_of_nonneg_left (iSup_erealIntegral_log_prod_le_add P' Q' hS hT)
    (EReal.coe_ennreal_nonneg _)

end TauCeti
