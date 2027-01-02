/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Statistics.EValue.Utility.Maximal
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.MeasureTheory.Integral.EReal.Bind
import TauCeti.MeasureTheory.Integral.EReal.Linear
import TauCeti.MeasureTheory.Integral.EReal.Measure
import TauCeti.Statistics.EValue.GeometricMean
import TauCeti.Statistics.EValue.Product

/-!
# The maximal expected logarithm of an e-variable for a pair of observations

Let `S` and `T` be sets of measures on `𝓧` and `𝓨`, the null hypotheses for two observations. The
null hypothesis for the pair is the set `image2 Measure.prod S T` of the products `μ.prod ν`, for
`μ ∈ S` and `ν ∈ T`: under the null, the observations are independent. This file compares the
maximal expected logarithm of an e-variable for the pair with those for the two observations.

For every alternative `R` on `𝓧 × 𝓨`, the maximal expected logarithm for `R` is at least the sum of
those for its two marginals, since the product of an e-variable for `S` and an e-variable for `T` is
an e-variable for the pair. The two observations may be dependent under `R`; then the inequality may
be strict, since an e-variable for the pair can also measure the dependence.

For a product alternative `P.prod Q`, and sets `S` and `T` of measures of mass at most `1`, there
is also an upper bound. If `P` and `Q` are probability measures, then the maximal expected logarithm
for the pair is at most the sum of those for each observation. If `P` and `Q` are finite measures,
then each term of the sum is multiplied by the mass of the other measure. The proof takes a
geometric mean of an e-variable for the pair in one of the two observations, which is, up to a
constant factor, an e-variable for the other one. No optimal e-variable is assumed to exist.

## Main results

* `MeasureTheory.Measure.maxEVarUtility_log_fst_add_snd_le`: the inequality between the maximal
  expected logarithms, for an arbitrary alternative.
* `MeasureTheory.Measure.maxEVarUtility_log_prod_le_add`: the reverse inequality for the product of
  two probability measures.
* `MeasureTheory.Measure.maxEVarUtility_log_prod_le_mul_add_mul`: the reverse inequality for the
  product of two finite measures, where each term is multiplied by the mass of the other measure.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.
* P. Grünwald, R. de Heide, W. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86 (2024),
  1091–1128.
-/

public section

open Set TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}

/-- **Expected logarithms for dependent observations.** For every measure `R` on `𝓧 × 𝓨`, the sum of
the maximal expected logarithms of the e-variables for `S` and `T`, under the marginals of `R`, is
at most the maximal expected logarithm under `R` of an e-variable for the products of a measure of
`S` and a measure of `T`. The inequality may be strict if the two observations are dependent under
`R`. -/
theorem maxEVarUtility_log_fst_add_snd_le (R : Measure (𝓧 × 𝓨)) (S : Set (Measure 𝓧))
    (T : Set (Measure 𝓨)) :
    R.fst.maxEVarUtility S .log + R.snd.maxEVarUtility T .log ≤
      R.maxEVarUtility (image2 Measure.prod S T) .log := by
  refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
  simp only [maxEVarUtility_def, lt_iSup_iff, EVarUtility.log_apply] at ha hb
  obtain ⟨X, hX, ha⟩ := ha
  obtain ⟨Y, hY, hb⟩ := hb
  have hX_log := hX.measurable.ennreal_log
  have hY_log := hY.measurable.ennreal_log
  rw [Measure.fst, erealIntegral_map hX_log.aemeasurable measurable_fst.aemeasurable] at ha
  rw [Measure.snd, erealIntegral_map hY_log.aemeasurable measurable_snd.aemeasurable] at hb
  refine (add_le_add ha.le hb.le).trans <|
    (le_erealIntegral_add (hX_log.comp measurable_fst).aemeasurable
      (hY_log.comp measurable_snd).aemeasurable).trans ?_
  simpa only [EVarUtility.log_apply, ENNReal.log_mul_add, Function.comp_apply] using
    (hX.mul_prod hY).erealIntegral_le_maxEVarUtility R .log

variable {S : Set (Measure 𝓧)} {T : Set (Measure 𝓨)}

/-- The maximal expected logarithm of an e-variable for the products of a measure of `S` and a
measure of `T`, under the product of two probability measures `P` and `Q`, is at most the sum of
the maximal expected logarithms for `S` under `P` and for `T` under `Q`, if the measures of `S` and
`T` have mass at most `1`. -/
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
  have h := hG.erealIntegral_le_maxEVarUtility P .log
  simp only [EVarUtility.log_apply, ENNReal.log_mul_add, EReal.log_exp] at h
  simp_rw [add_comm (-(b : EReal)), ← EReal.coe_neg] at h
  rwa [erealIntegral_add_coe_const hG_meas.aemeasurable, probReal_univ, one_mul, EReal.coe_neg,
    ← sub_eq_add_neg, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot b))
      (.inl (EReal.coe_ne_top b))] at h

/-- The maximal expected logarithm of an e-variable for the products of a measure of `S` and a
measure of `T`, under the product of two finite measures `P` and `Q`, is at most the sum of the
maximal expected logarithms for `S` under `P` and for `T` under `Q`, each multiplied by the mass
of the other measure, if the measures of `S` and `T` have mass at most `1`. -/
theorem maxEVarUtility_log_prod_le_mul_add_mul (P : Measure 𝓧) [IsFiniteMeasure P]
    (Q : Measure 𝓨) [IsFiniteMeasure Q] (hS : ∀ μ ∈ S, μ univ ≤ 1) (hT : ∀ ν ∈ T, ν univ ≤ 1) :
    (P.prod Q).maxEVarUtility (image2 Measure.prod S T) .log ≤
      Q univ * P.maxEVarUtility S .log + P univ * Q.maxEVarUtility T .log := by
  have h_nonneg : 0 ≤ Q univ * P.maxEVarUtility S .log + P univ * Q.maxEVarUtility T .log :=
    add_nonneg (mul_nonneg (EReal.coe_ennreal_nonneg _) (maxEVarUtility_log_nonneg P hS))
      (mul_nonneg (EReal.coe_ennreal_nonneg _) (maxEVarUtility_log_nonneg Q hT))
  rcases eq_zero_or_neZero P with rfl | hP
  · rwa [zero_prod, maxEVarUtility_zero_measure]
  rcases eq_zero_or_neZero Q with rfl | hQ
  · rwa [prod_zero, maxEVarUtility_zero_measure]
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
