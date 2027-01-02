/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Statistics.EValue.Utility.Maximal
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.MeasureTheory.Integral.EReal.Linear
import TauCeti.MeasureTheory.Integral.EReal.Measure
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

## Main results

* `MeasureTheory.Measure.maxEVarUtility_log_fst_add_snd_le`: the inequality between the maximal
  expected logarithms, for an arbitrary alternative.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.
-/

public section

open Set TauCeti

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

end MeasureTheory.Measure
