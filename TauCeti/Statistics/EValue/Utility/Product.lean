/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.Statistics.EValue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Data.EReal.Operations

/-!
# Expected logarithms of e-variables for a pair of observations

Let `S` and `T` be sets of measures on `𝓧` and `𝓨`, the null hypotheses for two observations. The
null hypothesis for the pair is the set `image2 Measure.prod S T` of the products `μ.prod ν`, for
`μ ∈ S` and `ν ∈ T`: under the null, the observations are independent. The best e-variable against
an alternative is measured here by its expected logarithm, and this file compares the greatest
expected logarithm for the pair with those for the two observations.

For every alternative `R` on `𝓧 × 𝓨`, the greatest expected logarithm for `R` is at least the sum of
those for its two marginals, since the product of an e-variable for `S` and an e-variable for `T` is
an e-variable for the pair. The two observations may be dependent under `R`; then the inequality may
be strict, since an e-variable for the pair can also measure the dependence.

## Main results

* `TauCeti.IsEVar.mul_prod`: the product of e-variables for `S` and `T` is an e-variable for the
  pair.
* `TauCeti.iSup_erealIntegral_log_fst_add_snd_le`: the inequality between the greatest expected
  logarithms, for an arbitrary alternative.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {S : Set (Measure 𝓧)} {T : Set (Measure 𝓨)} {X : 𝓧 → ℝ≥0∞} {Y : 𝓨 → ℝ≥0∞}

/-! ### E-variables for a pair -/

/-- The product of an e-variable for `S` and an e-variable for `T`, evaluated at two observations,
is an e-variable for the products of a measure of `S` and a measure of `T`. -/
theorem IsEVar.mul_prod (hX : IsEVar X S) (hY : IsEVar Y T) :
    IsEVar (fun z : 𝓧 × 𝓨 ↦ X z.1 * Y z.2) (image2 Measure.prod S T) := by
  refine ⟨(hX.measurable.comp measurable_fst).mul (hY.measurable.comp measurable_snd), ?_⟩
  rintro _ ⟨μ, hμ, ν, hν, rfl⟩
  calc ∫⁻ z, X z.1 * Y z.2 ∂μ.prod ν
      ≤ ∫⁻ x, ∫⁻ y, X x * Y y ∂ν ∂μ := lintegral_prod_le _
    _ = ∫⁻ x, X x * ∫⁻ y, Y y ∂ν ∂μ := by simp_rw [lintegral_const_mul _ hY.measurable]
    _ ≤ ∫⁻ x, X x ∂μ :=
      lintegral_mono fun x ↦ mul_le_of_le_one_right' (hY.lintegral_le_one hν)
    _ ≤ 1 := hX.lintegral_le_one hμ

/-! ### Expected logarithms -/

/-- The sum of the expected logarithms of `f` and of `g`, for the image of the measure by `φ`, is
at most the expected logarithm of the product `f * g ∘ φ`. -/
private theorem erealIntegral_log_add_map_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {R : Measure Ω}
    {f : Ω → ℝ≥0∞} {g : 𝓧 → ℝ≥0∞} {φ : Ω → 𝓧} (hf : Measurable f) (hg : Measurable g)
    (hφ : Measurable φ) :
    erealIntegral R (fun ω ↦ ENNReal.log (f ω)) +
        erealIntegral (R.map φ) (fun x ↦ ENNReal.log (g x)) ≤
      erealIntegral R (fun ω ↦ ENNReal.log (f ω * g (φ ω))) := by
  have hmap : erealIntegral (R.map φ) (fun x ↦ ENNReal.log (g x)) =
      erealIntegral R (fun ω ↦ ENNReal.log (g (φ ω))) := by
    have hg' : Measurable fun x ↦ (-ENNReal.log (g x)).toENNReal :=
      hg.ennreal_log.neg.ereal_toENNReal
    rw [erealIntegral_def, erealIntegral_def, lintegral_map hg.ennreal_log.ereal_toENNReal hφ,
      lintegral_map hg' hφ]
  simp_rw [hmap, ENNReal.log_mul_add]
  exact le_erealIntegral_add hf.ennreal_log.aemeasurable (hg.comp hφ).ennreal_log.aemeasurable

/-- **Expected logarithms for dependent observations.** For every measure `R` on `𝓧 × 𝓨`, the sum of
the greatest expected logarithms of the e-variables for `S` and `T`, under the marginals of `R`, is
at most the greatest expected logarithm under `R` of an e-variable for the products of a measure of
`S` and a measure of `T`. The inequality may be strict if the two observations are dependent under
`R`. -/
theorem iSup_erealIntegral_log_fst_add_snd_le (R : Measure (𝓧 × 𝓨)) (S : Set (Measure 𝓧))
    (T : Set (Measure 𝓨)) :
    (⨆ (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S), erealIntegral R.fst (fun x ↦ ENNReal.log (X x))) +
        ⨆ (Y : 𝓨 → ℝ≥0∞) (_ : IsEVar Y T), erealIntegral R.snd (fun y ↦ ENNReal.log (Y y)) ≤
      ⨆ (Z : 𝓧 × 𝓨 → ℝ≥0∞) (_ : IsEVar Z (image2 Measure.prod S T)),
        erealIntegral R (fun z ↦ ENNReal.log (Z z)) := by
  refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
  simp only [lt_iSup_iff] at ha hb
  obtain ⟨X, hX, ha⟩ := ha
  obtain ⟨Y, hY, hb⟩ := hb
  refine le_iSup₂_of_le _ (hX.mul_prod hY) ((add_le_add ha.le hb.le).trans ?_)
  have hfst : erealIntegral R.fst (fun x ↦ ENNReal.log (X x)) ≤
      erealIntegral R (fun z ↦ ENNReal.log (X z.1)) := by
    simpa [Measure.fst, erealIntegral_def (f := fun _ ↦ 0)] using
      erealIntegral_log_add_map_le (R := R) (f := 1) measurable_one hX.measurable measurable_fst
  exact (add_le_add_left hfst _).trans
    (erealIntegral_log_add_map_le (hX.measurable.comp measurable_fst) hY.measurable measurable_snd)

end TauCeti
