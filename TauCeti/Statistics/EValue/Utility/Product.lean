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
import TauCeti.MeasureTheory.Integral.EReal.Jensen
import TauCeti.Statistics.EValue.Utility.Log

/-!
# Expected logarithms of e-variables for a pair of observations

Let `S` and `T` be sets of measures on `𝓧` and `𝓨`, the null hypotheses for two observations. The
null hypothesis for the pair is the set `image2 Measure.prod S T` of the products `μ.prod ν`, for
`μ ∈ S` and `ν ∈ T`: under the null, the observations are independent. The best e-variable against
an alternative is measured here by its expected logarithm, and this file compares the greatest
expected logarithm for the pair with those for the two observations.

* For every alternative `R` on `𝓧 × 𝓨`, the greatest expected logarithm for `R` is at least the sum
  of those for its two marginals. The two observations may be dependent under `R`; then the
  inequality may be strict, since an e-variable for the pair can also measure the dependence.
* For an alternative `P.prod Q`, it is equal to the sum. For finite measures the marginals are
  `Q univ • P` and `P univ • Q`; for probability measures they are `P` and `Q`.

The upper bound in the second statement assumes that there is an e-variable `Y` for `T` such that
`∫⁻ Y' / Y ∂Q ≤ Q univ` for every e-variable `Y'` for `T`. A numeraire e-variable, in the sense of
Larsson, Ramdas and Ruf, has this property. By their Theorem 2.6 there is one for every set `T` of
measures of mass at most `1` and every probability measure `Q`; this existence theorem is not proved
here. Nothing similar is assumed about `S` and `P`.

If `Z` is an e-variable for the pair, then the partial mean `x ↦ ∫⁻ Z (x, y) / Y y ∂Q` is an
e-variable for `S`. This is the reason for the upper bound: by Jensen's inequality, the expected
logarithm of `Z` is at most the sum of those of this partial mean and of `Y`.

## Main results

* `TauCeti.IsEVar.mul_prod`: the product of e-variables for `S` and `T` is an e-variable for the
  pair.
* `TauCeti.IsEVar.lintegral_div_prod`: the partial mean of `Z / Y` is an e-variable for `S`.
* `TauCeti.iSup_erealIntegral_log_fst_add_snd_le`: the inequality for an arbitrary alternative.
* `TauCeti.iSup_erealIntegral_log_prod_eq_add_smul`, `TauCeti.iSup_erealIntegral_log_prod_eq_add`:
  additivity for products of finite measures and of probability measures.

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

/-- Let `Z` be an e-variable for the products of a measure of `S` and a measure of `T`, and let `Y`
be such that `∫⁻ Y' / Y ∂Q ≤ 1` for every e-variable `Y'` for `T`. Then the partial mean
`x ↦ ∫⁻ Z (x, y) / Y y ∂Q` is an e-variable for `S`. -/
theorem IsEVar.lintegral_div_prod {Z : 𝓧 × 𝓨 → ℝ≥0∞}
    (hZ : IsEVar Z (image2 Measure.prod S T)) (hS : ∀ μ ∈ S, SFinite μ) (hT : ∀ ν ∈ T, SFinite ν)
    {Q : Measure 𝓨} [SFinite Q] (hY : Measurable Y)
    (hYQ : ∀ ⦃Y' : 𝓨 → ℝ≥0∞⦄, IsEVar Y' T → ∫⁻ y, Y' y / Y y ∂Q ≤ 1) :
    IsEVar (fun x ↦ ∫⁻ y, Z (x, y) / Y y ∂Q) S := by
  have hZm := hZ.measurable
  have hdiv : Measurable fun z : 𝓧 × 𝓨 ↦ Z z / Y z.2 := hZm.div (hY.comp measurable_snd)
  refine ⟨hdiv.lintegral_prod_right', fun μ hμ ↦ ?_⟩
  have := hS μ hμ
  -- The other partial mean of `Z` is an e-variable for `T`.
  have hmean : IsEVar (fun y ↦ ∫⁻ x, Z (x, y) ∂μ) T := by
    refine ⟨hZm.lintegral_prod_left', fun ν hν ↦ ?_⟩
    have := hT ν hν
    rw [← lintegral_prod_symm' Z hZm]
    exact hZ.lintegral_le_one (mem_image2_of_mem hμ hν)
  calc ∫⁻ x, ∫⁻ y, Z (x, y) / Y y ∂Q ∂μ
      = ∫⁻ y, ∫⁻ x, Z (x, y) / Y y ∂μ ∂Q := lintegral_lintegral_swap hdiv.aemeasurable
    _ = ∫⁻ y, (∫⁻ x, Z (x, y) ∂μ) / Y y ∂Q := lintegral_congr fun y ↦ by
      simp only [div_eq_mul_inv]
      exact lintegral_mul_const _ (hZm.comp measurable_prodMk_right)
    _ ≤ 1 := hYQ hmean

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

/-- The upper bound for one e-variable `Z`, for a finite measure `P` and a probability measure
`Q`. -/
private theorem erealIntegral_log_prod_le_add (hS : ∀ μ ∈ S, μ univ ≤ 1) (hT : ∀ ν ∈ T, ν univ ≤ 1)
    (P : Measure 𝓧) [IsFiniteMeasure P] {Q : Measure 𝓨} [IsProbabilityMeasure Q]
    (hY : IsEVar Y T) (hYQ : ∀ ⦃Y' : 𝓨 → ℝ≥0∞⦄, IsEVar Y' T → ∫⁻ y, Y' y / Y y ∂Q ≤ 1)
    {Z : 𝓧 × 𝓨 → ℝ≥0∞} (hZ : IsEVar Z (image2 Measure.prod S T)) :
    erealIntegral (P.prod Q) (fun z ↦ ENNReal.log (Z z)) ≤
      (⨆ (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S), erealIntegral P (fun x ↦ ENNReal.log (X x))) +
        ⨆ (Y : 𝓨 → ℝ≥0∞) (_ : IsEVar Y T),
          erealIntegral (P univ • Q) (fun y ↦ ENNReal.log (Y y)) := by
  set A := ⨆ (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S), erealIntegral P (fun x ↦ ENNReal.log (X x))
  set v := erealIntegral (P univ • Q) (fun y ↦ ENNReal.log (Y y))
  have hvT : v ≤ ⨆ (Y : 𝓨 → ℝ≥0∞) (_ : IsEVar Y T),
      erealIntegral (P univ • Q) (fun y ↦ ENNReal.log (Y y)) := le_iSup₂_of_le Y hY le_rfl
  suffices h : erealIntegral (P.prod Q) (fun z ↦ ENNReal.log (Z z)) ≤ A + v from
    h.trans (add_le_add_right hvT A)
  have hA : 0 ≤ A := le_iSup₂_of_le 1 (isEVar_one_iff.2 hS) (by simp [erealIntegral_def])
  have hv_bot : v ≠ ⊥ := by
    have hYinv : ∫⁻ y, (Y y)⁻¹ ∂(P univ • Q) ≠ ∞ := by
      rw [lintegral_smul_measure]
      refine ENNReal.mul_ne_top (measure_ne_top P _) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
      simpa using hYQ (isEVar_one_iff.2 hT)
    refine erealIntegral_eq_bot_iff.not.2 (ne_top_of_le_ne_top hYinv (lintegral_mono fun y ↦ ?_))
    rw [EReal.toENNReal_le_iff, ← ENNReal.log_inv]
    -- The logarithm of `(Y y)⁻¹` is below its tangent line at `1`.
    have htan := EVarUtility.log.le_add_deriv_mul_sub_of_ne (x := (Y y)⁻¹) one_ne_zero
      ENNReal.one_ne_top
    exact le_trans (by simpa using htan) (EReal.sub_le_self _ zero_le_one)
  rcases eq_or_ne v ⊤ with hv_top | hv_top
  · rw [hv_top, EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot hA)]
    exact le_top
  -- The expected logarithm of `Y` is finite, and can be subtracted from that of `Z`.
  rw [← EReal.sub_le_iff_le_add (.inl hv_bot) (.inl hv_top), sub_eq_add_neg]
  have hinv : -v = erealIntegral ((P.prod Q).map Prod.snd) (fun y ↦ ENNReal.log (Y y)⁻¹) := by
    simp_rw [Measure.map_snd_prod, ENNReal.log_inv]
    exact (erealIntegral_neg hv_bot).symm
  have hZY : Measurable fun z : 𝓧 × 𝓨 ↦ Z z / Y z.2 :=
    hZ.measurable.div (hY.measurable.comp measurable_snd)
  calc erealIntegral (P.prod Q) (fun z ↦ ENNReal.log (Z z)) + -v
      ≤ erealIntegral (P.prod Q) (fun z ↦ ENNReal.log (Z z / Y z.2)) := by
        rw [hinv]
        exact erealIntegral_log_add_map_le hZ.measurable hY.measurable.inv measurable_snd
    _ ≤ erealIntegral P (fun x ↦ ENNReal.log (∫⁻ y, Z (x, y) / Y y ∂Q)) :=
        erealIntegral_log_prod_le hZY.aemeasurable
    _ ≤ A := by
        have hS' (μ) (hμ : μ ∈ S) : SFinite μ :=
          have : IsFiniteMeasure μ := ⟨(hS μ hμ).trans_lt ENNReal.one_lt_top⟩; inferInstance
        have hT' (ν) (hν : ν ∈ T) : SFinite ν :=
          have : IsFiniteMeasure ν := ⟨(hT ν hν).trans_lt ENNReal.one_lt_top⟩; inferInstance
        exact le_iSup₂_of_le _ (hZ.lintegral_div_prod hS' hT' hY.measurable hYQ) le_rfl

/-- **Additivity of the greatest expected logarithm for finite measures.** Let `S` and `T` be sets
of measures of mass at most `1`, and let `P` and `Q` be finite measures. Assume that some e-variable
`Y` for `T` satisfies `∫⁻ Y' / Y ∂Q ≤ Q univ` for every e-variable `Y'` for `T`, as a numeraire
e-variable does. Then the greatest expected logarithm under `P.prod Q`, for the products of a
measure of `S` and a measure of `T`, is the sum of the greatest expected logarithms for `S` and `T`
under the marginals `Q univ • P` and `P univ • Q` of `P.prod Q`. -/
theorem iSup_erealIntegral_log_prod_eq_add_smul (hS : ∀ μ ∈ S, μ univ ≤ 1)
    (hT : ∀ ν ∈ T, ν univ ≤ 1) (P : Measure 𝓧) [IsFiniteMeasure P] {Q : Measure 𝓨}
    [IsFiniteMeasure Q] (hY : IsEVar Y T)
    (hYQ : ∀ ⦃Y' : 𝓨 → ℝ≥0∞⦄, IsEVar Y' T → ∫⁻ y, Y' y / Y y ∂Q ≤ Q univ) :
    ⨆ (Z : 𝓧 × 𝓨 → ℝ≥0∞) (_ : IsEVar Z (image2 Measure.prod S T)),
        erealIntegral (P.prod Q) (fun z ↦ ENNReal.log (Z z)) =
      (⨆ (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S),
          erealIntegral (Q univ • P) (fun x ↦ ENNReal.log (X x))) +
        ⨆ (Y : 𝓨 → ℝ≥0∞) (_ : IsEVar Y T),
          erealIntegral (P univ • Q) (fun y ↦ ENNReal.log (Y y)) := by
  refine le_antisymm (iSup₂_le fun Z hZ ↦ ?_) ?_
  · rcases eq_or_ne (Q univ) 0 with hQ | hQ
    · obtain rfl : Q = 0 := Measure.measure_univ_eq_zero.1 hQ
      simpa using add_nonneg (α := EReal)
        (le_iSup₂_of_le (0 : 𝓧 → ℝ≥0∞) (isEVar_zero (S := S)) le_rfl)
        (le_iSup₂_of_le (0 : 𝓨 → ℝ≥0∞) (isEVar_zero (S := T)) le_rfl)
    -- Normalize `Q`, and multiply `P` by the mass of `Q`.
    have hQ' : Q univ ≠ ∞ := measure_ne_top Q _
    have : IsProbabilityMeasure ((Q univ)⁻¹ • Q) :=
      ⟨by simp [ENNReal.inv_mul_cancel hQ hQ']⟩
    have : IsFiniteMeasure (Q univ • P) := Measure.smul_finite P hQ'
    have hprod : (Q univ • P).prod ((Q univ)⁻¹ • Q) = P.prod Q := by
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        ENNReal.mul_inv_cancel hQ hQ', one_smul]
    have hsnd : (Q univ • P) univ • (Q univ)⁻¹ • Q = P univ • Q := by
      rw [smul_apply, smul_eq_mul, smul_smul, mul_comm (Q univ), mul_assoc,
        ENNReal.mul_inv_cancel hQ hQ', mul_one]
    rw [← hprod, ← hsnd]
    refine erealIntegral_log_prod_le_add hS hT _ hY (fun Y' hY' ↦ ?_) hZ
    rw [lintegral_smul_measure, smul_eq_mul]
    exact (mul_le_mul_right (hYQ hY') _).trans_eq (ENNReal.inv_mul_cancel hQ hQ')
  · simpa [Measure.fst, Measure.snd] using
      iSup_erealIntegral_log_fst_add_snd_le (P.prod Q) S T

/-- **Additivity of the greatest expected logarithm.** Let `S` and `T` be sets of measures of mass
at most `1`, and let `P` and `Q` be probability measures. Assume that some e-variable `Y` for `T`
satisfies `∫⁻ Y' / Y ∂Q ≤ 1` for every e-variable `Y'` for `T`, as a numeraire e-variable does. Then
the greatest expected logarithm under `P.prod Q`, for the products of a measure of `S` and a measure
of `T`, is the sum of the greatest expected logarithms for `S` under `P` and for `T` under `Q`. -/
theorem iSup_erealIntegral_log_prod_eq_add (hS : ∀ μ ∈ S, μ univ ≤ 1) (hT : ∀ ν ∈ T, ν univ ≤ 1)
    (P : Measure 𝓧) [IsProbabilityMeasure P] {Q : Measure 𝓨} [IsProbabilityMeasure Q]
    (hY : IsEVar Y T) (hYQ : ∀ ⦃Y' : 𝓨 → ℝ≥0∞⦄, IsEVar Y' T → ∫⁻ y, Y' y / Y y ∂Q ≤ 1) :
    ⨆ (Z : 𝓧 × 𝓨 → ℝ≥0∞) (_ : IsEVar Z (image2 Measure.prod S T)),
        erealIntegral (P.prod Q) (fun z ↦ ENNReal.log (Z z)) =
      (⨆ (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S), erealIntegral P (fun x ↦ ENNReal.log (X x))) +
        ⨆ (Y : 𝓨 → ℝ≥0∞) (_ : IsEVar Y T), erealIntegral Q (fun y ↦ ENNReal.log (Y y)) := by
  simpa using iSup_erealIntegral_log_prod_eq_add_smul hS hT P (Q := Q) hY (by simpa using hYQ)

end TauCeti
