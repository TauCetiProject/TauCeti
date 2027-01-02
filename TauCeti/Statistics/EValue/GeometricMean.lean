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
import TauCeti.MeasureTheory.Integral.EReal.Log.GeometricMean
import TauCeti.Statistics.EValue.Product

/-!
# Geometric means of an e-variable for two independent observations

Let `S` and `T` be sets of measures of mass at most `1` on `𝓧` and on `𝓨`, the null hypotheses for
two observations, and let `Z` be an e-variable for the set of the products `μ.prod ν` with `μ ∈ S`
and `ν ∈ T`. For a probability measure `Q` on `𝓨`, the alternative for the second observation, the
geometric mean `x ↦ exp (∫ log Z (x, y) ∂Q)` is, up to a constant factor, an e-variable for `S`. The
factor is `exp (-b)`, where `b` is an upper bound for the maximal expected logarithm
`MeasureTheory.Measure.maxEVarUtility Q T .log` of an e-variable for `T`.

So the expected logarithm of `Z` for the product of two probability alternatives is at most the sum
of the maximal expected logarithms for each observation. For finite alternatives, each term of the
sum is multiplied by the mass of the other alternative. These bounds are proved in
`TauCeti.Statistics.EValue.Utility.Product`. Nothing is assumed about the existence of an optimal
e-variable for `S` or for `T`, and the maximal expected logarithms may be infinite.

## Main statements

* `TauCeti.IsEVar.exp_neg_mul_exp_erealIntegral_log`: the geometric mean in the second variable of
  an e-variable for the products is, up to a constant factor, an e-variable for `S`.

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
measures are s-finite, and let `b` be an upper bound for the maximal expected logarithm of an
e-variable for `T`, under a probability measure `Q`. Then `exp (-b)` times the geometric mean of
`Z (x, ·)` for `Q` is an e-variable for `S`. -/
theorem IsEVar.exp_neg_mul_exp_erealIntegral_log (hZ : IsEVar Z (image2 Measure.prod S T))
    (hS : ∀ μ ∈ S, SFinite μ) (hT : ∀ ν ∈ T, SFinite ν) {Q : Measure 𝓨} [IsProbabilityMeasure Q]
    {b : EReal} (hb : Q.maxEVarUtility T .log ≤ b) :
    IsEVar (fun x ↦ EReal.exp (-b) *
      EReal.exp (erealIntegral Q (fun y ↦ ENNReal.log (Z (x, y))))) S := by
  have hZm := hZ.measurable
  have hG : Measurable fun x ↦ EReal.exp (erealIntegral Q (fun y ↦ ENNReal.log (Z (x, y)))) :=
    hZm.ennreal_log.erealIntegral_prod_right'.ereal_exp
  refine ⟨by fun_prop, fun μ hμ ↦ ?_⟩
  have := hS μ hμ
  have hZμ := hZ.lintegral_prod_left hμ hT
  have hZb : erealIntegral Q (fun y ↦ ENNReal.log (∫⁻ x, Z (x, y) ∂μ)) ≤ b := by
    simpa only [EVarUtility.log_apply] using (hZμ.erealIntegral_le_maxEVarUtility Q .log).trans hb
  rw [lintegral_const_mul _ hG]
  calc EReal.exp (-b) * ∫⁻ x, EReal.exp (erealIntegral Q (fun y ↦ ENNReal.log (Z (x, y)))) ∂μ
    _ ≤ EReal.exp (-b) * EReal.exp b := by
      gcongr
      exact (lintegral_exp_erealIntegral_log_le hZm.aemeasurable).trans (EReal.exp_monotone hZb)
    _ ≤ 1 := by
      rw [← EReal.exp_add, ← EReal.exp_zero, EReal.exp_le_exp_iff, add_comm, ← sub_eq_add_neg]
      exact EReal.sub_self_le_zero

end TauCeti
