/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Statistics.EValue.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The alternative and its reverse information projection

Let `S` be a null hypothesis, a set of measures of mass at most `1`, and `P` a finite measure, the
alternative. A numeraire is an e-variable `X` for `S` such that
`∫⁻ Y / X ∂P ≤ P {X ≠ 0 ∧ X ≠ ∞}` for every e-variable `Y` for `S`. The measure with density `X⁻¹`
with respect to `P` is then the reverse information projection of `P` on `S`. This file compares `P`
with this measure.

* `TauCeti.withDensity_inv_univ_le`: if `∫⁻ Y / X ∂P ≤ c` for every e-variable `Y` for `S`, the
  measure with density `X⁻¹` has mass at most `c`. This holds for every function `X` and every `c`
  in `[0, ∞]`. For a numeraire, `c = P {X ≠ 0 ∧ X ≠ ∞}`, so the mass of the projection is at most
  the mass of `P`.
* `TauCeti.IsEVar.absolutelyContinuous_withDensity_inv`: if `X` is an e-variable and `P` vanishes
  on the measurable sets which are null for all the measures of `S`, then `P` is absolutely
  continuous with respect to the measure with density `X⁻¹`. This does not use the bound on ratios.
  In general the absolute continuity holds if and only if `X` is finite `P`-almost everywhere
  (`MeasureTheory.absolutelyContinuous_self_withDensity_inv_iff`).

The Lebesgue decomposition of `P` with respect to the projection does not depend on `S`. It is given
by results on arbitrary `P`-almost everywhere measurable functions `X`, which use neither the
e-variable condition nor the bound on ratios. For a numeraire, the first result above shows that the
projection is a finite measure. Then `X` is nonzero `P`-almost everywhere
(`MeasureTheory.ae_ne_top_of_sigmaFinite_withDensity`, for the density `X⁻¹`), and these results
apply:

* the density of `P` with respect to the projection is `X`, almost everywhere for the projection
  (`MeasureTheory.Measure.rnDeriv_self_withDensity_inv`), and also `P`-almost everywhere if `X` is
  finite `P`-almost everywhere
  (`MeasureTheory.Measure.rnDeriv_self_withDensity_inv_of_ae_ne_top`);
* the singular part of `P` with respect to the projection is the restriction of `P` to `{X = ∞}`
  (`MeasureTheory.Measure.singularPart_self_withDensity_inv`).

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/EValues/RIPr.lean` by Rémy Degenne, declarations `ripr_univ_le_measure_fsupport` and
`absolutelyContinuous_ripr_of_ae_ne_top`. The declaration `rnDeriv_ripr` of that file is a case of
`MeasureTheory.Measure.rnDeriv_self_withDensity_inv_of_ae_ne_top`.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*, Ann.
  Statist. 53 (2025), 1015–1043, arXiv:2402.18810, Section 3.
-/

public section

open MeasureTheory Measure Set
open scoped ENNReal

namespace TauCeti

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {X : 𝓧 → ℝ≥0∞} {S : Set (Measure 𝓧)} {P : Measure 𝓧}
  {c : ℝ≥0∞}

/-- If `X` is an e-variable for `S` and `P` vanishes on the measurable sets which are null for all
the measures of `S`, then `P` is absolutely continuous with respect to the measure with density
`X⁻¹`. The condition on `P` holds if `P` is absolutely continuous with respect to a measure of
`S`. -/
theorem IsEVar.absolutelyContinuous_withDensity_inv (hX : IsEVar X S)
    (hP : ∀ N, MeasurableSet N → (∀ μ ∈ S, μ N = 0) → P N = 0) :
    P ≪ P.withDensity (fun ω ↦ (X ω)⁻¹) := by
  refine (absolutelyContinuous_self_withDensity_inv_iff hX.measurable.aemeasurable).2
    (ae_iff.2 ?_)
  simp only [ne_eq, not_not]
  exact hP _ (hX.measurable (measurableSet_singleton ∞)) fun μ hμ ↦ by
    simpa [ae_iff] using hX.ae_lt_top hμ

/-- Let `S` be a set of measures of mass at most `1`. If `∫⁻ Y / X ∂P ≤ c` for every e-variable `Y`
for `S`, then the measure with density `X⁻¹` with respect to `P` has mass at most `c`. -/
theorem withDensity_inv_univ_le (hS : ∀ μ ∈ S, μ univ ≤ 1)
    (h : ∀ Y, IsEVar Y S → ∫⁻ ω, Y ω / X ω ∂P ≤ c) :
    P.withDensity (fun ω ↦ (X ω)⁻¹) univ ≤ c := by
  simpa [withDensity_apply] using h 1 (isEVar_one_iff.2 hS)

end TauCeti
