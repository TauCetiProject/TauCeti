/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.Statistics.EValue.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.WithDensity

/-!
# The alternative and its reverse information projection

Let `S` be a null hypothesis, a set of measures of mass at most `1`, and `P` a finite measure, the
alternative. A numeraire is an e-variable `X` for `S` such that
`∫⁻ Y / X ∂P ≤ P {X ≠ 0 ∧ X ≠ ∞}` for every e-variable `Y` for `S`. The measure with density `X⁻¹`
with respect to `P` is then the reverse information projection of `P` on `S`. This file compares `P`
with this measure.

The results are stated for a function `X` such that `∫⁻ Y / X ∂P ≤ c` for every e-variable `Y`
for `S`, with an arbitrary bound `c`. A numeraire has this property for
`c = P {X ≠ 0 ∧ X ≠ ∞}`.

* `TauCeti.withDensity_inv_univ_le`: the projection has mass at most `c`. So for a numeraire it has
  mass at most `P {X ≠ 0 ∧ X ≠ ∞}`, and in particular at most the mass of `P`.
* `TauCeti.rnDeriv_withDensity_inv`: the density of `P` with respect to the projection is `X`,
  almost everywhere for the projection, and also for `P` if `X` is finite `P`-almost everywhere
  (`TauCeti.rnDeriv_withDensity_inv_of_ae_ne_top`).
* `TauCeti.singularPart_withDensity_inv`: the singular part of `P` with respect to the projection is
  the restriction of `P` to `{X = ∞}`.
* `TauCeti.IsEVar.absolutelyContinuous_withDensity_inv`: if `X` is an e-variable and `P` is
  absolutely continuous with respect to a measure of `S`, then `P` is absolutely continuous with
  respect to the projection. In general this holds if and only if `X` is finite `P`-almost
  everywhere (`MeasureTheory.absolutelyContinuous_withDensity_inv_self_iff`).

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/EValues/RIPr.lean` by Rémy Degenne, declarations `ripr_univ_le_measure_fsupport`,
`absolutelyContinuous_ripr_of_ae_ne_top` and `rnDeriv_ripr`. The results for a function `X` which is
infinite on a set of positive measure are not in that file.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*, Ann.
  Statist. 53 (2025), 1015–1043, arXiv:2402.18810, Section 3.
-/

public section

open MeasureTheory Measure Set
open scoped ENNReal

namespace TauCeti

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {X : 𝓧 → ℝ≥0∞} {S : Set (Measure 𝓧)} {P μ : Measure 𝓧}
  {c : ℝ≥0∞}

/-- If `X` is an e-variable for `S` and `P` is absolutely continuous with respect to a measure of
`S`, then `P` is absolutely continuous with respect to the measure with density `X⁻¹`. -/
theorem IsEVar.absolutelyContinuous_withDensity_inv (hX : IsEVar X S) (hμ : μ ∈ S) (hP : P ≪ μ) :
    P ≪ P.withDensity (fun ω ↦ (X ω)⁻¹) :=
  (absolutelyContinuous_withDensity_inv_self_iff hX.measurable.aemeasurable).2
    (hP.ae_le ((hX.ae_lt_top hμ).mono fun _ hω ↦ hω.ne))

/-- Let `S` be a set of measures of mass at most `1`. If `∫⁻ Y / X ∂P ≤ c` for every e-variable `Y`
for `S`, then the measure with density `X⁻¹` with respect to `P` has mass at most `c`. -/
theorem withDensity_inv_univ_le (hS : ∀ μ ∈ S, μ univ ≤ 1)
    (h : ∀ Y, IsEVar Y S → ∫⁻ ω, Y ω / X ω ∂P ≤ c) :
    P.withDensity (fun ω ↦ (X ω)⁻¹) univ ≤ c := by
  simpa [withDensity_apply] using h 1 (isEVar_one_iff.2 hS)

/-- Let `S` be a set of measures of mass at most `1`. If `∫⁻ Y / X ∂P` is bounded by a finite
constant for every e-variable `Y` for `S`, then the density of `P` with respect to the measure with
density `X⁻¹` is `X`, almost everywhere for this measure. The function `X` may be infinite on a set
of positive measure for `P`. -/
theorem rnDeriv_withDensity_inv (hX : AEMeasurable X P) (hS : ∀ μ ∈ S, μ univ ≤ 1) (hc : c ≠ ∞)
    (h : ∀ Y, IsEVar Y S → ∫⁻ ω, Y ω / X ω ∂P ≤ c) :
    P.rnDeriv (P.withDensity fun ω ↦ (X ω)⁻¹) =ᵐ[P.withDensity fun ω ↦ (X ω)⁻¹] X := by
  have : IsFiniteMeasure (P.withDensity fun ω ↦ (X ω)⁻¹) :=
    ⟨(withDensity_inv_univ_le hS h).trans_lt hc.lt_top⟩
  filter_upwards [rnDeriv_self_withDensity hX.fun_inv] with ω hω
  simpa using hω

/-- Let `S` be a set of measures of mass at most `1`. If `∫⁻ Y / X ∂P` is bounded by a finite
constant for every e-variable `Y` for `S`, and `X` is finite `P`-almost everywhere, then `X` is the
density of `P` with respect to the measure with density `X⁻¹`, `P`-almost everywhere. -/
theorem rnDeriv_withDensity_inv_of_ae_ne_top (hX : AEMeasurable X P) (hS : ∀ μ ∈ S, μ univ ≤ 1)
    (hc : c ≠ ∞) (h : ∀ Y, IsEVar Y S → ∫⁻ ω, Y ω / X ω ∂P ≤ c) (hX_top : ∀ᵐ ω ∂P, X ω ≠ ∞) :
    P.rnDeriv (P.withDensity fun ω ↦ (X ω)⁻¹) =ᵐ[P] X :=
  ((absolutelyContinuous_withDensity_inv_self_iff hX).2 hX_top).ae_eq
    (rnDeriv_withDensity_inv hX hS hc h)

/-- Let `S` be a set of measures of mass at most `1`. If `∫⁻ Y / X ∂P` is bounded by a finite
constant for every e-variable `Y` for `S`, then the singular part of `P` with respect to the measure
with density `X⁻¹` is the restriction of `P` to the set where `X` is infinite. If `X` is an
e-variable for `S`, this set is null for every measure of `S` (`TauCeti.IsEVar.ae_lt_top`). -/
theorem singularPart_withDensity_inv (hX : AEMeasurable X P) (hS : ∀ μ ∈ S, μ univ ≤ 1)
    (hc : c ≠ ∞) (h : ∀ Y, IsEVar Y S → ∫⁻ ω, Y ω / X ω ∂P ≤ c) :
    P.singularPart (P.withDensity fun ω ↦ (X ω)⁻¹) = P.restrict {ω | X ω = ∞} := by
  have : IsFiniteMeasure (P.withDensity fun ω ↦ (X ω)⁻¹) :=
    ⟨(withDensity_inv_univ_le hS h).trans_lt hc.lt_top⟩
  simpa using singularPart_self_withDensity hX.fun_inv
    (ae_ne_top_of_sigmaFinite_withDensity hX.fun_inv)

end TauCeti
