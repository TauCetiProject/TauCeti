/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.Basic
public import TauCeti.NumberTheory.LocalField.Units.FormMeasure
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.Haar.Basic

/-!
# Convergence factors for the finite ideles

At a place `v` with finite residue field of cardinality `N v`, the restricting subgroup
in the finite ideles is the group of units of the completed integer ring. With additive
volume one on this ring, the form measure `|dx/x|` gives this subgroup mass `1 - (N v)⁻¹`.
When all residue fields are finite, rescaling these measures satisfies the cofinite unit-mass
condition of `TauCeti.restrictedHaar` exactly when the scalars agree cofinitely with
`(1 - (N v)⁻¹)⁻¹`. In particular no constant family works if there are infinitely many places
and the base has finite quotients. For countably many places, the corrected masses multiply
to the normalized Haar mass of any box with integral-unit factors outside a finite set, by
`TauCeti.FiniteAdeleRing.haarMeasure_preimage_box` and `TauCeti.unitsHaar_eq_smul_unitsFormMeasure`.

This applies `TauCeti.unitsFormMeasure_unitFiltration_zero` and the obstruction for densities
on the additive fields in `TauCeti.not_eventually_smul_withDensity_setOf_valuation_eq_one`
to the multiplicative groups themselves. For the normalization see Z. Rosengarten,
*Tamagawa numbers and other invariants of pseudo-reductive groups over global function fields*,
§1, p. 2, and A. Borel, *Some finiteness properties of adele groups over number fields*,
§5.5, p. 21.
-/

public section

open MeasureTheory Measure Filter TauCeti IsDedekindDomain
open scoped ENNReal

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace IsDedekindDomain.HeightOneSpectrum

variable (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)]
  [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]

/-- At a place `v` with finite residue field, the mass of the local restricting subgroup under
`|dx/x|` with additive volume one on `𝒪_v` is `1 - (N v)⁻¹`, where `N v` is the residue-field
cardinality, the absolute norm of the prime ideal. -/
@[simp]
theorem unitsFormMeasure_units_adicCompletionIntegers :
    unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K))
      (Submonoid.ofClass (v.adicCompletionIntegers K)).units =
        1 - (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹ := by
  simpa [← v.units_adicCompletionIntegers_eq_unitFiltration_zero,
    v.natCard_residueField_adicCompletion_eq_absNorm] using
    unitsFormMeasure_unitFiltration_zero (localAddHaar (v.adicCompletion K))

/-- At a place with finite residue field, the normalized Haar measure on `K_vˣ` is `|dx/x|`
multiplied by the local Euler factor at `s = 1`. -/
theorem unitsHaar_adicCompletion_eq_smul_unitsFormMeasure :
    unitsHaar (v.adicCompletion K) = (1 - (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹)⁻¹ •
      unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K)) := by
  simpa only [v.natCard_residueField_adicCompletion_eq_absNorm] using
    unitsHaar_eq_smul_unitsFormMeasure _ (localAddHaar_integer (v.adicCompletion K))

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.FiniteAdeleRing

open IsDedekindDomain.FiniteAdeleRing

variable (R K) [∀ v : HeightOneSpectrum R, MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum R, BorelSpace (v.adicCompletion K)]

/-- **The convergence factors are forced outside finitely many places.** For finite residue
fields at every place, rescaled form measures satisfy the unit-mass hypothesis of `restrictedHaar`
exactly when the scalars agree cofinitely with `(1 - (N v)⁻¹)⁻¹`, where `N v` is the
residue-field cardinality. -/
theorem eventually_smul_unitsFormMeasure_eq_one_iff
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] (c : HeightOneSpectrum R → ℝ≥0∞) :
    (∀ᶠ v in cofinite, (c v • unitsFormMeasure (v.adicCompletion K)
      (localAddHaar (v.adicCompletion K))) (Submonoid.ofClass (v.adicCompletionIntegers K)).units =
        1) ↔ ∀ᶠ v in cofinite, c v = (1 - (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹)⁻¹ := by
  simpa only [HeightOneSpectrum.units_adicCompletionIntegers_eq_unitFiltration_zero,
    HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm] using
    TauCeti.eventually_smul_unitsFormMeasure_eq_one_iff
      (fun v : HeightOneSpectrum R ↦ localAddHaar (v.adicCompletion K))
      (fun _ ↦ localAddHaar_integer _) c

/-- With finite quotients and infinitely many places, no single scalar, in particular not `1`,
normalizes the form measures for a restricted Haar product on the finite ideles. -/
theorem not_eventually_smul_unitsFormMeasure_eq_one [Ring.HasFiniteQuotients R]
    [Infinite (HeightOneSpectrum R)] (c : ℝ≥0∞) :
    ¬ ∀ᶠ v : HeightOneSpectrum R in cofinite,
      (c • unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K)))
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units = 1 := by
  simp only [HeightOneSpectrum.units_adicCompletionIntegers_eq_unitFiltration_zero]
  refine TauCeti.not_eventually_smul_unitsFormMeasure_eq_one
    (fun v : HeightOneSpectrum R ↦ localAddHaar (v.adicCompletion K))
    (fun _ ↦ localAddHaar_integer _) (fun n ↦ ?_) c
  simp only [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm]
  exact (Ring.HasFiniteQuotients.finite_absNorm_eq n).preimage
    HeightOneSpectrum.asIdeal_injective.injOn

/-- For countably many places with finite residue fields, a box equal to `𝒪_vˣ` outside a
finite set has normalized Haar mass the product of its corrected form masses. All but finitely
many corrected factors are one. -/
theorem haarMeasure_preimage_box_eq_finprod_unitsFormMeasure [Countable (HeightOneSpectrum R)]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    {C : ∀ v : HeightOneSpectrum R, Set (v.adicCompletion K)ˣ}
    (hC : ∀ᶠ v in cofinite, C v = (Submonoid.ofClass (v.adicCompletionIntegers K)).units) :
    haarMeasure (integralUnitsPositiveCompacts R K)
        (unitsContinuousMulEquiv R K ⁻¹' RestrictedProduct.box C) =
      ∏ᶠ v, (1 - (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹)⁻¹ *
        unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K)) (C v) := by
  rw [haarMeasure_preimage_box R K hC]
  refine finprod_congr fun v ↦ ?_
  rw [v.unitsHaar_adicCompletion_eq_smul_unitsFormMeasure, smul_apply, smul_eq_mul]

end TauCeti.FiniteAdeleRing
