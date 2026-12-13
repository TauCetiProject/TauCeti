/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.Basic
public import TauCeti.NumberTheory.LocalField.Units.FormMeasure
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard

/-!
# Convergence factors for the finite ideles

The restricting subgroup in the finite ideles is the group of units of the completed
integer ring. With additive volume one on this ring, the form measure `|dx/x|` gives this
subgroup mass `1 - (N v)⁻¹`. Rescaling these measures satisfies the cofinite unit-mass
condition of `TauCeti.restrictedHaar` exactly when the scalars agree cofinitely with
`(1 - (N v)⁻¹)⁻¹`.
In particular no constant family works if there are infinitely many places and the base
has finite quotients.

This applies `TauCeti.unitsFormMeasure_unitFiltration_zero` and the obstruction for densities
on the additive fields in `TauCeti.not_eventually_smul_withDensity_setOf_valuation_eq_one`
to the multiplicative groups themselves. For the normalization see Z. Rosengarten,
*Tamagawa numbers and other invariants of pseudo-reductive groups over global function fields*,
§1, p. 2, and A. Borel, *Some finiteness properties of adele groups over number fields*,
§5.5, p. 21.
-/

public section

open MeasureTheory Measure Filter TauCeti ValuativeRel
open scoped ENNReal

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The mass of the local restricting subgroup under `|dx/x|` with additive volume one on
`𝒪_v`. The residue cardinality is the absolute norm of the prime ideal. -/
@[simp]
theorem HeightOneSpectrum.unitsFormMeasure_units_adicCompletionIntegers
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)]
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)] :
    unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K))
      (Submonoid.ofClass (v.adicCompletionIntegers K)).units =
        1 - (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹ := by
  rw [v.units_adicCompletionIntegers_eq_unitFiltration_zero,
    unitsFormMeasure_unitFiltration_zero, localAddHaar_integer, mul_one,
    v.natCard_residueField_adicCompletion_eq_absNorm]

namespace FiniteAdeleRing

variable (R K) [∀ v : HeightOneSpectrum R, MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum R, BorelSpace (v.adicCompletion K)]

/-- **The convergence factors are forced outside finitely many places.** A family of
rescalings of the form measures satisfies the unit-mass hypothesis of `restrictedHaar`
exactly when the scalars agree cofinitely with the Euler factors at `s = 1`. -/
theorem eventually_smul_unitsFormMeasure_eq_one_iff
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] (c : HeightOneSpectrum R → ℝ≥0∞) :
    (∀ᶠ v in cofinite, (c v • unitsFormMeasure (v.adicCompletion K)
      (localAddHaar (v.adicCompletion K))) (Submonoid.ofClass (v.adicCompletionIntegers K)).units =
        1) ↔ ∀ᶠ v in cofinite, c v = (1 - (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹)⁻¹ := by
  refine eventually_congr (.of_forall fun v ↦ ?_)
  rw [smul_apply, smul_eq_mul, v.unitsFormMeasure_units_adicCompletionIntegers]
  refine ⟨ENNReal.eq_inv_of_mul_eq_one_left, fun h ↦ ?_⟩
  rw [h, ← v.natCard_residueField_adicCompletion_eq_absNorm (K := K)]
  exact ENNReal.inv_mul_cancel (one_sub_inv_natCard_residueField_ne_zero _)
    (ENNReal.sub_ne_top ENNReal.one_ne_top)

/-- No single scalar, in particular not `1`, normalizes the form measures on the local
multiplicative groups for a restricted Haar product on the finite ideles. -/
theorem not_eventually_smul_unitsFormMeasure_eq_one [Ring.HasFiniteQuotients R]
    [Infinite (HeightOneSpectrum R)] (c : ℝ≥0∞) :
    ¬ ∀ᶠ v : HeightOneSpectrum R in cofinite,
      (c • unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K)))
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units = 1 := by
  have hq (n : ℕ) : {v : HeightOneSpectrum R | Nat.card 𝓀[v.adicCompletion K] = n}.Finite := by
    simp only [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm]
    exact (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n).subset
      fun _ h ↦ le_of_eq h
  intro h
  apply not_eventually_smul_withDensity_setOf_valuation_eq_one
    (fun v : HeightOneSpectrum R ↦ localAddHaar (v.adicCompletion K))
    (fun _ ↦ localAddHaar_integer _) hq c
  filter_upwards [h] with v hv
  simpa only [smul_apply, v.units_adicCompletionIntegers_eq_unitFiltration_zero,
    unitsFormMeasure_apply, image_unitFiltration_zero] using hv

end FiniteAdeleRing

end IsDedekindDomain
