/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.GaussValuation
public import TauCeti.RingTheory.Valuation.Continuous.Valued

import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UnitBall

/-!
# The unit Gauss valuation on the Tate algebra and comparison with the Gauss norm

Over an ultrametric normed field `K` (equipped with the valuation `NormedField.toValued`), the
trivial-weight restricted power-series ring `K⟨T₁, …, Tₙ⟩` carries the unit Gauss valuation
`TauCeti.Huber.unitGaussValuation n K`, defined as the unit-radius
`TauCeti.Huber.weightedGaussValuation` extending `NormedField.valuation` and taking values in `ℝ≥0`.

This file defines `TauCeti.Huber.unitGaussValuation`, identifies its real value with the Gauss norm
`MvPowerSeries.gaussNorm` transported across `TauCeti.Huber.restrictedMvPowerSeriesGaussEquiv`, and
characterizes the elements of `unitGaussValuation` at most `1` as the integral subring
`weightedSubring` (in particular, every power-bounded element of `K⟨T₁, …, Tₙ⟩` has unit Gauss
valuation at most `1` via `TauCeti.Huber.weightedSubring_powerBoundedSubring_eq`).

## Main definitions

* `TauCeti.Huber.unitGaussValuation`: the unit-radius Gauss valuation `K⟨T₁, …, Tₙ⟩ → ℝ≥0`,
  defined as the unit-radius `TauCeti.Huber.weightedGaussValuation` of `NormedField.valuation`.

## Main results

* `TauCeti.Huber.unitGaussValuation_def`, `TauCeti.Huber.isContinuous_unitGaussValuation`,
  `TauCeti.Huber.unitGaussValuation_weightedC`, `TauCeti.Huber.unitGaussValuation_weightedX`, and
  `TauCeti.Huber.unitGaussValuation_monomial`: continuity and values on generators and monomials.
* `TauCeti.Huber.nnNorm_coeff_le_unitGaussValuation`,
  `TauCeti.Huber.exists_nnNorm_coeff_eq_unitGaussValuation`,
  `TauCeti.Huber.unitGaussValuation_le_iff`, and `TauCeti.Huber.unitGaussValuation_lt_iff`:
  coefficientwise characterization of `unitGaussValuation`.
* `TauCeti.Huber.coe_unitGaussValuation_eq_norm`, `TauCeti.Huber.coe_unitGaussValuation`,
  `TauCeti.Huber.unitGaussValuation_eq_zero_iff`, and
  `TauCeti.Huber.exists_units_unitGaussValuation_mul_weightedC_eq_one`: identification with the
  Gauss norm and scalar normalization.
* `TauCeti.Huber.unitGaussValuation_le_one_iff_mem_weightedSubring` and
  `TauCeti.Huber.unitGaussValuation_le_one_of_mem_powerBoundedSubring`: elements of unit Gauss
  valuation at most `1` and power-bounded elements.
* `TauCeti.Huber.isTopologicallyNilpotent_iff_unitGaussValuation_lt_one`: over a nontrivially
  normed field, the topologically nilpotent elements are those of unit Gauss valuation less than
  `1`.

## References

* S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis*, §5.1.1.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Remark and Definition 5.48 and
  Example 7.57.
-/

public section

namespace TauCeti.Huber

open scoped NNReal NormedField

section UnitGaussValuation

variable (n : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- **The unit Gauss valuation on `K⟨T₁, …, Tₙ⟩`**, sending `f = ∑_ν a_ν T^ν` to `max_ν ‖a_ν‖₊`. -/
noncomputable def unitGaussValuation :
    Valuation
      (weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight)
      ℝ≥0 :=
  weightedGaussValuation n (v := NormedField.valuation (K := K))
    isContinuous_normedField_valuation

/-- Unfolding equation bridging `unitGaussValuation` to `weightedGaussValuation`. -/
theorem unitGaussValuation_def :
    unitGaussValuation n K =
      weightedGaussValuation n (v := NormedField.valuation (K := K))
        isContinuous_normedField_valuation :=
  (rfl)

/-- **The unit Gauss valuation is continuous.** -/
theorem isContinuous_unitGaussValuation :
    (unitGaussValuation n K).IsContinuous := by
  rw [unitGaussValuation_def]
  exact isContinuous_weightedGaussValuation _

section Generators

variable {n K}

/-- On constants, the unit Gauss valuation is the `‖·‖₊` norm. -/
@[simp]
theorem unitGaussValuation_weightedC (a : K) :
    unitGaussValuation n K
      (weightedC (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight a) = ‖a‖₊ := by
  rw [unitGaussValuation_def, weightedGaussValuation_weightedC, NormedField.valuation_apply]

/-- Every coordinate variable `Xᵢ` has unit Gauss valuation `1`. -/
@[simp]
theorem unitGaussValuation_weightedX (i : Fin n) :
    unitGaussValuation n K
      (weightedX (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight i) = 1 := by
  rw [unitGaussValuation_def, weightedGaussValuation_weightedX]

/-- Each monomial `a X^ν` has unit Gauss valuation `‖a‖₊`. -/
@[simp]
theorem unitGaussValuation_monomial (ν : Fin n →₀ ℕ) (a : K) :
    unitGaussValuation n K
      (weightedPolynomialHom (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
        (MvPolynomial.monomial ν a)) = ‖a‖₊ := by
  rw [unitGaussValuation_def, weightedGaussValuation_monomial, NormedField.valuation_apply]

end Generators

section Coefficients

variable {n K}

/-- Every coefficient of `f` has `‖·‖₊` at most `unitGaussValuation n K f`. -/
theorem nnNorm_coeff_le_unitGaussValuation
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight)
    (ν : Fin n →₀ ℕ) :
    ‖MvPowerSeries.coeff ν (f : MvPowerSeries (Fin n) K)‖₊ ≤ unitGaussValuation n K f := by
  rw [unitGaussValuation_def, ← NormedField.valuation_apply (K := K)]
  exact coeff_le_weightedGaussValuation _ f ν

/-- The unit Gauss valuation is attained by the `‖·‖₊` of some coefficient. -/
theorem exists_nnNorm_coeff_eq_unitGaussValuation
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight} :
    ∃ ν, ‖MvPowerSeries.coeff ν (f : MvPowerSeries (Fin n) K)‖₊ = unitGaussValuation n K f := by
  rw [unitGaussValuation_def]
  simpa only [NormedField.valuation_apply] using
    exists_coeff_eq_weightedGaussValuation (v := NormedField.valuation (K := K))
      isContinuous_normedField_valuation (f := f)

/-- `unitGaussValuation n K f ≤ r` holds if and only if every coefficient of `f` has `‖·‖₊` at most
`r`. -/
theorem unitGaussValuation_le_iff
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight}
    {r : ℝ≥0} :
    unitGaussValuation n K f ≤ r ↔
      ∀ ν, ‖MvPowerSeries.coeff ν (f : MvPowerSeries (Fin n) K)‖₊ ≤ r := by
  rw [unitGaussValuation_def, weightedGaussValuation_le_iff]
  simp only [NormedField.valuation_apply]

/-- Because `unitGaussValuation` is attained, `unitGaussValuation n K f < r` holds if and only if
every coefficient of `f` has `‖·‖₊` strictly less than `r`. -/
theorem unitGaussValuation_lt_iff
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight}
    {r : ℝ≥0} :
    unitGaussValuation n K f < r ↔
      ∀ ν, ‖MvPowerSeries.coeff ν (f : MvPowerSeries (Fin n) K)‖₊ < r := by
  rw [unitGaussValuation_def, weightedGaussValuation_lt_iff]
  simp only [NormedField.valuation_apply]

end Coefficients

variable {K} in
/-- The unit Gauss valuation has real value equal to the Gauss norm of
`restrictedMvPowerSeriesGaussEquiv f`. -/
theorem coe_unitGaussValuation_eq_norm
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (unitGaussValuation n K f : ℝ) =
      ‖restrictedMvPowerSeriesGaussEquiv f‖ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ν, hν⟩ := exists_nnNorm_coeff_eq_unitGaussValuation (f := f)
    rw [← hν, coe_nnNorm, ← coe_restrictedMvPowerSeriesGaussEquiv]
    exact MvPowerSeries.norm_coeff_le_norm (restrictedMvPowerSeriesGaussEquiv f) ν
  · obtain ⟨ν, hν⟩ := MvPowerSeries.exists_norm_coeff_eq_norm
      (restrictedMvPowerSeriesGaussEquiv f)
    rw [← hν, coe_restrictedMvPowerSeriesGaussEquiv, ← coe_nnNorm]
    exact NNReal.coe_le_coe.mpr (nnNorm_coeff_le_unitGaussValuation f ν)

/-- **The unit Gauss valuation coerces to Mathlib's unit-radius `MvPowerSeries.gaussNorm`.** -/
theorem coe_unitGaussValuation
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (unitGaussValuation n K f : ℝ) =
      MvPowerSeries.gaussNorm norm (fun _ : Fin n ↦ (1 : ℝ)) (f : MvPowerSeries (Fin n) K) := by
  rw [coe_unitGaussValuation_eq_norm, MvPowerSeries.norm_eq_gaussNorm,
    coe_restrictedMvPowerSeriesGaussEquiv]

/-- The unit Gauss valuation vanishes only on the zero series. -/
@[simp]
theorem unitGaussValuation_eq_zero_iff
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight} :
    unitGaussValuation n K f = 0 ↔ f = 0 := by
  rw [unitGaussValuation_def, weightedGaussValuation_eq_zero_iff]
  simp only [NormedField.valuation_apply, nnNorm_eq_zero]
  exact ⟨fun h ↦ Subtype.ext (MvPowerSeries.ext fun ν ↦ by simp [h ν]), fun h ν ↦ by simp [h]⟩

variable {n K} in
/-- Every nonzero restricted power series `s` over an ultrametric normed field can be rescaled by
a scalar unit `c : Kˣ` to have unit Gauss valuation `1`, dividing the unit Gauss valuation of
every series by `unitGaussValuation n K s`. -/
theorem exists_units_unitGaussValuation_mul_weightedC_eq_one
    {s : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight}
    (hs : s ≠ 0) :
    ∃ c : Kˣ,
      unitGaussValuation n K (s * weightedC _ isWeightFamily_one_weight (c : K)) = 1 ∧
        ∀ t : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight,
          unitGaussValuation n K (t * weightedC _ isWeightFamily_one_weight (c : K)) =
            unitGaussValuation n K t / unitGaussValuation n K s := by
  have hs_pos : 0 < unitGaussValuation n K s :=
    pos_iff_ne_zero.mpr (mt (unitGaussValuation_eq_zero_iff n K).mp hs)
  obtain ⟨ν, hν⟩ := exists_nnNorm_coeff_eq_unitGaussValuation (f := s)
  set a : K := MvPowerSeries.coeff ν (s : MvPowerSeries (Fin n) K)
  have ha0 : a ≠ 0 := nnNorm_pos.mp (hν.symm ▸ hs_pos)
  refine ⟨Units.mk0 a⁻¹ (inv_ne_zero ha0), ?_, fun t ↦ ?_⟩
  · simp [hν, mul_inv_cancel₀ hs_pos.ne']
  · simp [hν, div_eq_mul_inv]

/-- A series has unit Gauss valuation at most `1` if and only if it lies in `K°⟨T₁, …, Tₙ⟩`. -/
theorem unitGaussValuation_le_one_iff_mem_weightedSubring
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight} :
    unitGaussValuation n K f ≤ 1 ↔
      f ∈ weightedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
        (powerBoundedSubring K) := by
  rw [unitGaussValuation_le_iff, mem_weightedSubring, mem_weightedNhd]
  refine forall_congr' fun ν ↦ ?_
  rw [weightMul_one_weight, Subring.mem_toAddSubgroup, mem_powerBoundedSubring,
    isPowerBounded_iff_norm_le_one, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]

variable {n K} in
/-- **The unit Gauss valuation is at most `1` on power-bounded series.** -/
theorem unitGaussValuation_le_one_of_mem_powerBoundedSubring
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight}
    (hf : f ∈ powerBoundedSubring
      (weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight)) :
    unitGaussValuation n K f ≤ 1 :=
  (unitGaussValuation_le_one_iff_mem_weightedSubring n K).mpr
    (weightedSubring_powerBoundedSubring_eq (K := K) n ▸ hf)

end UnitGaussValuation

section Nontrivial

variable {n : ℕ} {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- **The topologically nilpotent elements of `K⟨T₁, …, Tₙ⟩` are the series of unit Gauss
valuation less than `1`**, over a nontrivially normed ultrametric field `K`. -/
theorem isTopologicallyNilpotent_iff_unitGaussValuation_lt_one
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight} :
    IsTopologicallyNilpotent f ↔ unitGaussValuation n K f < 1 := by
  rw [← isTopologicallyNilpotent_ringEquiv_iff restrictedMvPowerSeriesGaussEquiv
      continuous_restrictedMvPowerSeriesGaussEquiv
      continuous_restrictedMvPowerSeriesGaussEquiv_symm,
    TauCeti.MvPowerSeries.isTopologicallyNilpotent_iff_norm_lt_one, ← NNReal.coe_lt_coe,
    coe_unitGaussValuation_eq_norm, NNReal.coe_one]

end Nontrivial

end TauCeti.Huber
