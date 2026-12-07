/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits

/-!
# Reduction of an integral finite idele

An everywhere-integral finite idele has a unit component in each completed valuation ring.
Reducing that component gives the homomorphism through which tame local characters are read.
-/

public section

open scoped WithZero

namespace IsDedekindDomain.HeightOneSpectrum

open FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- Reduce the component of an everywhere-integral finite idele at `v` to a residue-field unit. -/
noncomputable def integralUnitsReduction (v : HeightOneSpectrum R) :
    integralUnits R K →* (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ :=
  (v.adicCompletionIntegers K).unitGroupToResidueFieldUnits.comp
    (((unitsProj K v).comp (integralUnits R K).subtype).codRestrict
      (v.adicCompletionIntegers K).unitGroup fun x ↦ by
        apply (Valuation.mem_unitGroup_iff _ Valued.v _).2
        simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, coe_unitsProj_apply] using
          mem_integralUnits_iff.1 x.property v)

/-- Reduction of an integral finite idele is reduction of its local unit component. -/
theorem integralUnitsReduction_eq_of_unitsProj_eq (v : HeightOneSpectrum R)
    (x : integralUnits R K) (u : (v.adicCompletionIntegers K).unitGroup)
    (hu : unitsProj K v x = (u : (v.adicCompletion K)ˣ)) :
    integralUnitsReduction v x = (v.adicCompletionIntegers K).unitGroupToResidueFieldUnits u := by
  rw [integralUnitsReduction, MonoidHom.comp_apply]
  exact congrArg _ (Subtype.ext hu)

/-- An integral finite idele reduces to one at `v` exactly when its component is a
principal unit. -/
theorem integralUnitsReduction_eq_one_iff (v : HeightOneSpectrum R) (x : integralUnits R K) :
    v.integralUnitsReduction x = 1 ↔
      Valued.v (((unitsProj K v x : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) < 1 := by
  simp only [integralUnitsReduction, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    ValuationSubring.ker_unitGroupToResidueFieldUnits, Subgroup.mem_comap,
    ValuationSubring.mem_principalUnitGroup_iff, Subgroup.coe_subtype]
  exact (Valuation.isEquiv_valuation_valuationSubring
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)).symm.lt_one_iff_lt_one

/-- At the embedding place, reduction of a local integral unit is its local residue. -/
@[simp]
theorem integralUnitsReduction_integralUnitsOfAdicCompletion (v : HeightOneSpectrum R)
    (u : (v.adicCompletionIntegers K).unitGroup) :
    v.integralUnitsReduction (integralUnitsOfAdicCompletion K v u) =
      (v.adicCompletionIntegers K).unitGroupToResidueFieldUnits u :=
  v.integralUnitsReduction_eq_of_unitsProj_eq _ u (by
    rw [coe_integralUnitsOfAdicCompletion, unitsProj_unitsOfAdicCompletion])

/-- An embedded local integral unit has trivial reduction away from the embedding place. -/
theorem integralUnitsReduction_integralUnitsOfAdicCompletion_of_ne {w v : HeightOneSpectrum R}
    (h : w ≠ v) (u : (v.adicCompletionIntegers K).unitGroup) :
    w.integralUnitsReduction (integralUnitsOfAdicCompletion K v u) = 1 := by
  rw [w.integralUnitsReduction_eq_of_unitsProj_eq _ 1 (by
    rw [coe_integralUnitsOfAdicCompletion, unitsProj_unitsOfAdicCompletion_of_ne h]
    rfl), map_one]

/-- Every unit in the residue field is the reduction of an integral finite idele. -/
theorem integralUnitsReduction_surjective (v : HeightOneSpectrum R) :
    Function.Surjective (integralUnitsReduction (K := K) v) := by
  intro a
  obtain ⟨u, rfl⟩ := (v.adicCompletionIntegers K).surjective_unitGroupToResidueFieldUnits a
  have hu : Valued.v ((u : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 :=
    (Valuation.mem_unitGroup_iff _ Valued.v _).1 u.property
  obtain ⟨x, hx, hxu⟩ := (image_unitsProj_integralUnits (K := K) v).ge hu
  exact ⟨⟨x, hx⟩, integralUnitsReduction_eq_of_unitsProj_eq v ⟨x, hx⟩ u hxu⟩

/-- Reducing the projection of an integral adelic unit gives the residue unit of the
corresponding integral idele. -/
theorem residue_integralProj_units (v : HeightOneSpectrum R)
    (u : (integralAdeles R K)ˣ) (x : integralUnits R K)
    (hx : Units.map (integralAdeles R K).val.toRingHom u = (x : (FiniteAdeleRing R K)ˣ)) :
    IsLocalRing.residue _ (integralProj K v (u : integralAdeles R K)) =
      (v.integralUnitsReduction x : IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  let t := Units.map (integralProj K v).toMonoidHom u
  let s := (v.adicCompletionIntegers K).unitGroupMulEquiv.symm t
  have hp : unitsProj K v x = (s : (v.adicCompletion K)ˣ) := by
    rw [← hx]
    apply Units.ext
    simp [s, t, coe_unitsProj_apply]
  rw [v.integralUnitsReduction_eq_of_unitsProj_eq x s hp,
    ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, MulEquiv.apply_symm_apply]
  exact (congrArg (IsLocalRing.residue _) (Units.coe_map (integralProj K v).toMonoidHom u)).symm

end IsDedekindDomain.HeightOneSpectrum
