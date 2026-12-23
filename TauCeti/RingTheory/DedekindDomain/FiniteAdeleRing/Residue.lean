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

/-- If the component at `v` of an integral finite idele `x` is a unit `u` of the ring of integers at
`v`, then the reduction of `x` at `v` is the residue class of `u`. -/
theorem integralUnitsReduction_eq_map_residue (v : HeightOneSpectrum R) (x : integralUnits R K)
    (u : (v.adicCompletionIntegers K)ˣ)
    (hu : ((x : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) v =
      (u : v.adicCompletionIntegers K)) :
    v.integralUnitsReduction x = Units.map (IsLocalRing.residue _).toMonoidHom u := by
  have hs : unitsProj K v x =
      ((v.adicCompletionIntegers K).unitGroupMulEquiv.symm u : (v.adicCompletion K)ˣ) :=
    Units.ext <| by
      rw [coe_unitsProj_apply, hu, ValuationSubring.coe_unitGroupMulEquiv_symm_apply]
  rw [v.integralUnitsReduction_eq_of_unitsProj_eq x _ hs]
  ext
  rw [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, MulEquiv.apply_symm_apply]
  exact (IsLocalRing.residue_def _).symm

/-- An integral finite idele with local component `1` has trivial reduction there. -/
theorem integralUnitsReduction_eq_one_of_unitsProj_eq_one (v : HeightOneSpectrum R)
    (x : integralUnits R K) (h : unitsProj K v x = 1) : v.integralUnitsReduction x = 1 := by
  rw [v.integralUnitsReduction_eq_of_unitsProj_eq x 1 (by simpa only [Subgroup.coe_one] using h),
    map_one]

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
    w.integralUnitsReduction (integralUnitsOfAdicCompletion K v u) = 1 :=
  w.integralUnitsReduction_eq_one_of_unitsProj_eq_one _ (by
    rw [coe_integralUnitsOfAdicCompletion, unitsProj_unitsOfAdicCompletion_of_ne h])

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
  rw [v.integralUnitsReduction_eq_map_residue x (Units.map (integralProj K v).toMonoidHom u)
    (by rw [← hx]; simp)]
  simp

end IsDedekindDomain.HeightOneSpectrum
