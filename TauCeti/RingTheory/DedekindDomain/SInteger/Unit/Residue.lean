/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Extension
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The residues of `S`-units

Let `R` be a Dedekind domain with fraction field `K`, let `S` be a set of height-one primes of `R`
and let `v ∉ S`. The `S`-units are units at `v`, so they have residues in the residue field of `v`.

## Main definitions

* `Set.unitResidue`: the reduction of the `S`-units at a prime `v ∉ S`.

## Main results

* `Set.unitResidue_eq_unitResidue_iff`: two `S`-units have the same residue at `v` if and only if
  they are congruent modulo `v`.
* `Set.unitResidue_eq_one_iff_sub_one_mem`: if an `S`-unit lies in `R`, its residue is `1` if and
  only if it is congruent to `1` modulo the ideal `v`.
* `Set.coe_unitResidue_of_algebraMap_eq`: if an `S`-unit lies in `R`, its residue is its class in
  `R ⧸ v`.
-/

public section

open IsDedekindDomain

namespace Set

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {S : Set (HeightOneSpectrum R)}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}

/-- **The residue of an `S`-unit** at a prime `v ∉ S`, in the residue field of the `v`-adic
valuation. -/
noncomputable def unitResidue (hv : v ∉ S) :
    S.unit K →* (IsLocalRing.ResidueField (v.valuation K).valuationSubring)ˣ :=
  (v.valuation K).valuationSubring.unitGroupToResidueFieldUnits.comp
    (Subgroup.inclusion fun _ hx ↦ (Valuation.mem_unitGroup_iff ..).2 (hx v hv))

/-- The residue of an `S`-unit is its residue as a unit of the valuation ring of `v`. -/
@[simp]
theorem unitResidue_apply (hv : v ∉ S) (u : S.unit K) :
    unitResidue hv u = (v.valuation K).valuationSubring.unitGroupToResidueFieldUnits
      ⟨u, (Valuation.mem_unitGroup_iff ..).2 (u.property v hv)⟩ := (rfl)

/-- Two `S`-units have the same residue at `v ∉ S` if and only if they are congruent modulo `v`. -/
theorem unitResidue_eq_unitResidue_iff (hv : v ∉ S) {u w : S.unit K} :
    unitResidue hv u = unitResidue hv w ↔ v.valuation K ((u : Kˣ) - (w : Kˣ) : K) < 1 := by
  rw [← Units.val_inj, unitResidue_apply, unitResidue_apply,
    ValuationSubring.coe_unitGroupToResidueFieldUnits_apply,
    ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, ← IsLocalRing.residue_def,
    ← IsLocalRing.residue_def, (v.valuation K).residue_eq_residue_iff_sub_lt_one,
    ValuationSubring.coe_unitGroupMulEquiv_apply, ValuationSubring.coe_unitGroupMulEquiv_apply]

/-- An `S`-unit has residue `1` at `v ∉ S` if and only if it is congruent to `1` modulo `v`. -/
theorem unitResidue_eq_one_iff (hv : v ∉ S) {u : S.unit K} :
    unitResidue hv u = 1 ↔ v.valuation K ((u : Kˣ) - 1 : K) < 1 := by
  rw [← map_one (unitResidue hv), unitResidue_eq_unitResidue_iff, Subgroup.coe_one, Units.val_one]

/-- An `S`-unit that is the image of `x ∈ R` has residue `1` at `v ∉ S` if and only if
`x - 1 ∈ v`. -/
theorem unitResidue_eq_one_iff_sub_one_mem (hv : v ∉ S) {u : S.unit K} {x : R}
    (hx : algebraMap R K x = (u : Kˣ)) : unitResidue hv u = 1 ↔ x - 1 ∈ v.asIdeal := by
  rw [unitResidue_eq_one_iff, ← hx, ← map_one (algebraMap R K), ← map_sub,
    v.valuation_lt_one_iff_mem]

/-- If an `S`-unit is the image of `x ∈ R`, its residue at `v ∉ S` is the class of `x` under the
identification of `R ⧸ v` with the residue field of `v`. -/
theorem coe_unitResidue_of_algebraMap_eq (hv : v ∉ S) {u : S.unit K} {x : R}
    (hx : algebraMap R K x = (u : Kˣ)) :
    (unitResidue hv u : IsLocalRing.ResidueField (v.valuation K).valuationSubring) =
      v.quotientEquivResidueField K (Ideal.Quotient.mk _ x) := by
  rw [unitResidue_apply, ValuationSubring.coe_unitGroupToResidueFieldUnits_apply,
    HeightOneSpectrum.quotientEquivResidueField_mk, ← IsLocalRing.residue_def]
  exact congrArg _ (Subtype.ext ((ValuationSubring.coe_unitGroupMulEquiv_apply _ _).trans hx.symm))

end Set
