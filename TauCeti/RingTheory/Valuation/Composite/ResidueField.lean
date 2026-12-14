/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Composite.Basic

/-!
# The residue field of a composite valuation subring

Let `A` be a valuation subring of a field `K` and `U` a valuation subring of its residue field
`κ(A)`. The residue map of `A` sends the composite `A.comapResidue U` onto `U`, and the maximal
ideal of the composite onto the maximal ideal of `U`. So the composite has the residue field of
`U`: composing a valuation with a valuation of its residue field keeps the residue field of the
second one. With this identification, composing three valuations is associative.

## Main definitions and results

* `ValuationSubring.residueComapResidue`: the residue map of `A`, restricted to the composite, as a
  ring homomorphism onto `U`.
* `ValuationSubring.residueFieldComapResidueEquiv`: the residue field of `A.comapResidue U` is
  that of `U`.
* `ValuationSubring.comapResidue_comapResidue`: composing `A` with `U`, then with a valuation
  subring `R` of `κ(U)`, is composing `A` with the composite `U.comapResidue R`.

## References

* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186
  (2017), §2.6.1.
-/

public section

open IsLocalRing

namespace ValuationSubring

variable {K : Type*} [Field K] {A : ValuationSubring K} (U : ValuationSubring (ResidueField A))

/-- The residue map of `A`, restricted to the composite `A.comapResidue U`, as a ring homomorphism
onto `U`. -/
noncomputable def residueComapResidue : A.comapResidue U →+* U :=
  ((residue A).comp (inclusion _ _ comapResidue_le)).codRestrict U
    fun c ↦ coe_mem_comapResidue_iff.mp c.property

@[simp]
theorem coe_residueComapResidue_apply (c : A.comapResidue U) :
    (residueComapResidue U c : ResidueField A) = residue A ⟨c, comapResidue_le c.property⟩ :=
  (rfl)

theorem residueComapResidue_surjective : Function.Surjective (residueComapResidue U) := by
  intro u
  obtain ⟨a, ha⟩ := residue_surjective (u : ResidueField A)
  exact ⟨⟨a, coe_mem_comapResidue_iff.mpr (ha ▸ u.property)⟩, Subtype.ext ha⟩

/-- An element of the composite has nonzero residue in `U` exactly when it is a unit in
the coarser ring `A`. -/
theorem residueComapResidue_ne_zero_iff_isUnit (a : A.comapResidue U) :
    residueComapResidue U a ≠ 0 ↔ IsUnit (inclusion _ A comapResidue_le a) := by
  rw [← Subtype.val_injective.ne_iff, coe_residueComapResidue_apply]
  exact residue_ne_zero_iff_isUnit _

/-- An element of the composite whose residue in `κ(A)` is a unit of `U` is a unit of the
composite, so `isUnit_map_iff` characterizes the units of the composite through their residues. -/
instance : IsLocalHom (residueComapResidue U) :=
  .of_surjective _ (residueComapResidue_surjective U)

/-- The residue field of the composite `A.comapResidue U` is the residue field of `U`. -/
noncomputable def residueFieldComapResidueEquiv :
    ResidueField (A.comapResidue U) ≃+* ResidueField U :=
  RingEquiv.ofBijective (ResidueField.map (residueComapResidue U))
    ⟨(ResidueField.map (residueComapResidue U)).injective, fun y ↦ by
      obtain ⟨u, rfl⟩ := residue_surjective y
      obtain ⟨c, rfl⟩ := residueComapResidue_surjective U u
      exact ⟨residue _ c, ResidueField.map_residue _ c⟩⟩

@[simp]
theorem residueFieldComapResidueEquiv_residue (c : A.comapResidue U) :
    residueFieldComapResidueEquiv U (residue _ c) = residue U (residueComapResidue U c) :=
  ResidueField.map_residue _ c

/-- **Associativity of composition.** Composing `A` with `U` and then with a valuation subring `R`
of `κ(U)`, carried to the residue field of the composite by `residueFieldComapResidueEquiv`, is
composing `A` with the composite of `U` and `R`. -/
theorem comapResidue_comapResidue (R : ValuationSubring (ResidueField U)) :
    (A.comapResidue U).comapResidue (R.comap (residueFieldComapResidueEquiv U).toRingHom) =
      A.comapResidue (U.comapResidue R) := by
  ext x
  simp only [mem_comapResidue_iff, mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    residueFieldComapResidueEquiv_residue]
  exact ⟨fun ⟨⟨hxA, hU⟩, hR⟩ ↦ ⟨hxA, hU, hR⟩, fun ⟨hxA, hU, hR⟩ ↦ ⟨⟨hxA, hU⟩, hR⟩⟩

end ValuationSubring
