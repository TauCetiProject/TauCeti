/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Composite.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.Quotient
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The residue field of a composite valuation subring

Let `A` be a valuation subring of a field `K` and `U` a valuation subring of its residue field
`κ(A)`. The residue map of `A` sends the composite `A.comapResidue U` onto `U`, and the maximal
ideal of the composite onto the maximal ideal of `U`. So the composite has the residue field of
`U`: composing a valuation with a valuation of its residue field keeps the residue field of the
second one. With this identification, composing three valuations is associative.

Restriction along a ring homomorphism `f : k →+* K` commutes with passing to residue fields: the
inclusion `A.comap f → A` is a local homomorphism, so it induces a map `κ(A.comap f) → κ(A)` of
residue fields, and the image of `V.comap f` in `κ(A.comap f)` is the pullback along this map of
the image of `V` in `κ(A)`, for a valuation subring `V` contained in `A`.

## Main definitions and results

* `ValuationSubring.residueComapResidue`: the residue map of `A`, restricted to the composite, as a
  ring homomorphism onto `U`.
* `ValuationSubring.residueFieldComapResidueEquiv`: the residue field of `A.comapResidue U` is
  that of `U`.
* `ValuationSubring.comapResidue_comapResidue`: composing `A` with `U`, then with a valuation
  subring `R` of `κ(U)`, is composing `A` with the composite `U.comapResidue R`.
* `ValuationSubring.natCard_quotient_span_residueComapResidue`: reduction preserves the size of
  the quotient by a principal ideal whose generator is a unit in `A`.
* `ValuationSubring.residueFieldMapComap`: the map `κ(A.comap f) → κ(A)` of residue fields induced
  by a ring homomorphism `f`.
* `ValuationSubring.comap_mapResidue`: the image of `V.comap f` in `κ(A.comap f)` is the pullback of
  the image of `V` in `κ(A)`.

## References

* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186
  (2017), §2.6.1.
* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, pp. 25–27.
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

/-- Reduction preserves the quotient cardinality for a principal ideal of the composite
whose generator is a unit in the coarser ring. -/
theorem natCard_quotient_span_residueComapResidue
    {a : A.comapResidue U} (ha : IsUnit (inclusion _ A comapResidue_le a)) :
    Nat.card (U ⧸ Ideal.span {residueComapResidue U a}) =
      Nat.card (A.comapResidue U ⧸ Ideal.span {a}) := by
  have hne := (residueComapResidue_ne_zero_iff_isUnit U a).mpr ha
  have hmap : (Ideal.span {a}).map (residueComapResidue U) =
      Ideal.span {residueComapResidue U a} := by rw [Ideal.map_span, Set.image_singleton]
  have hb := Ideal.quotientMap_bijective_of_map_ne_bot _ (residueComapResidue_surjective U)
    (hmap.trans_ne (Ideal.span_singleton_eq_bot.not.mpr hne))
  rw [Nat.card_congr (Equiv.ofBijective _ hb), hmap]

variable (A) {V : ValuationSubring K} (h : V ≤ A)

/-- The induced valuation on the residue field of a coarsening has the same residue
field cardinality as the original valuation. -/
@[simp]
theorem natCard_residueField_mapResidue :
    Nat.card (ResidueField (A.mapResidue h)) = Nat.card (ResidueField V) := by
  obtain ⟨U, rfl⟩ := exists_comapResidue_eq h
  rw [mapResidue_comapResidue, Nat.card_congr (residueFieldComapResidueEquiv U).toEquiv]

/-- Reduction to the residue field of a coarsening preserves the order of the quotient
by a natural number that is a unit in the coarser ring. -/
theorem natCard_quotient_span_natCast_mapResidue {n : ℕ} (hn : IsUnit (n : A)) :
    Nat.card (A.mapResidue h ⧸ Ideal.span {(n : A.mapResidue h)}) =
      Nat.card (V ⧸ Ideal.span {(n : V)}) := by
  obtain ⟨U, rfl⟩ := exists_comapResidue_eq h
  rw [mapResidue_comapResidue, ← map_natCast (residueComapResidue U)]
  apply natCard_quotient_span_residueComapResidue
  simpa only [map_natCast] using hn

/-! ### Restriction along a ring homomorphism -/

section Comap

variable {k : Type*} [Field k]

/-- The map `κ(A.comap f) → κ(A)` of residue fields induced by a ring homomorphism `f : k →+* K`:
the inclusion `A.comap f → A` given by `f` is a local homomorphism
(`ValuationSubring.isLocalHom_restrict`). -/
noncomputable def residueFieldMapComap (f : k →+* K) :
    ResidueField (A.comap f) →+* ResidueField A :=
  haveI := A.isLocalHom_restrict f rfl
  ResidueField.map (f.restrict (A.comap f) A fun _ ↦ mem_comap.mp)

/-- The map `κ(A.comap f) → κ(A)` sends the residue of `a` to the residue of `f a`. -/
@[simp]
theorem residueFieldMapComap_residue (f : k →+* K) (a : A.comap f) :
    A.residueFieldMapComap f (residue (A.comap f) a) = residue A ⟨f a, mem_comap.mp a.property⟩ :=
  (rfl)

/-- For a valuation subring `V ⊆ A` and a ring homomorphism `f : k →+* K`, the image of `V.comap f`
in `κ(A.comap f)` is the pullback along `κ(A.comap f) → κ(A)` of the image of `V` in `κ(A)`. -/
theorem comap_mapResidue (f : k →+* K) :
    (A.mapResidue h).comap (A.residueFieldMapComap f) =
      (A.comap f).mapResidue (B := V.comap f) fun _ hx ↦ mem_comap.mpr (h (mem_comap.mp hx)) := by
  ext y
  obtain ⟨a, rfl⟩ := residue_surjective y
  rw [mem_comap, residueFieldMapComap_residue, residue_mem_mapResidue_iff,
    residue_mem_mapResidue_iff]
  exact mem_comap.symm

end Comap

end ValuationSubring
