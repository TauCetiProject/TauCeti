/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import TauCeti.FieldTheory.IsAlgClosed.ULift
public import TauCeti.FieldTheory.IsSepClosed
public import TauCeti.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Separability, normality and separable-closedness results on residue fields

This file complements `Mathlib.RingTheory.LocalRing.ResidueField.Instances` with:

* `TauCeti.IsLocalRing.isSepClosed_maximalIdeal_residueField`: if `IsLocalRing.ResidueField S` is
  separably closed, so is the prime residue field `(IsLocalRing.maximalIdeal S).ResidueField`.
* `TauCeti.Field.isSepClosed_residueField`: the residue field `IsLocalRing.ResidueField K` of a
  separably closed field `K` is separably closed.
* `TauCeti.IsLocalRing.isAlgClosed_residueField_of_isIntegral`: an integral extension of local rings
  preserves algebraic closedness of the residue field.
* `TauCeti.normal_of_surjective_of_isIntegralClosure`: a residue field of the integral closure of an
  integrally closed domain in a normal extension of its fraction field is normal.
* `TauCeti.IsLocalRing.normal_residueField`: for a normal extension `L / K` of the fraction field of
  an integrally closed local domain `A` whose integral closure `B` in `L` is local, the residue
  field of `B` is normal over that of `A`.
* `Ideal.isSeparable_residueField_iff_quotient`: at a prime ideal `q` lying over a maximal ideal
  `p`, separability of `q.ResidueField / p.ResidueField` is equivalent to separability of
  `(S ⧸ q) / (R ⧸ p)`, without assuming `q` is maximal.
* `Ideal.isSeparable_quotient_iff_residueField`: at a prime ideal `q` lying over the maximal ideal
  of a local ring `R`, separability of `(S ⧸ q) / (R ⧸ maximalIdeal R)` is equivalent to
  separability of `IsLocalRing.ResidueField T / IsLocalRing.ResidueField R` for any localization
  `T` of `S` at `q`.
-/

public section

namespace TauCeti

/-- Over a local ring `S` whose residue field `IsLocalRing.ResidueField S` is separably closed, the
prime residue field `(IsLocalRing.maximalIdeal S).ResidueField` at the maximal ideal is separably
closed. -/
instance IsLocalRing.isSepClosed_maximalIdeal_residueField (S : Type*) [CommRing S]
    [_root_.IsLocalRing S] [IsSepClosed (_root_.IsLocalRing.ResidueField S)] :
    IsSepClosed (_root_.IsLocalRing.maximalIdeal S).ResidueField :=
  .of_ringEquiv (IsLocalRing.maximalIdealResidueFieldAlgEquiv S).symm.toRingEquiv

/-- The residue field of a separably closed field is separably closed; together with
`Field.henselian` and `TauCeti.IsStrictlyHenselianLocalRing.of_isSepClosed`, this makes every
separably closed field strictly henselian. -/
instance Field.isSepClosed_residueField (K : Type*) [Field K] [IsSepClosed K] :
    IsSepClosed (_root_.IsLocalRing.ResidueField K) :=
  .of_ringEquiv (RingEquiv.ofBijective (_root_.IsLocalRing.residue K)
    ⟨(_root_.IsLocalRing.residue K).injective, _root_.IsLocalRing.residue_surjective⟩)

/-- If `B` is an integral extension of a local ring `A` with algebraically closed residue field,
then the residue field of `B` is algebraically closed, being an algebraic extension of that of `A`.
-/
theorem IsLocalRing.isAlgClosed_residueField_of_isIntegral (A B : Type*) [CommRing A]
    [_root_.IsLocalRing A] [CommRing B] [_root_.IsLocalRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [IsAlgClosed (_root_.IsLocalRing.ResidueField A)] :
    IsAlgClosed (_root_.IsLocalRing.ResidueField B) :=
  have : Algebra.IsIntegral A (_root_.IsLocalRing.ResidueField B) := .trans B
  have : Algebra.IsIntegral (_root_.IsLocalRing.ResidueField A)
    (_root_.IsLocalRing.ResidueField B) := .tower_top A
  .of_ringEquiv' (.ofBijective (algebraMap (_root_.IsLocalRing.ResidueField A)
    (_root_.IsLocalRing.ResidueField B)) IsAlgClosed.algebraMap_bijective_of_isIntegral)

open Polynomial in
/-- **Residue extensions of a normal extension are normal.** Let `A` be an integrally closed domain
with fraction field `K`, let `L / K` be a normal extension, and let `B` be the integral closure of
`A` in `L`. If `l / k` is an extension of fields, `f : A → k` a ring homomorphism and `g : B → l` a
surjective one that agrees with `f` on `A`, then `l / k` is normal. -/
theorem normal_of_surjective_of_isIntegralClosure {A B k l : Type*} (K L : Type*) [CommRing A]
    [CommRing B] [Algebra A B] [Field K] [Field L] [Algebra K L] [Algebra A K] [Algebra A L]
    [Algebra B L] [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing A K]
    [IsIntegrallyClosed A] [IsIntegralClosure B A L] [Normal K L] [Field k] [Field l] [Algebra k l]
    {f : A →+* k} {g : B →+* l} (hg : Function.Surjective g)
    (hfg : (algebraMap k l).comp f = g.comp (algebraMap A B)) : Normal k l := by
  have hBL := IsIntegralClosure.algebraMap_injective B A L
  have := hBL.isDomain
  have : IsDomain A := (IsFractionRing.injective A K).isDomain
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).2 hBL
  have : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A L
  rw [normal_iff]
  intro y
  obtain ⟨b, rfl⟩ := hg y
  have hb : IsIntegral A b := Algebra.IsIntegral.isIntegral b
  -- The minimal polynomial of `b` over `A` splits over `L`, and its roots lie in `B`.
  have hs : ((minpoly A b).map (algebraMap A B)).Splits := by
    refine Splits.of_splits_algebraMap (A := L) ?_ fun x hx ↦ ?_
    · have h := Normal.splits (F := K) (K := L) inferInstance (algebraMap B L b)
      rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hb, Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq] at h
      rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    · refine (IsIntegralClosure.isIntegral_iff (A := B)).1 ⟨minpoly A b, minpoly.monic hb, ?_⟩
      have := (mem_rootSet.1 hx).2
      rwa [aeval_map_algebraMap] at this
  -- So it reduces to a split polynomial over `k`, with the image of `b` as a root.
  have hroot : eval₂ (algebraMap k l) (g b) ((minpoly A b).map f) = 0 := by
    rw [eval₂_map, hfg, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  have hmonic := (minpoly.monic hb).map f
  refine ⟨⟨_, hmonic, hroot⟩, ?_⟩
  refine Splits.of_dvd ?_ (hmonic.map _).ne_zero
    (Polynomial.map_dvd _ (minpoly.dvd _ _ (by rwa [aeval_def])))
  have h := hs.map g
  rwa [Polynomial.map_map, ← hfg, ← Polynomial.map_map] at h

/-- **The residue extension of a normal extension is normal.** Let `A` be an integrally closed local
domain with fraction field `K`, let `L / K` be a normal extension, and suppose that the integral
closure `B` of `A` in `L` is local. Then the extension of the residue field of `B` over that of `A`
is normal. No finiteness or separability is assumed. -/
theorem IsLocalRing.normal_residueField {A B : Type*} (K L : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [_root_.IsLocalRing A] [_root_.IsLocalRing B] [IsLocalHom (algebraMap A B)]
    [Field K] [Field L] [Algebra K L] [Algebra A K] [Algebra A L] [Algebra B L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing A K] [IsIntegrallyClosed A]
    [IsIntegralClosure B A L] [Normal K L] :
    Normal (_root_.IsLocalRing.ResidueField A) (_root_.IsLocalRing.ResidueField B) :=
  normal_of_surjective_of_isIntegralClosure K L (f := _root_.IsLocalRing.residue A)
    _root_.IsLocalRing.residue_surjective
    (RingHom.ext fun a ↦ _root_.IsLocalRing.ResidueField.algebraMap_residue a)

end TauCeti

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- At a prime ideal `q` lying over a maximal ideal `p`, separability of the residue field
extension `q.ResidueField / p.ResidueField` is equivalent to separability of the quotient
extension `(S ⧸ q) / (R ⧸ p)`. Unlike `Algebra.isSeparable_residueField_iff`, `q` is only assumed
prime: either side makes `S ⧸ q` integral over the field `R ⧸ p`, hence a field, so `q` is
maximal. -/
theorem isSeparable_residueField_iff_quotient (q : Ideal S) [q.IsPrime] {p : Ideal R}
    [p.IsMaximal] [q.LiesOver p] [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)] :
    Algebra.IsSeparable p.ResidueField q.ResidueField ↔ Algebra.IsSeparable (R ⧸ p) (S ⧸ q) := by
  have hmax_of_int (hint : Algebra.IsIntegral (R ⧸ p) (S ⧸ q)) : q.IsMaximal := by
    let := Ideal.Quotient.field p
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact (Algebra.IsIntegral.isField_iff_isField (R := R ⧸ p) (S := S ⧸ q)
      (RingHom.injective (algebraMap (R ⧸ p) (S ⧸ q)))).mp (Field.toIsField (R ⧸ p))
  constructor
  · intro h
    -- As in Mathlib's residue-field algebraicity instance, compare the two towers over R ⧸ p.
    -- Integrality ascends through p.ResidueField and descends to S ⧸ q.
    let := ((algebraMap (S ⧸ q) q.ResidueField).comp (algebraMap (R ⧸ p) (S ⧸ q))).toAlgebra
    have : IsScalarTower (R ⧸ p) (S ⧸ q) q.ResidueField := .of_algebraMap_eq' rfl
    have : IsScalarTower (R ⧸ p) p.ResidueField q.ResidueField := by
      refine .of_algebraMap_eq fun x ↦ ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.algebraMap_quotient_residueField_mk]
      simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    have : Algebra.IsIntegral (R ⧸ p) p.ResidueField :=
      Algebra.IsIntegral.of_surjective (Algebra.ofId (R ⧸ p) p.ResidueField)
        p.bijective_algebraMap_quotient_residueField.surjective
    have : Algebra.IsIntegral p.ResidueField q.ResidueField := Algebra.IsAlgebraic.isIntegral
    have : Algebra.IsIntegral (R ⧸ p) q.ResidueField := Algebra.IsIntegral.trans p.ResidueField
    have : q.IsMaximal := hmax_of_int (Algebra.IsIntegral.tower_bot q.ResidueField)
    exact Algebra.isSeparable_residueField_iff.mp h
  · intro h
    have : q.IsMaximal := hmax_of_int ⟨Algebra.IsSeparable.isIntegral (R ⧸ p)⟩
    exact Algebra.isSeparable_residueField_iff.mpr h

/-- At a prime ideal `q` of `S` lying over the maximal ideal of a local ring `R`, separability
of `(S ⧸ q) / (R ⧸ maximalIdeal R)` is equivalent to separability of
`ResidueField T / ResidueField R` for any localization `T` of `S` at `q`. -/
theorem isSeparable_quotient_iff_residueField [IsLocalRing R] (q : Ideal S) [q.IsPrime]
    (T : Type*) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [IsLocalization.AtPrime T q] [IsLocalRing T] [q.LiesOver (IsLocalRing.maximalIdeal R)] :
    letI := IsLocalization.AtPrime.isLocalHom_algebraMap_of_liesOver (R := R) (T := T) q
    Algebra.IsSeparable (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ q) ↔
      Algebra.IsSeparable (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField T) := by
  have := IsLocalization.AtPrime.isLocalHom_algebraMap_of_liesOver (R := R) (T := T) q
  let := Localization.AtPrime.algebraOfLiesOver (IsLocalRing.maximalIdeal R) q
  rw [← q.isSeparable_residueField_iff_quotient]
  refine Algebra.IsSeparable.iff_of_equiv_equiv
    (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).toRingEquiv
    (q.residueFieldAlgEquivOfIsLocalization T).toRingEquiv ?_
  refine Ideal.ResidueField.ringHom_ext (RingHom.ext fun r ↦ ?_)
  simp only [AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    AlgEquiv.commutes, IsLocalRing.ResidueField.algebraMap_eq,
    IsLocalRing.ResidueField.algebraMap_residue]
  rw [← IsScalarTower.algebraMap_apply R (IsLocalRing.maximalIdeal R).ResidueField q.ResidueField,
    IsScalarTower.algebraMap_apply R S q.ResidueField,
    Ideal.residueFieldAlgEquivOfIsLocalization_algebraMap, ← IsScalarTower.algebraMap_apply]

end Ideal
