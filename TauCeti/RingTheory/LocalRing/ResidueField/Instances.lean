/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import TauCeti.FieldTheory.IsSepClosed
public import TauCeti.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Separability and separable-closedness results on residue fields

This file complements `Mathlib.RingTheory.LocalRing.ResidueField.Instances` with:

* `TauCeti.IsLocalRing.isSepClosed_maximalIdeal_residueField`: if `IsLocalRing.ResidueField S` is
  separably closed, so is the prime residue field `(IsLocalRing.maximalIdeal S).ResidueField`.
* `TauCeti.Field.isSepClosed_residueField`: the residue field `IsLocalRing.ResidueField K` of a
  separably closed field `K` is separably closed.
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
  let := Ideal.Quotient.field p
  have hmax_of_int (hint : Algebra.IsIntegral (R ⧸ p) (S ⧸ q)) : q.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact (Algebra.IsIntegral.isField_iff_isField (R := R ⧸ p) (S := S ⧸ q)
      (RingHom.injective (algebraMap (R ⧸ p) (S ⧸ q)))).mp (Field.toIsField (R ⧸ p))
  constructor
  · intro _
    have hq_int : Algebra.IsIntegral (R ⧸ p) (S ⧸ q) := by
      let _ : Algebra (R ⧸ p) q.ResidueField :=
        ((algebraMap p.ResidueField q.ResidueField).comp
          (algebraMap (R ⧸ p) p.ResidueField)).toAlgebra
      have : IsScalarTower (R ⧸ p) p.ResidueField q.ResidueField :=
        .of_algebraMap_eq fun _ ↦ rfl
      have : Algebra.IsIntegral (R ⧸ p) p.ResidueField :=
        Algebra.IsIntegral.of_surjective (Algebra.ofId (R ⧸ p) p.ResidueField)
          p.bijective_algebraMap_quotient_residueField.surjective
      have : Algebra.IsIntegral p.ResidueField q.ResidueField := Algebra.IsAlgebraic.isIntegral
      have : Algebra.IsIntegral (R ⧸ p) q.ResidueField := Algebra.IsIntegral.trans p.ResidueField
      let f : (S ⧸ q) →ₐ[R ⧸ p] q.ResidueField :=
        { toRingHom := algebraMap (S ⧸ q) q.ResidueField
          commutes' := fun x ↦ by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
            rw [RingHom.toFun_eq_coe,
              IsScalarTower.algebraMap_apply (R ⧸ p) p.ResidueField q.ResidueField,
              Ideal.algebraMap_quotient_residueField_mk,
              ← IsScalarTower.algebraMap_apply R p.ResidueField q.ResidueField,
              ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply R (R ⧸ p) (S ⧸ q),
              IsScalarTower.algebraMap_apply R S (S ⧸ q),
              ← IsScalarTower.algebraMap_apply S (S ⧸ q) q.ResidueField,
              ← IsScalarTower.algebraMap_apply R S q.ResidueField] }
      exact ⟨fun x ↦ (isIntegral_algHom_iff f q.injective_algebraMap_quotient_residueField).mp
        (Algebra.IsIntegral.isIntegral (f x))⟩
    have : q.IsMaximal := hmax_of_int hq_int
    exact Algebra.isSeparable_residueField_iff.mp ‹_›
  · intro h
    have : Algebra.IsIntegral (R ⧸ p) (S ⧸ q) := ⟨Algebra.IsSeparable.isIntegral (R ⧸ p)⟩
    have : q.IsMaximal := hmax_of_int ‹_›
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
