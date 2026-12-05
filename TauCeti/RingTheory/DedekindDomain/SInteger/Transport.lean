/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport

/-!
# Rings of `S`-integers transport along an isomorphism of Dedekind domains

An isomorphism `e : R ≃+* R'` of Dedekind domains induces the isomorphism
`σ = IsFractionRing.ringEquivOfRingEquiv e : K ≃+* K'` of fraction fields and the bijection
`HeightOneSpectrum.equivOfRingEquiv e` of height one primes, and `σ` carries the `v`-adic valuation
to the valuation at the transported prime (`HeightOneSpectrum.valuation_equivOfRingEquiv`). So
when `equivOfRingEquiv e` carries a set `S` of primes onto `S'`, the isomorphism `σ` restricts to a
ring isomorphism between the rings of `S`-integers and of `S'`-integers.

## Main results

* `IsDedekindDomain.ringEquivOfRingEquiv_mem_integer_iff`: `σ x` is an `S'`-integer exactly when
  `x` is an `S`-integer.
* `IsDedekindDomain.integerRingEquiv`: the induced ring isomorphism `S.integer K ≃+* S'.integer K'`,
  computed by `coe_integerRingEquiv`, with `integerRingEquiv_refl`, `integerRingEquiv_symm` and
  `integerRingEquiv_trans`.
* `IsDedekindDomain.ringEquivOfRingEquiv_integerRingEquiv`: the isomorphism of fraction fields
  induced by `integerRingEquiv` is `σ` again.
* `IsDedekindDomain.integerEmptyEquiv_trans_ringEquiv`: for `S = ∅`, `integerRingEquiv` is `e`
  under the identifications `IsDedekindDomain.integerEmptyEquiv` of the `∅`-integers with the base
  rings.
-/

public section

namespace IsDedekindDomain

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K']

/-- An element `σ x` is an `S'`-integer of `K'` precisely when `x` is an `S`-integer of `K`, where
`σ = IsFractionRing.ringEquivOfRingEquiv e` and `equivOfRingEquiv e '' S = S'`. -/
theorem ringEquivOfRingEquiv_mem_integer_iff (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (x : K) :
    IsFractionRing.ringEquivOfRingEquiv (L := K') e x ∈ S'.integer K' ↔ x ∈ S.integer K := by
  subst hS
  rw [Set.mem_integer_iff, Set.mem_integer_iff,
    (HeightOneSpectrum.equivOfRingEquiv e).symm.forall_congr_left]
  simp only [Equiv.symm_symm, (HeightOneSpectrum.equivOfRingEquiv e).injective.mem_set_image,
    HeightOneSpectrum.valuation_equivOfRingEquiv]

variable (K K') in
/-- A ring isomorphism `e : R ≃+* R'` matching `S` with `S'` restricts to a ring isomorphism
between the rings of `S`-integers `S.integer K ≃+* S'.integer K'`. -/
noncomputable def integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    S.integer K ≃+* S'.integer K' :=
  (IsFractionRing.ringEquivOfRingEquiv (L := K') e).restrict (S.integer K) (S'.integer K')
    fun x ↦ (ringEquivOfRingEquiv_mem_integer_iff e hS x).symm

/-- The underlying element in `K'` of `integerRingEquiv K K' e hS x` is the image of `(x : K)`
under `IsFractionRing.ringEquivOfRingEquiv e`. -/
@[simp]
theorem coe_integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (x : S.integer K) :
    ((integerRingEquiv K K' e hS x : S'.integer K') : K') =
      IsFractionRing.ringEquivOfRingEquiv (L := K') e (x : K) :=
  (rfl)

/-- The identity isomorphism induces the identity on the ring of `S`-integers. -/
@[simp]
theorem integerRingEquiv_refl (S : Set (HeightOneSpectrum R)) :
    integerRingEquiv K K (RingEquiv.refl R) (S := S) (S' := S)
        (by rw [HeightOneSpectrum.equivOfRingEquiv_refl, Equiv.coe_refl, Set.image_id]) =
      RingEquiv.refl _ := by
  ext x
  rw [coe_integerRingEquiv, IsFractionRing.ringEquivOfRingEquiv_refl, RingEquiv.refl_apply,
    RingEquiv.refl_apply]

/-- The inverse of `integerRingEquiv K K' e hS` is `integerRingEquiv K' K e.symm`. -/
@[simp]
theorem integerRingEquiv_symm (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    (integerRingEquiv K K' e hS).symm =
      integerRingEquiv K' K e.symm (HeightOneSpectrum.image_equivOfRingEquiv_symm e hS) := by
  ext x
  rw [coe_integerRingEquiv, ← IsFractionRing.ringEquivOfRingEquiv_symm, RingEquiv.eq_symm_apply,
    ← coe_integerRingEquiv e hS, RingEquiv.apply_symm_apply]

/-- `integerRingEquiv` along a composite of isomorphisms is the composite of the induced
isomorphisms. -/
theorem integerRingEquiv_trans {R'' K'' : Type*} [CommRing R''] [IsDedekindDomain R'']
    [Field K''] [Algebra R'' K''] [IsFractionRing R'' K'']
    (e : R ≃+* R') (e' : R' ≃+* R'')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    {S'' : Set (HeightOneSpectrum R'')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S')
    (hS' : HeightOneSpectrum.equivOfRingEquiv e' '' S' = S'') :
    (integerRingEquiv K K' e hS).trans (integerRingEquiv K' K'' e' hS') =
      integerRingEquiv K K'' (e.trans e')
        (by rw [HeightOneSpectrum.equivOfRingEquiv_trans, Equiv.coe_trans, Set.image_comp,
          hS, hS']) := by
  ext x
  rw [RingEquiv.trans_apply, coe_integerRingEquiv, coe_integerRingEquiv, coe_integerRingEquiv,
    IsFractionRing.ringEquivOfRingEquiv_comp K K' K'' e e', RingEquiv.trans_apply]

/-- The isomorphism of fraction fields induced by `integerRingEquiv K K' e hS` coincides with the
one induced directly by `e`. -/
theorem ringEquivOfRingEquiv_integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K') (integerRingEquiv K K' e hS) =
      IsFractionRing.ringEquivOfRingEquiv (L := K') e :=
  RingEquiv.toRingHom_injective <| IsFractionRing.ringHom_ext (A := S.integer K) fun x ↦ by
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.coe_toRingHom, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      Subalgebra.algebraMap_apply, Subalgebra.algebraMap_apply, coe_integerRingEquiv]

/-- The identification `integerEmptyEquiv` of the `∅`-integers with the base ring commutes with
`e : R ≃+* R'` and `integerRingEquiv`. -/
theorem integerEmptyEquiv_trans_ringEquiv (e : R ≃+* R') :
    (integerEmptyEquiv R K).trans e =
      (integerRingEquiv K K' e (Set.image_empty _)).trans (integerEmptyEquiv R' K') := by
  ext x
  apply IsFractionRing.injective R' K'
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply,
    ← IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K) (L := K') e,
    algebraMap_integerEmptyEquiv, algebraMap_integerEmptyEquiv, coe_integerRingEquiv]

end IsDedekindDomain
