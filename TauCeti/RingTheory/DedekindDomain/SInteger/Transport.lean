/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

/-!
# Rings of `S`-integers transport along an isomorphism of Dedekind domains

An isomorphism `e : R ≃+* R'` of Dedekind domains induces the isomorphism
`σ = IsFractionRing.ringEquivOfRingEquiv e : K ≃+* K'` of fraction fields and the bijection
`HeightOneSpectrum.equivOfRingEquiv e` of height one primes, and `σ` carries the `v`-adic valuation
to the valuation at the transported prime (`HeightOneSpectrum.valuation_equivOfRingEquiv`). So
when `equivOfRingEquiv e` carries a set `S` of primes onto `S'`, the isomorphism `σ` restricts to a
ring isomorphism between the rings of `S`-integers and of `S'`-integers.

## Main results

* `IsDedekindDomain.mem_integer_ringEquivOfRingEquiv_iff`: `σ x` is an `S'`-integer exactly when
  `x` is an `S`-integer.
* `IsDedekindDomain.integerRingEquiv`: the induced ring isomorphism `S.integer K ≃+* S'.integer K'`,
  computed by `coe_integerRingEquiv` and `algebraMap_integerRingEquiv`.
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
theorem mem_integer_ringEquivOfRingEquiv_iff (e : R ≃+* R')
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
    S.integer K ≃+* S'.integer K' where
  toFun x := ⟨IsFractionRing.ringEquivOfRingEquiv (L := K') e (x : K),
    (mem_integer_ringEquivOfRingEquiv_iff e hS (x : K)).mpr x.property⟩
  invFun y := ⟨(IsFractionRing.ringEquivOfRingEquiv (L := K') e).symm (y : K'),
    (mem_integer_ringEquivOfRingEquiv_iff e hS
      ((IsFractionRing.ringEquivOfRingEquiv (L := K') e).symm (y : K'))).mp
      (by rw [RingEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (RingEquiv.symm_apply_apply _ (x : K))
  right_inv y := Subtype.ext (RingEquiv.apply_symm_apply _ (y : K'))
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The underlying element in `K'` of `integerRingEquiv K K' e hS x` is the image of `(x : K)`
under `IsFractionRing.ringEquivOfRingEquiv e`. -/
@[simp]
theorem coe_integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (x : S.integer K) :
    ((integerRingEquiv K K' e hS x : S'.integer K') : K') =
      IsFractionRing.ringEquivOfRingEquiv (L := K') e (x : K) :=
  (rfl)

/-- Applying `algebraMap (S'.integer K') K'` to `integerRingEquiv K K' e hS x` yields the image of
`algebraMap (S.integer K) K x` under `IsFractionRing.ringEquivOfRingEquiv e`. -/
theorem algebraMap_integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (x : S.integer K) :
    algebraMap (S'.integer K') K' (integerRingEquiv K K' e hS x) =
      IsFractionRing.ringEquivOfRingEquiv (L := K') e (algebraMap (S.integer K) K x) :=
  coe_integerRingEquiv e hS x

/-- The isomorphism of fraction fields induced by `integerRingEquiv K K' e hS` coincides with the
one induced directly by `e`. -/
theorem ringEquivOfRingEquiv_integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K') (integerRingEquiv K K' e hS) =
      IsFractionRing.ringEquivOfRingEquiv (L := K') e := by
  ext f
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S.integer K) f
  rw [map_div₀, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, algebraMap_integerRingEquiv,
    algebraMap_integerRingEquiv]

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
