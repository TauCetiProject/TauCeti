/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.QuasiFinite

import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Quasi-finiteness of the local homomorphism at a pair of primes

For an `R`-algebra `S` and primes `q` of `S` and `p = q ∩ R` of `R`, the local homomorphism
`R_p → S_q` is quasi-finite iff `S_q` is quasi-finite over `R`, that is, iff `S` is quasi-finite
over `R` at `q` (`Algebra.QuasiFiniteAt R q`): `R_p` is quasi-finite over `R`, and
quasi-finiteness is transitive (Mathlib's `Algebra.QuasiFinite.trans`) and descends along the
second map of a tower (Mathlib's `Algebra.QuasiFinite.of_restrictScalars`). Stalk maps of
morphisms of affine schemes are such local homomorphisms, so this is how quasi-finiteness at a
point is read off from a stalk.

## Main results

* `Localization.map_eq_maximalIdeal_of_comm`: transport a maximal-ideal equality to
  the localization at a prime.
* `Localization.finite_residueFieldMap_of_comm`: transport finiteness of a residue field map
  to the localization at a prime.

* `Localization.quasiFinite_localRingHom_iff`: the local homomorphism `R_p → S_q` is
  quasi-finite iff `S` is quasi-finite over `R` at `q`.
-/

public section

namespace Localization

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The local homomorphism `R_p → S_q` at primes `q` over `p` is quasi-finite iff `S` is
quasi-finite over `R` at `q`. -/
theorem quasiFinite_localRingHom_iff (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (h : p = q.comap (algebraMap R S)) :
    (localRingHom p q (algebraMap R S) h).QuasiFinite ↔ Algebra.QuasiFiniteAt R q := by
  have : q.LiesOver p := ⟨h⟩
  let := AtPrime.algebraOfLiesOver p q
  refine RingHom.quasiFinite_algebraMap.trans
    ⟨fun _ ↦ .trans R (Localization.AtPrime p) _, fun _ ↦ .of_restrictScalars R _ _⟩

/-- A commutative square with vertical local ring isomorphisms transports the maximal ideal
equality to the corresponding prime localizations. -/
theorem map_eq_maximalIdeal_of_comm
    {R S A B : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hqp : p = q.comap (algebraMap R S))
    (φ : A →+* B)
    (eL : Localization.AtPrime p ≃+* A) (eR : Localization.AtPrime q ≃+* B)
    (hcomm : eR.toRingHom.comp (Localization.localRingHom p q (algebraMap R S) hqp) =
      φ.comp eL.toRingHom)
    (hmax : (IsLocalRing.maximalIdeal A).map φ = IsLocalRing.maximalIdeal B) :
    p.map (algebraMap R (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
  apply eR.idealComapOrderIso.symm.injective
  have hloc : (Localization.localRingHom p q (algebraMap R S) hqp).comp
      (algebraMap R (Localization.AtPrime p)) = algebraMap R (Localization.AtPrime q) :=
    RingHom.ext fun r ↦ by
      rw [RingHom.comp_apply, Localization.localRingHom_to_map,
        IsScalarTower.algebraMap_apply R S (Localization.AtPrime q)]
  have hcomp_eq : p.map (algebraMap R (Localization.AtPrime q)) =
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
        (Localization.localRingHom p q (algebraMap R S) hqp) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p),
      Ideal.map_map, hloc]
  rw [hcomp_eq, RingEquiv.idealComapOrderIso_symm_apply, RingEquiv.idealComapOrderIso_symm_apply]
  calc
    ((IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
        (Localization.localRingHom p q (algebraMap R S) hqp)).map eR =
        (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map (φ.comp eL.toRingHom) := by
      rw [← RingEquiv.toRingHom_eq_coe, Ideal.map_map, hcomm]
    _ = (IsLocalRing.maximalIdeal (Localization.AtPrime q)).map eR := by
      rw [← Ideal.map_map, RingEquiv.toRingHom_eq_coe,
        IsLocalRing.map_ringEquiv_maximalIdeal, hmax, IsLocalRing.map_ringEquiv_maximalIdeal]

/-- A commutative square with vertical local ring isomorphisms transports finiteness of the
residue field map to the corresponding prime localizations. -/
theorem finite_residueFieldMap_of_comm
    {R S A B : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hqp : p = q.comap (algebraMap R S))
    (φ : A →+* B) [IsLocalHom φ]
    (eL : Localization.AtPrime p ≃+* A) (eR : Localization.AtPrime q ≃+* B)
    (hcomm : eR.toRingHom.comp (Localization.localRingHom p q (algebraMap R S) hqp) =
      φ.comp eL.toRingHom)
    (hfin : (IsLocalRing.ResidueField.map φ).Finite) :
    (IsLocalRing.ResidueField.map (Localization.localRingHom p q (algebraMap R S) hqp)).Finite := by
  let f := Localization.localRingHom p q (algebraMap R S) hqp
  let : IsLocalHom eL.toRingHom := isLocalHom_toRingHom eL
  let : IsLocalHom eR.toRingHom := isLocalHom_toRingHom eR
  have hres : (IsLocalRing.ResidueField.map eR.toRingHom).comp (IsLocalRing.ResidueField.map f) =
      (IsLocalRing.ResidueField.map φ).comp (IsLocalRing.ResidueField.map eL.toRingHom) := by
    rw [← IsLocalRing.ResidueField.map_comp, ← IsLocalRing.ResidueField.map_comp]
    congr 1
  have heq : IsLocalRing.ResidueField.map f =
      (IsLocalRing.ResidueField.mapEquiv eR).symm.toRingHom.comp
        ((IsLocalRing.ResidueField.map φ).comp (IsLocalRing.ResidueField.mapEquiv eL).toRingHom) :=
    RingHom.ext fun z ↦ by
      apply (IsLocalRing.ResidueField.mapEquiv eR).injective
      simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, IsLocalRing.ResidueField.mapEquiv_apply] using
        congrFun (congrArg DFunLike.coe hres) z
  change (IsLocalRing.ResidueField.map f).Finite
  rw [heq]
  have hR := RingHom.Finite.of_surjective _ (IsLocalRing.ResidueField.mapEquiv eR).symm.surjective
  have hL := RingHom.Finite.of_surjective _ (IsLocalRing.ResidueField.mapEquiv eL).surjective
  exact hR.comp (hfin.comp hL)

end Localization
