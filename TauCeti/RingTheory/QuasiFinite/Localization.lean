/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.QuasiFinite

import Mathlib.RingTheory.ZariskisMainTheorem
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

* `Algebra.QuasiFiniteAt.of_map_maximalIdeal_eq`: a local maximal ideal equality and finiteness
  of the residue-field extension imply quasi-finiteness at the corresponding prime.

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

end Localization

/-- If `p S_q = 𝔪_{S_q}` and the residue field extension is finite, then the fibre
ring `S_q ⧸ p S_q` is quasi-finite over `R`. -/
private lemma quasiFinite_quotient_of_map_maximalIdeal_eq
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hqp : p = q.comap (algebraMap R S))
    (hmap : p.map (algebraMap R (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q))
    (hfin : (IsLocalRing.ResidueField.map
      (Localization.localRingHom p q (algebraMap R S) hqp)).Finite) :
    Algebra.QuasiFinite R (Localization.AtPrime q ⧸
      p.map (algebraMap R (Localization.AtPrime q))) := by
  let eqQ : (Localization.AtPrime q ⧸ p.map (algebraMap R (Localization.AtPrime q))) ≃+*
      IsLocalRing.ResidueField (Localization.AtPrime q) :=
    Ideal.quotEquivOfEq hmap
  have hfac : eqQ.toRingHom.comp (algebraMap R _) =
      (IsLocalRing.ResidueField.map (Localization.localRingHom p q (algebraMap R S) hqp)).comp
        ((IsLocalRing.residue (Localization.AtPrime p)).comp
          (algebraMap R (Localization.AtPrime p))) := by
    refine RingHom.ext fun r ↦ ?_
    simp only [RingHom.comp_apply, IsLocalRing.ResidueField.map_residue,
      Localization.localRingHom_to_map]
    -- The algebra map into the quotient sends each element to its localized class.
    change eqQ (Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime q) r)) = _
    exact (Ideal.quotEquivOfEq_mk hmap (algebraMap R (Localization.AtPrime q) r)).trans
      (congrArg (IsLocalRing.residue (Localization.AtPrime q))
        (IsScalarTower.algebraMap_apply R S (Localization.AtPrime q) r))
  rw [← RingHom.quasiFinite_algebraMap]
  have hcomp : (eqQ.toRingHom.comp (algebraMap R _)).QuasiFinite := by
    rw [hfac]
    exact (RingHom.QuasiFinite.of_finite hfin).comp
      ((RingHom.QuasiFinite.of_finite
        (RingHom.Finite.of_surjective _ IsLocalRing.residue_surjective)).comp
        (RingHom.quasiFinite_algebraMap.mpr (.of_isLocalization p.primeCompl)))
  have hsymm := (RingHom.QuasiFinite.of_finite
    (RingHom.Finite.of_surjective eqQ.symm.toRingHom eqQ.symm.surjective)).comp hcomp
  simpa only [← RingHom.comp_assoc, RingEquiv.symm_toRingHom_comp_toRingHom,
    RingHom.id_comp] using hsymm

/-- A commutative square of local ring isomorphisms transports the maximal ideal equality
and finiteness of the residue-field map to the corresponding prime localizations. -/
theorem map_maximalIdeal_and_finite_residueField_of_comm
    {R S A B : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hqp : p = q.comap (algebraMap R S))
    (φ : A →+* B) [IsLocalHom φ]
    (eL : Localization.AtPrime p ≃+* A) (eR : Localization.AtPrime q ≃+* B)
    (hcomm : eR.toRingHom.comp (Localization.localRingHom p q (algebraMap R S) hqp) =
      φ.comp eL.toRingHom)
    (hmax : (IsLocalRing.maximalIdeal A).map φ = IsLocalRing.maximalIdeal B)
    (hfin : (IsLocalRing.ResidueField.map φ).Finite) :
    p.map (algebraMap R (Localization.AtPrime q)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q) ∧
      (IsLocalRing.ResidueField.map
        (Localization.localRingHom p q (algebraMap R S) hqp)).Finite := by
  refine ⟨?_, ?_⟩
  · apply eR.idealComapOrderIso.symm.injective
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
  · have heq : IsLocalRing.ResidueField.map (Localization.localRingHom p q (algebraMap R S) hqp) =
        (IsLocalRing.ResidueField.mapEquiv eR).symm.toRingHom.comp
          ((IsLocalRing.ResidueField.map φ).comp
            (IsLocalRing.ResidueField.mapEquiv eL).toRingHom) :=
      RingHom.ext fun z ↦ by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective z
        apply (IsLocalRing.ResidueField.mapEquiv eR).injective
        simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.apply_symm_apply, IsLocalRing.ResidueField.mapEquiv_apply,
          IsLocalRing.ResidueField.map_residue] using
          congrArg (IsLocalRing.residue B) (congrFun (congrArg DFunLike.coe hcomm) r)
    rw [heq]
    have hR := RingHom.Finite.of_surjective _ (IsLocalRing.ResidueField.mapEquiv eR).symm.surjective
    have hL := RingHom.Finite.of_surjective _ (IsLocalRing.ResidueField.mapEquiv eL).surjective
    exact hR.comp (hfin.comp hL)

/-- A finite type algebra is quasi-finite at a prime if the extended prime generates
the local maximal ideal and the residue field extension is finite. -/
theorem Algebra.QuasiFiniteAt.of_map_maximalIdeal_eq
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hqp : p = q.comap (algebraMap R S))
    (hmap : p.map (algebraMap R (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q))
    (hfin : (IsLocalRing.ResidueField.map
      (Localization.localRingHom p q (algebraMap R S) hqp)).Finite) :
    Algebra.QuasiFiniteAt R q := by
  have : Algebra.WeaklyQuasiFiniteAt R q := by
    have hunder : q.under R = p := hqp.symm
    rw [Algebra.weaklyQuasiFiniteAt_iff, hunder]
    exact quasiFinite_quotient_of_map_maximalIdeal_eq p q hqp hmap hfin
  exact Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt q
