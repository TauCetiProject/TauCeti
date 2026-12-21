/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.Finite

import Mathlib.RingTheory.Localization.Ideal

/-!
# Localizations at prime ideals

## The algebra structure between localizations at primes lying over each other

For a prime `P` of an `A`-algebra `B` lying over a prime `p` of `A`, Mathlib's
`Localization.AtPrime.algebraOfLiesOver p P` makes `Localization.AtPrime P` an algebra over
`Localization.AtPrime p`. It is not an instance, so statements involving it may meet another
algebra structure between the same localizations.

## Main results

* `Localization.AtPrime.algebraOfLiesOver_eq`: every algebra structure on
  `Localization.AtPrime P` over `Localization.AtPrime p` compatible with that of `A` is
  `Localization.AtPrime.algebraOfLiesOver p P`.

* `Localization.map_eq_maximalIdeal_of_comm`: transport a maximal-ideal equality to
  the localization at a prime.
* `Localization.finite_residueFieldMap_of_comm`: transport finiteness of a residue field map
  to the localization at a prime.

## Powers of a principal prime

For a prime element `π` of a commutative ring `A` without zero divisors, the contraction to `A` of
the `n`-th power of the maximal ideal of the localization at `(π)` is `(π ^ n)`: the symbolic
powers of a principal prime are its ordinary powers.

* `Localization.AtPrime.under_maximalIdeal_pow_eq_span_pow`: `(𝔪 ^ n) ∩ A = (π ^ n)` for the
  localization at `(π)`.
-/

public section

namespace Localization.AtPrime

/-- Every algebra structure on `Localization.AtPrime P` over `Localization.AtPrime p` compatible
with that of `A` is `Localization.AtPrime.algebraOfLiesOver p P`. -/
theorem algebraOfLiesOver_eq {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [alg : Algebra (Localization.AtPrime p) (Localization.AtPrime P)]
    [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime P)] :
    algebraOfLiesOver p P = alg :=
  Algebra.algebra_ext _ _ <| RingHom.ext_iff.mp (algebraMap_eq p P).symm

/-- **Symbolic powers of a principal prime.** For a prime element `π` of a commutative ring
without zero divisors and `𝔭 = (π)`, the contraction of the `n`-th power of the maximal ideal of
`A_𝔭` is `(π ^ n)`. -/
theorem under_maximalIdeal_pow_eq_span_pow {A : Type*} [CommRing A] [IsCancelMulZero A]
    {𝔭 : Ideal A} [𝔭.IsPrime] {π : A} (hπ : Prime π) (h𝔭 : 𝔭 = Ideal.span {π}) (n : ℕ) :
    (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ n).under A = Ideal.span {π ^ n} := by
  subst h𝔭
  ext x
  rw [Ideal.under_def, Ideal.mem_comap, ← map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Ideal.span {π}).primeCompl,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨fun ⟨s, hs, hsx⟩ ↦ hπ.pow_dvd_of_dvd_mul_left n ?_ (Ideal.mem_span_singleton.mp hsx),
    fun hx ↦ ⟨1, Submonoid.one_mem _, by rwa [one_mul, Ideal.mem_span_singleton]⟩⟩
  rwa [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton] at hs

end Localization.AtPrime

namespace Localization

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
    simp only [f, hcomm]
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
