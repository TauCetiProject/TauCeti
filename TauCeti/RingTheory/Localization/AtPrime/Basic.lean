/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.RingTheory.Ideal.Quotient.Operations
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

* `Ideal.map_algebraMap_atPrime_eq_map_maximalIdeal`: extension of
  a prime ideal to a localization over it factors through the maximal ideal at the prime.

* `IsLocalization.AtPrime.algebraMap_quotient_mk_eq_zero_iff`: an element of `B ⧸ I` vanishes in a
  localization at the image of an ideal `𝔭 ≥ I` iff some element outside `𝔭` multiplies it into
  `I`.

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

namespace Ideal

/-- Extending `p` to the localization at a prime lying over it is the same as extending the
maximal ideal at `p` along the induced local ring homomorphism. -/
theorem map_algebraMap_atPrime_eq_map_maximalIdeal
    {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hqp : p = q.comap (algebraMap R S)) :
    p.map (algebraMap R (Localization.AtPrime q)) =
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
        (Localization.localRingHom p q (algebraMap R S) hqp) := by
  have hloc : (Localization.localRingHom p q (algebraMap R S) hqp).comp
      (algebraMap R (Localization.AtPrime p)) = algebraMap R (Localization.AtPrime q) :=
    RingHom.ext fun r ↦ by
      rw [RingHom.comp_apply, Localization.localRingHom_to_map,
        IsScalarTower.algebraMap_apply R S (Localization.AtPrime q)]
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p),
    Ideal.map_map, hloc]

end Ideal

namespace IsLocalization.AtPrime

/-- The quotient by a prime embeds into the residue field of a localization at that prime. -/
theorem quotient_lift_residue_injective {B L : Type*}
    [CommRing B] [CommRing L] [IsLocalRing L] [Algebra B L]
    (𝔭 : Ideal B) [𝔭.IsPrime] [IsLocalization.AtPrime L 𝔭]
    (h : ∀ b ∈ 𝔭, ((IsLocalRing.residue L).comp (algebraMap B L)) b = 0) :
    Function.Injective
      (Ideal.Quotient.lift 𝔭 ((IsLocalRing.residue L).comp (algebraMap B L)) h) :=
  RingHom.lift_injective_of_ker_le_ideal 𝔭 h fun b hb ↦
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L 𝔭 b).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp hb)

/-- In a localization of `B ⧸ I` at the image of an ideal `𝔭` containing `I`, the image of
`Ideal.Quotient.mk I a` vanishes if and only if some element outside `𝔭` multiplies `a` into
`I`. -/
theorem algebraMap_quotient_mk_eq_zero_iff {B L : Type*} [CommRing B] [CommSemiring L]
    {I 𝔭 : Ideal B} (hI : I ≤ 𝔭) [Algebra (B ⧸ I) L]
    [(𝔭.map (Ideal.Quotient.mk I)).IsPrime]
    [IsLocalization.AtPrime L (𝔭.map (Ideal.Quotient.mk I))] {a : B} :
    algebraMap (B ⧸ I) L (Ideal.Quotient.mk I a) = 0 ↔ ∃ t ∉ 𝔭, t * a ∈ I := by
  let 𝔮 : Ideal (B ⧸ I) := 𝔭.map (Ideal.Quotient.mk I)
  rw [IsLocalization.map_eq_zero_iff 𝔮.primeCompl L]
  constructor
  · rintro ⟨t', ht'⟩
    obtain ⟨t, ht_eq⟩ := Ideal.Quotient.mk_surjective (t' : B ⧸ I)
    exact ⟨t, fun h ↦ t'.property (ht_eq ▸ Ideal.mem_map_of_mem _ h),
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul, ht_eq]; exact ht')⟩
  · rintro ⟨t, ht, hmem⟩
    refine ⟨⟨Ideal.Quotient.mk I t, fun h ↦ ht ((Ideal.comap_map_mk hI).le h)⟩, ?_⟩
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

end IsLocalization.AtPrime
