/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs

import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import TauCeti.RingTheory.Localization.Annihilator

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

* `IsLocalization.AtPrime.map_mul_of_not_le`: in a localization at a prime not containing `J`, the
  ideals `I J` and `I` have the same extension.

* `Ideal.annihilator_not_le_iff_isField_localization_atPrime`: the localization at a finitely
  generated prime is a field exactly when some element outside the prime annihilates it.

## Powers of a principal prime

For a prime element `π` of a commutative ring `A` without zero divisors, the contraction to `A` of
the `n`-th power of the maximal ideal of the localization at `(π)` is `(π ^ n)`: the symbolic
powers of a principal prime are its ordinary powers.

* `Localization.AtPrime.under_maximalIdeal_pow_eq_span_pow`: `(𝔪 ^ n) ∩ A = (π ^ n)` for the
  localization at `(π)`.

## Units

* `Units.ext_of_localization_atPrime`: two units are equal if their images in the localization at
  every prime ideal are equal.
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

/-- The localization at a finitely generated prime ideal is a field exactly when the
annihilator of the prime contains an element outside it. -/
theorem annihilator_not_le_iff_isField_localization_atPrime {A : Type*} [CommSemiring A]
    (P : Ideal A) [P.IsPrime] (hfg : P.FG) :
    ¬ P.annihilator ≤ P ↔ IsField (Localization.AtPrime P) := by
  have := Module.Finite.of_fg hfg
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    ← Submodule.annihilator_eq_top_iff]
  unfold Submodule.annihilator
  rw [IsLocalizedModule.annihilator_eq_map P.primeCompl (Localization.AtPrime P)
      (Algebra.idealMap (Localization.AtPrime P) P), not_iff_comm]
  exact (IsLocalization.map_algebraMap_ne_top_iff_disjoint P.primeCompl
    (Localization.AtPrime P) P.annihilator).trans Set.disjoint_compl_left_iff_subset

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

/-- In a localization at a prime `p` not containing `J`, the factor `J` becomes the unit ideal, so
`I J` and `I` have the same extension. -/
theorem map_mul_of_not_le {R : Type*} [CommSemiring R] (S : Type*) [CommSemiring S] [Algebra R S]
    (I : Ideal R) {J p : Ideal R} [p.IsPrime] [IsLocalization.AtPrime S p] (h : ¬ J ≤ p) :
    (I * J).map (algebraMap R S) = I.map (algebraMap R S) := by
  rw [Ideal.map_mul, map_eq_top_of_not_le S h, Ideal.mul_top]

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

end IsLocalization.AtPrime

/-- **Units are determined by localizations.** Two units of a commutative semiring `R` are equal if
their images in the localization at every prime ideal are equal. -/
theorem Units.ext_of_localization_atPrime {R : Type*} [CommSemiring R] {u v : Rˣ}
    (h : ∀ p : PrimeSpectrum R,
      Units.map
          (algebraMap R (Localization.AtPrime p.asIdeal) : R →* Localization.AtPrime p.asIdeal) u =
        Units.map
          (algebraMap R (Localization.AtPrime p.asIdeal) : R →* Localization.AtPrime p.asIdeal) v) :
    u = v :=
  Units.ext <| PrimeSpectrum.toPiLocalization_injective R <| funext fun p ↦
    congrArg Units.val (h p)
