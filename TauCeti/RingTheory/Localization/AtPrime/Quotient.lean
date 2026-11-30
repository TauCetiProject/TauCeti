/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Ideal

/-!
# Localizations at primes of quotients

Localization at a prime commutes with quotients: for an ideal `J` of a commutative ring `R`, a
prime ideal `Q` of `R ⧸ J`, and a localization `S` of `R` at the preimage of `Q` in `R`, the
quotient `S ⧸ J S` is a localization of `R ⧸ J` at `Q`.

## Main results

* `Ideal.isLocalization_atPrime_quotient`: `S ⧸ J S` is a localization of `R ⧸ J` at `Q`.
-/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Localization at a prime commutes with quotients: if `Q` is a prime ideal of `R ⧸ J` and `S` is
a localization of `R` at the preimage of `Q`, then `S ⧸ J S` is a localization of `R ⧸ J` at
`Q`. -/
instance isLocalization_atPrime_quotient (J : Ideal R) (Q : Ideal (R ⧸ J)) [Q.IsPrime]
    [IsLocalization.AtPrime S (Q.comap (Ideal.Quotient.mk J))] :
    IsLocalization.AtPrime (S ⧸ J.map (algebraMap R S)) Q := by
  have h := (inferInstance : IsLocalization
    (Algebra.algebraMapSubmonoid (R ⧸ J) (Q.comap (Ideal.Quotient.mk J)).primeCompl)
    (S ⧸ J.map (algebraMap R S)))
  rwa [Algebra.algebraMapSubmonoid, Ideal.Quotient.algebraMap_eq,
    Ideal.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective Q] at h

end Ideal
