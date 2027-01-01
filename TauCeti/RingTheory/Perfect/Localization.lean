/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.Defs
import TauCeti.RingTheory.Localization.Defs

/-!
# Localizations of perfect rings

A localization `S` of a perfect commutative semiring `R` is perfect, that is, if `x ↦ x ^ p` is
bijective on `R`, then it is bijective on `S`. This only uses the multiplication, so nothing is
assumed about the characteristic. No saturation of the submonoid is needed, and `S` may be the zero
ring.

## Main results

* `IsLocalization.perfectRing`: a localization of a perfect ring is perfect, and
  `Localization.perfectRing`, the instance for `Localization M`.
-/

public section

/-- A localization of a perfect commutative semiring is perfect. Here `PerfectRing R p` says that
the `p`-th power map of `R` is bijective; `p` need not be the exponential characteristic of `R`. -/
theorem IsLocalization.perfectRing {R : Type*} [CommSemiring R] (p : ℕ) [PerfectRing R p]
    (M : Submonoid R) (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization M S] :
    PerfectRing S p :=
  ⟨injective_pow M S PerfectRing.bijective_frobenius.injective,
    surjective_pow M S PerfectRing.bijective_frobenius.surjective⟩

/-- The localization of a perfect commutative semiring at a submonoid is perfect. -/
instance Localization.perfectRing {R : Type*} [CommSemiring R] (p : ℕ) [PerfectRing R p]
    (M : Submonoid R) : PerfectRing (Localization M) p :=
  IsLocalization.perfectRing p M _
