/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bezout
public import Mathlib.RingTheory.FractionalIdeal.Inverse

/-!
# Prüfer domains

A Prüfer domain is an integral domain `R` in which every nonzero finitely generated ideal is
invertible, as a fractional ideal of the fraction field of `R`. This file defines the class and
shows that Bézout domains, so in particular fields, principal ideal domains and valuation rings,
are Prüfer domains. The invertibility of finitely generated fractional ideals is in
`TauCeti/RingTheory/PruferDomain/FractionalIdeal.lean`, the characterizations by ideals with two
generators and by localizations are in `TauCeti/RingTheory/PruferDomain/Localization.lean`, those
by ideal arithmetic are in `TauCeti/RingTheory/PruferDomain/Ideal.lean`, and the comparison with
Dedekind domains is in `TauCeti/RingTheory/PruferDomain/Dedekind.lean`.

## Main definitions

* `TauCeti.IsPruferDomain R`: every nonzero finitely generated ideal of `R` is a unit in
  `FractionalIdeal R⁰ (FractionRing R)`.

## Main statements

* `TauCeti.isPruferDomain_iff`: the definition for an arbitrary fraction ring `K` of `R`.
* `TauCeti.IsPruferDomain.coeIdeal_mul_inv`: `I * I⁻¹ = 1` for a nonzero finitely generated
  ideal `I`.
* `TauCeti.IsPruferDomain.of_isBezout`: Bézout domains are Prüfer domains.

## References

* F. Gotti, *Ideal theory and Prüfer domains: Prüfer domains I*, lecture notes, MIT,
  [author's page](https://math.mit.edu/~fgotti/docs/Courses/B.%20Ideal%20Theory/14.%20Prufer%20Domains%20I/Prufer%20Domain%20I.pdf):
  Definition 1.
-/

public section

open scoped nonZeroDivisors

namespace TauCeti

/-- A Prüfer domain is an integral domain in which every nonzero finitely generated ideal `I` is
invertible: its image in the fractional ideals of `FractionRing R` is a unit. -/
class IsPruferDomain (R : Type*) [CommRing R] [IsDomain R] : Prop where
  /-- Every nonzero finitely generated ideal is an invertible fractional ideal. -/
  isUnit_coeIdeal : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
    IsUnit (I : FractionalIdeal R⁰ (FractionRing R))

variable {R : Type*} [CommRing R] [IsDomain R]

variable (R) in
/-- The definition of a Prüfer domain, for an arbitrary fraction ring `K` of `R`. -/
theorem isPruferDomain_iff (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K] :
    IsPruferDomain R ↔ ∀ I : Ideal R, I.FG → I ≠ ⊥ → IsUnit (I : FractionalIdeal R⁰ K) := by
  have (I : Ideal R) : IsUnit (I : FractionalIdeal R⁰ K) ↔
      IsUnit (I : FractionalIdeal R⁰ (FractionRing R)) := by
    rw [← FractionalIdeal.canonicalEquiv_coeIdeal R⁰ K (FractionRing R) I]
    exact (isUnit_map_iff (FractionalIdeal.canonicalEquiv R⁰ K (FractionRing R)) _).symm
  simp only [this]
  exact ⟨fun h => h.isUnit_coeIdeal, fun h => ⟨h⟩⟩

/-- In a Prüfer domain, a nonzero finitely generated ideal `I` satisfies `I * I⁻¹ = 1` as a
fractional ideal of any fraction field `K`. -/
theorem IsPruferDomain.coeIdeal_mul_inv (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [IsPruferDomain R] {I : Ideal R} (hI : I.FG) (h0 : I ≠ ⊥) :
    (I : FractionalIdeal R⁰ K) * (I : FractionalIdeal R⁰ K)⁻¹ = 1 :=
  (FractionalIdeal.mul_inv_cancel_iff_isUnit K).2 ((isPruferDomain_iff R K).1 ‹_› I hI h0)

/-- A Bézout domain is a Prüfer domain. -/
instance (priority := 100) IsPruferDomain.of_isBezout [IsBezout R] : IsPruferDomain R where
  isUnit_coeIdeal I hI h0 := by
    -- The principal ideal `I` gives a principal submodule of the fraction field.
    have := (IsFractionRing.coeSubmodule_isPrincipal R (FractionRing R)).2
      (IsBezout.isPrincipal_of_FG I hI)
    rw [← FractionalIdeal.coeToSubmodule_coeIdeal (S := R⁰) I] at this
    exact (FractionalIdeal.mul_inv_cancel_iff_isUnit _).1
      (FractionalIdeal.invertible_of_principal _ _ (FractionalIdeal.coeIdeal_ne_zero.mpr h0))

end TauCeti
