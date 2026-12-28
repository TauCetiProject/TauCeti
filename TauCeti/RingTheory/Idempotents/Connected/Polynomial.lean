/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.Polynomial.Idempotent
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Connected prime spectra and polynomial contractions

An idempotent polynomial over a commutative ring is constant as soon as one of its values is zero or
one. Hence the spectrum of a ring is connected if a family of ring endomorphisms parametrised by the
affine line contracts it to a connected space.

## Main results

* `TauCeti.connectedSpace_primeSpectrum_of_polynomial_contraction`: a contraction `R → R[X]` which
  factors through a ring with connected spectrum at `X = 0` shows that `Spec R` is connected.
-/

public section

namespace TauCeti

open _root_.Polynomial

/-- **Connectedness along a contraction.** Let `a : R → R[X]` be a ring homomorphism which is the
identity at `X = 1` and which at `X = 0` factors through a ring `S` with connected spectrum. Then
the spectrum of `R` is connected. Geometrically, `a` is a map `𝔸¹ × Spec R → Spec R` contracting
`Spec R` to the image of the connected space `Spec S`. -/
theorem connectedSpace_primeSpectrum_of_polynomial_contraction {R S : Type*} [CommRing R]
    [CommRing S] [ConnectedSpace (PrimeSpectrum S)] (a : R →+* R[X]) (π : R →+* S)
    (θ : S →+* R) (h₁ : ∀ r, (a r).eval 1 = r) (h₀ : ∀ r, (a r).eval 0 = θ (π r)) :
    ConnectedSpace (PrimeSpectrum R) := by
  have : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have : Nontrivial R := π.domain_nontrivial
  refine connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr fun e he ↦ ?_
  rcases (he.map π).eq_zero_or_eq_one_of_preconnectedSpace with h | h
  · refine .inl ?_
    rw [← h₁ e, eq_zero_of_isIdempotentElem_of_eval_eq_zero (he.map a) (r := 0)
      (by rw [h₀, h, map_zero]), eval_zero]
  · refine .inr ?_
    rw [← h₁ e, eq_one_of_isIdempotentElem_of_eval_eq_one (he.map a) (r := 0)
      (by rw [h₀, h, map_one]), eval_one]

end TauCeti
