/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Regularity from polynomial generators

An algebra with a finite family of polynomial generators over a regular ring is regular. In
particular, setting some of finitely many variables to zero in a polynomial ring over a regular
ring leaves a regular ring.
-/

public section

namespace TauCeti

/-- An algebra is regular if evaluation at a finite family is bijective and its base ring is
regular. -/
theorem isRegularRing_of_bijective_aeval {R A ι : Type*} [CommRing R] [IsRegularRing R]
    [CommRing A] [Algebra R A] [Finite ι] {f : ι → A}
    (hbij : Function.Bijective (MvPolynomial.aeval (R := R) f)) : IsRegularRing A :=
  IsRegularRing.of_ringEquiv (AlgEquiv.ofBijective _ hbij).toRingEquiv

end TauCeti

namespace MvPolynomial

/-- Setting the variables of a set `s` to zero in a polynomial ring in finitely many variables over
a regular ring leaves a regular ring: it is the polynomial ring in the remaining variables. -/
instance isRegularRing_quotient_span_X_image {R σ : Type*} [CommRing R] [IsRegularRing R]
    [Finite σ] (s : Set σ) :
    IsRegularRing (MvPolynomial σ R ⧸ Ideal.span ((X : σ → MvPolynomial σ R) '' s)) :=
  IsRegularRing.of_ringEquiv (quotientSpanXImageEquiv R s).symm.toRingEquiv

end MvPolynomial
