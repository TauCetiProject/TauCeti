/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# Regularity from polynomial generators

An algebra with a finite family of polynomial generators over a regular ring is regular.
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
