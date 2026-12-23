/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.Algebra.Algebra.Epi

/-!
# Epi algebras are formally unramified

An epi `R`-algebra `A` (`Algebra.IsEpi R A`) is formally unramified: two `R`-algebra maps out of
`A` into any commutative `R`-algebra agree as soon as they agree on the image of `R`, which they
always do. In particular a monomorphism of affine schemes is formally unramified.

## Main results

* `Algebra.FormallyUnramified.of_isEpi`: an epi algebra is formally unramified.
-/

public section

namespace Algebra.FormallyUnramified

/-- An epi algebra is formally unramified: algebra maps out of it are determined by the structure
map. -/
instance of_isEpi {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsEpi R A] :
    Algebra.FormallyUnramified R A :=
  iff_comp_injective.mpr fun _ _ _ _ _ _ _ _ ↦ AlgHom.toRingHom_injective <|
    Algebra.IsEpi.ringHom_ext <| (AlgHom.comp_algebraMap _).trans (AlgHom.comp_algebraMap _).symm

end Algebra.FormallyUnramified
