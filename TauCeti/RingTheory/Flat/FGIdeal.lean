/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Ideal.Free

/-!
# Finitely generated flat ideals of local rings

Over a local ring a finite flat module is free (`Module.free_of_flat_of_isLocalRing`), and a free
ideal is principal (`Ideal.isPrincipal_of_free`). So a finitely generated flat ideal of a local
ring is principal.

## Main statements

* `Ideal.isPrincipal_of_flat_of_isLocalRing`: a finitely generated flat ideal of a local ring is
  principal.

## References

* H. Lombardi and C. Quitté, *Commutative algebra: constructive methods. Finite projective
  modules*, [arXiv:1605.04832v4](https://arxiv.org/abs/1605.04832v4): Proposition VIII-4.1
  (p. 460).
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R]

/-- A finitely generated flat ideal of a local ring is principal. -/
theorem isPrincipal_of_flat_of_isLocalRing [IsLocalRing R] {I : Ideal R} (hI : I.FG)
    [Module.Flat R I] : I.IsPrincipal :=
  have : Module.Finite R I := Module.Finite.iff_fg.2 hI
  have : Module.Free R I := Module.free_of_flat_of_isLocalRing
  I.isPrincipal_of_free

end Ideal
