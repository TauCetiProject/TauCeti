/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PruferDomain.Basic
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Finitely generated fractional ideals of a Prüfer domain

In a Prüfer domain `R`, every nonzero fractional ideal that is finitely generated as an
`R`-module is invertible. The proof passes to the integral numerator `FractionalIdeal.num`.

## Main statements

* `TauCeti.IsPruferDomain.isUnit_of_fg`: every nonzero finitely generated fractional ideal of a
  Prüfer domain is invertible.

## References

* The reduction to the integral numerator by `FractionalIdeal.equivNumOfIsLocalization` is the
  argument of Mathlib's `FractionalIdeal.fg_of_isNoetherianRing`.
-/

public section

open scoped nonZeroDivisors

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R]

/-- In a Prüfer domain, every nonzero finitely generated fractional ideal is invertible. -/
theorem IsPruferDomain.isUnit_of_fg {K : Type*} [CommRing K] [Algebra R K] [IsFractionRing R K]
    [IsPruferDomain R] {I : FractionalIdeal R⁰ K} (hI : (I : Submodule R K).FG) (h0 : I ≠ 0) :
    IsUnit I := by
  -- `K` is a field, so Mathlib's `FractionalIdeal.num_eq_zero_iff` applies.
  let : Field K := IsFractionRing.toField R
  -- `I` is isomorphic to its integral numerator `I.num`, which is invertible exactly when `I` is.
  have hnum : I.num.FG := by
    have : Module.Finite R I := Module.Finite.iff_fg.2 hI
    -- `Ideal.FG` unfolds to `Submodule.FG` of the ideal as an `R`-submodule of `R`.
    exact Module.Finite.iff_fg.1 (.equiv I.equivNumOfIsLocalization)
  exact FractionalIdeal.isUnit_num_iff.1 ((isPruferDomain_iff R K).1 ‹_› _ hnum
    fun hnum0 => h0 (FractionalIdeal.num_eq_zero_iff.1 hnum0))

end TauCeti
