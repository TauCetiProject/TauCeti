/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Small.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Small quotients by two-sided ideals

The quotient of a possibly nonunital ring can be represented in any universe
in which the original ring is small.
-/

public section

universe v

/-- If a possibly nonunital ring `A` is `v`-small, so is its quotient `A ⧸ J`
by any two-sided ideal `J`. -/
instance TwoSidedIdeal.smallQuotient {A : Type*} [NonUnitalRing A] [Small.{v} A]
    (J : TwoSidedIdeal A) : Small.{v} (A ⧸ J) :=
  small_of_surjective (TwoSidedIdeal.Quotient.mk_surjective J)
