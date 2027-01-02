/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.Derivation.HasseSchmidt.Basic
import TauCeti.RingTheory.LaurentSeries.HasseDeriv

/-!
# The Hasse--Schmidt derivation of Laurent series

The Hasse derivatives `LaurentSeries.hasseDeriv R k` of Laurent series over a commutative
`R`-algebra `T` satisfy the higher Leibniz rule (`LaurentSeries.hasseDeriv_mul`). So they are the
components of a Hasse--Schmidt derivation of infinite order from `T⸨X⸩` to itself. This is the
analogue for Laurent series of `TauCeti.HasseSchmidtDerivation.hasseDeriv` for polynomials.

## Main definitions

* `TauCeti.LaurentSeries.hasseSchmidtDerivation`: the Hasse derivatives of Laurent series over a
  commutative ring as a Hasse--Schmidt derivation.
-/

public section

noncomputable section

open scoped LaurentSeries

-- Match the coefficientwise algebra structure used by formal currents.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.LaurentSeries

open _root_.LaurentSeries

variable (R T : Type*) [CommRing R] [CommRing T] [Algebra R T]

/-- The Hasse derivatives of Laurent series over a commutative ring, as a Hasse--Schmidt derivation
of infinite order. -/
def hasseSchmidtDerivation : HasseSchmidtDerivation R T⸨X⸩ T⸨X⸩ ⊤ where
  toFun k := hasseDeriv R k
  zeroth_map_one' := by ext n; simp
  leibniz' k _ f g := by
    have h (k : ℕ) (f : T⸨X⸩) : hasseDeriv R k f = hasseDeriv T k f := by ext n; simp
    simp only [h]
    exact hasseDeriv_mul k f g
  eq_zero_of_lt' k hk := by simp at hk

@[simp]
theorem hasseSchmidtDerivation_apply (k : ℕ) (f : T⸨X⸩) :
    hasseSchmidtDerivation R T k f = hasseDeriv R k f := (rfl)

end TauCeti.LaurentSeries
