/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.LaurentSeries.Valuation.Basic

/-!
# Rescaling invariance of the real order valuation on Laurent series

Rescaling `f(X) ↦ f(a X)` by a unit preserves the order of a formal Laurent series and therefore
preserves `LaurentSeries.realAddVal`. This file records both the direct rescaling invariance and
the cyclic `Multiplicative ℤ`-action invariance used for `q`-difference operators.
-/

public section

open scoped LaurentSeries

namespace LaurentSeries

/-- Rescaling a formal Laurent series by a unit preserves `LaurentSeries.realAddVal`. -/
theorem realAddVal_rescale {R : Type*} [CommRing R] [IsDomain R] (a : Rˣ) (f : R⸨X⸩) :
    realAddVal R (TauCeti.LaurentSeries.rescale a f) = realAddVal R f := by
  rw [realAddVal_apply, realAddVal_apply, TauCeti.LaurentSeries.orderTop_rescale]

/-- The cyclic rescaling action `TauCeti.LaurentSeries.zpowersRescaleAction q` preserves
`LaurentSeries.realAddVal`. -/
theorem realAddVal_zpowersRescaleAction_smul {k : Type*} [CommRing k] [IsDomain k]
    (q : kˣ) (a : Multiplicative ℤ) (f : k⸨X⸩) :
    letI := TauCeti.LaurentSeries.zpowersRescaleAction q
    realAddVal k (a • f) = realAddVal k f := by
  let _ := TauCeti.LaurentSeries.zpowersRescaleAction q
  rw [TauCeti.LaurentSeries.zpowersRescaleAction_smul, realAddVal_rescale]

end LaurentSeries
