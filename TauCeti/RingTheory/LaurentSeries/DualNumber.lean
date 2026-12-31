/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.DualNumber
public import TauCeti.RingTheory.HahnSeries.DualNumber
public import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Laurent series with dual-number coefficients

A Laurent series over the dual numbers `A[ε]` is a dual number over the Laurent series over `A`
(`HahnSeries.dualNumberEquiv`). This file shows that the derivative `d/dt` can be computed on either
side.

## Main results

* `HahnSeries.mapCoeffsToDualNumber_dualNumberEquiv`: the isomorphism `A[ε]⸨t⸩ ≃ A⸨t⸩[ε]` is
  compatible with `d/dt`.
-/

public section

open DualNumber TauCeti
open scoped LaurentSeries

namespace HahnSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `dualNumberEquiv`.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- The isomorphism `A[ε]⸨t⸩ ≃ A⸨t⸩[ε]` intertwines the derivative `d/dt` of Laurent series over
`A[ε]` with the derivative of Laurent series over `A`, applied to both parts of a dual number. -/
theorem mapCoeffsToDualNumber_dualNumberEquiv (k : Type*) {A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (f : A[ε]⸨X⸩) :
    (relativeLaurentSeriesDerivation k A).mapCoeffsToDualNumber (dualNumberEquiv k f) =
      dualNumberEquiv k (relativeLaurentSeriesDerivation k A[ε] f) := by
  ext n <;> simp

end HahnSeries
