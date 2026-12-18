/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The residue field of power series over a finite field

The power series ring `k⟦X⟧` over a field `k` is a discrete valuation ring with residue field `k`
(`PowerSeries.residueFieldOfPowerSeries`). So over a finite field the residue field is finite,
and the instance `TauCeti.IsDiscreteValuationRing.hasFiniteQuotients` then shows that `k⟦X⟧` has
finite quotients: `k⟦X⟧ ⧸ I` is finite for every nonzero ideal `I`, which is `(X ^ n)` for some
`n`. This is the ring `Ω(ℤ_p) = 𝔽_p⟦T⟧` of Iwasawa theory in characteristic `p`.

## Main results

* `PowerSeries.finite_residueField`: over a finite field `k`, the residue field of `k⟦X⟧` is
  finite.
-/

public section

namespace PowerSeries

/-- Over a finite field `k`, the residue field of the discrete valuation ring `k⟦X⟧`, which is
`k`, is finite. -/
instance finite_residueField {k : Type*} [Field k] [Finite k] :
    Finite (IsLocalRing.ResidueField k⟦X⟧) :=
  .of_equiv k residueFieldOfPowerSeries.symm.toEquiv

end PowerSeries
