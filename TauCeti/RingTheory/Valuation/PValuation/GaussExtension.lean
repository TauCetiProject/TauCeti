/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Gauss.Valuation.RatFunc
public import TauCeti.RingTheory.Valuation.PValuation.Basic

/-!
# The Gauss extension is not a p-valuation

A p-valuation has a finite residue field. The Gauss extension of a valuation `v` on `K` to the
rational function field `K(X)` has residue field `k(X)`, with `k` the residue field of `v`, and
`k(X)` is infinite even when `k` is finite. So the Gauss extension is never a p-valuation,
whatever `v` is.

## Main results

* `Valuation.not_isPValuation_gaussRatFunc`: the Gauss extension of any valuation to `K(X)` is not
  a p-valuation, for any `p` and `d`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, §2.
-/

public section

open IsLocalRing

namespace Valuation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- The Gauss extension of a valuation `v` on `K` to `K(X)` is not a p-valuation of any p-rank,
since its residue field is infinite. -/
@[simp]
theorem not_isPValuation_gaussRatFunc (p d : ℕ) :
    ¬ TauCeti.IsPValuation p d (v.gaussRatFunc 1).valuationSubring :=
  fun h ↦ have := h.finite_residueField
    not_finite (ResidueField (v.gaussRatFunc 1).valuationSubring)

end Valuation
