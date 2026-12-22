/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselization.ValuedField
public import TauCeti.RingTheory.Valuation.PValuation.Basic

/-!
# The henselization of a p-valued field

A valuation subring `V` of a field `K` is a p-valuation of p-rank `d` exactly when its
henselization `Vʰ`, as a valuation subring of the henselization `Kʰ = Frac Vʰ` of `(K, V)`, is a
p-valuation of p-rank `d`.

The p-rank is read off from the quotient by `p`, and henselization does not change the order of
`V ⧸ pV` (`ValuationSubring.natCard_quotient_span_natCast_henselization`): when this quotient is
finite it is an Artinian quotient of the local ring `V`, which henselization preserves, and when
it is infinite it injects into `Vʰ ⧸ pVʰ` by faithful flatness. The field `Kʰ` contains `K`, so
the two have the same characteristic.

Prestel and Roquette deduce the forward direction from the henselization being an immediate
extension; the argument here only uses the quotient by `p` and needs no comparison of value
groups.

## Main results

* `TauCeti.isPValuation_henselization_iff`: `Vʰ` is a p-valuation of p-rank `d` if and only if
  `V` is.
* `TauCeti.IsPValuation.henselization`: the henselization of a p-valuation of p-rank `d` is a
  p-valuation of p-rank `d`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, §2.
-/

public section

open IsLocalRing

namespace TauCeti

variable {K : Type*} [Field K] {p d : ℕ} {V : ValuationSubring K}

/-- **The henselization of a p-valued field is p-valued of the same p-rank**: `V` is a
p-valuation of p-rank `d` on `K` if and only if its henselization `Vʰ` is a p-valuation of p-rank
`d` on the henselization `Kʰ` of `(K, V)`. -/
theorem isPValuation_henselization_iff :
    IsPValuation p d V.henselization ↔ IsPValuation p d V := by
  rw [isPValuation_iff, isPValuation_iff, V.natCard_quotient_span_natCast_henselization,
    ← RingHom.charZero_iff (algebraMap K V.HenselizationField).injective]

/-- The henselization of a p-valuation of p-rank `d` is a p-valuation of p-rank `d`. -/
theorem IsPValuation.henselization (h : IsPValuation p d V) :
    IsPValuation p d V.henselization :=
  isPValuation_henselization_iff.mpr h

end TauCeti
