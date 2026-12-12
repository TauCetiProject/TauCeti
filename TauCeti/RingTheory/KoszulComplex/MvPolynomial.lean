/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.RingTheory.KoszulComplex.Regular
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# The Koszul complex of the polynomial variables

Over any commutative ring `R`, the variables `X₀, …, Xₙ₋₁` of `S = R[X₀, …, Xₙ₋₁]` form a weakly
regular sequence (`MvPolynomial.isWeaklyRegular_map_X`), so their Koszul complex

`0 → ⋀ⁿ Sⁿ → ⋯ → ⋀² Sⁿ → Sⁿ → S`

is acyclic in positive degrees, and with `TauCeti.koszulComplex.homologyZeroEquivSpan` it resolves
`S ⧸ (X₀, …, Xₙ₋₁) ≃ R`. In degree one this says that every relation `∑ᵢ aᵢ Xᵢ = 0` with
`aᵢ ∈ S` is an `S`-combination of the Koszul relations `Xⱼ eᵢ - Xᵢ eⱼ`. Reading `Xᵢ` as the symbol
of the partial derivative `∂ᵢ`, this describes the relations among constant-coefficient
differential operators built from the partial derivatives.

## Main results

* `TauCeti.koszulComplex.exactAt_X`: the Koszul complex of the polynomial variables is exact in
  every positive degree.

## References

* [The Stacks Project, Tag 062F](https://stacks.math.columbia.edu/tag/062F)
-/

public section

namespace TauCeti.koszulComplex

open MvPolynomial

/-- **The Koszul complex of the polynomial variables is acyclic in positive degrees**: for the
variables `X₀, …, Xₙ₋₁` of `R[X₀, …, Xₙ₋₁]`, over any commutative ring `R`, the Koszul complex
has `Hₖ₊₁ = 0` for every `k`. -/
theorem exactAt_X {R : Type*} [CommRing R] (n k : ℕ) :
    (koszulComplex (Fintype.linearCombination (MvPolynomial (Fin n) R)
      (X : Fin n → MvPolynomial (Fin n) R))).ExactAt (k + 1) :=
  exactAt_of_isWeaklyRegular _
    (by simpa only [List.ofFn_eq_map] using isWeaklyRegular_map_X _ (List.nodup_finRange n)) k

end TauCeti.koszulComplex
