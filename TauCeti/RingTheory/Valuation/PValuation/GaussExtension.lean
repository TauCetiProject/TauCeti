/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.Polynomial.Gauss.Valuation.RatFunc
public import TauCeti.RingTheory.Valuation.PValuation.Basic
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# The Gauss extension is not a p-valuation

A p-valuation has a finite residue field. The Gauss extension of a valuation `v` on `K` to the
rational function field `K(X)` has residue field `k(X)`, with `k` the residue field of `v`, which
is infinite. So the Gauss extension is never a p-valuation, whatever `v` is.

For `ℚ_[p]` with its `p`-adic valuation, which has p-rank `1`, the Gauss extension to `ℚ_[p](X)`
has as residue field the rational function field over the residue field `𝔽_p` of `ℤ_[p]`
(`Valuation.gaussRatFuncResidueFieldEquiv`). Since `p` lies in its maximal ideal, its valuation
ring modulo `p` is infinite, so that its cardinality in the sense of `Nat.card` is `0`, no power
`p ^ d` with `d ≥ 1`.

## Main results

* `Valuation.not_isPValuation_gaussRatFunc`: the Gauss extension of any valuation to `K(X)` is not
  a p-valuation, for any `p` and `d`.
* `Valuation.natCard_quotient_span_natCast_gaussRatFunc`: if `v p < 1`, the valuation ring of the
  Gauss extension modulo `p` is infinite, so its `Nat.card` is `0`.
* `Padic.natCard_quotient_span_natCast_gaussRatFunc_mulValuation`: the valuation ring of the Gauss
  extension of the `p`-adic valuation to `ℚ_[p](X)` modulo `p` has `Nat.card` equal to `0`, as it
  is infinite.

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
theorem not_isPValuation_gaussRatFunc (p d : ℕ) :
    ¬ TauCeti.IsPValuation p d (v.gaussRatFunc 1).valuationSubring :=
  fun h ↦ have := h.finite_residueField
    not_finite (ResidueField (v.gaussRatFunc 1).valuationSubring)

/-- If `v p < 1`, the valuation ring of the Gauss extension of `v` to `K(X)` modulo `p` is
infinite, so its `Nat.card` is `0`. -/
theorem natCard_quotient_span_natCast_gaussRatFunc {p : ℕ} (hp : v p < 1) :
    Nat.card ((v.gaussRatFunc 1).valuationSubring ⧸
      Ideal.span {(p : (v.gaussRatFunc 1).valuationSubring)}) = 0 := by
  have hmem : (p : (v.gaussRatFunc 1).valuationSubring) ∈ maximalIdeal _ := by
    rw [mem_maximalIdeal, mem_nonunits_iff,
      (valuationSubring.integers _).isUnit_iff_valuation_eq_one, map_natCast,
      ← map_natCast (RatFunc.C (K := K)), gaussRatFunc_C]
    exact hp.ne
  have := TauCeti.infinite_quotient_of_le_maximalIdeal
    ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  exact Nat.card_eq_zero_of_infinite

end Valuation

namespace Padic

variable (p : ℕ) [Fact p.Prime]

/-- The valuation ring of the Gauss extension of the `p`-adic valuation to `ℚ_[p](X)` modulo `p`
is infinite, so its `Nat.card` is `0`, which is no power `p ^ d` with `d ≥ 1`. -/
theorem natCard_quotient_span_natCast_gaussRatFunc_mulValuation :
    Nat.card (((mulValuation (p := p)).gaussRatFunc 1).valuationSubring ⧸
      Ideal.span {(p : ((mulValuation (p := p)).gaussRatFunc 1).valuationSubring)}) = 0 :=
  mulValuation.natCard_quotient_span_natCast_gaussRatFunc <| by
    simpa using (norm_lt_norm_iff_mulValuation_lt (x := (p : ℚ_[p])) (y := 1)).mp
      (by simpa using norm_p_lt_one (p := p))

end Padic
