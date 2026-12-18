/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# The hook-length formula for the rank of a Specht module

Over a nontrivial commutative ring `R`, the standard polytabloid basis gives the Specht module
`S^μ` rank equal to the number `f^μ` of standard Young tableaux of shape `μ`
(`TauCeti.finrank_spechtModule`). The hook-length formula
(`TauCeti.standardCount_mul_prod_hookLength`) computes this rank from the shape alone:

`rank_R S^μ · ∏_{c ∈ μ} hookLength μ c = n !`.

The quotient `n ! / ∏ hooks` is taken in `ℕ`, not in `R`. For example, in characteristic three
the shape `(2, 1)` has rank two even though its hook product `3 · 1 · 1` vanishes in `R`.
One can also cast the rank into any semifield of characteristic zero and divide there.

## Main results

* `TauCeti.finrank_spechtModule_mul_prod_hookLength`: **the hook-length formula for the rank
  of a Specht module**, in multiplicative form.
* `TauCeti.finrank_spechtModule_eq_factorial_div_prod_hookLength` and
  `TauCeti.cast_finrank_spechtModule_eq_factorial_div_prod_hookLength`: its quotient form in
  `ℕ` and in a semifield of characteristic zero.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 20.
* [B. E. Sagan, *The Symmetric Group*][sagan2001], Section 3.10.
-/

public section

open Finset Module Nat

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition)

variable {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}

/-- **The hook-length formula for the rank of a Specht module.** The rank of `S^μ` times the
product of the hook lengths of the shape `μ` is `n !`. -/
theorem finrank_spechtModule_mul_prod_hookLength (μ : n.Partition) :
    finrank R (spechtModule (R := R) μ) *
      ∏ c ∈ (ofPartition μ).cells, (ofPartition μ).hookLength c = n ! := by
  rw [finrank_spechtModule, standardCount_mul_prod_hookLength, card_ofPartition]

/-- **The hook-length formula in quotient form**: the rank of `S^μ` is `n !` divided by the
product of the hook lengths of the shape `μ`. The division in `ℕ` is exact, by
`YoungDiagram.prod_hookLength_dvd_factorial` at the shape `YoungDiagram.ofPartition μ`, which has
`n` cells. -/
theorem finrank_spechtModule_eq_factorial_div_prod_hookLength (μ : n.Partition) :
    finrank R (spechtModule (R := R) μ)
      = n ! / ∏ c ∈ (ofPartition μ).cells, (ofPartition μ).hookLength c := by
  rw [finrank_spechtModule, standardCount_eq_factorial_div_prod_hookLength, card_ofPartition]

/-- **The hook-length formula after casting the rank** into a semifield `K` of characteristic
zero. The coefficient ring `R` of the Specht module may have arbitrary characteristic. -/
theorem cast_finrank_spechtModule_eq_factorial_div_prod_hookLength
    {K : Type*} [Semifield K] [CharZero K] (μ : n.Partition) :
    (finrank R (spechtModule (R := R) μ) : K)
      = (n ! : K) / ∏ c ∈ (ofPartition μ).cells, ((ofPartition μ).hookLength c : K) := by
  rw [finrank_spechtModule, cast_standardCount_eq_factorial_div_prod_hookLength, card_ofPartition]

end TauCeti
