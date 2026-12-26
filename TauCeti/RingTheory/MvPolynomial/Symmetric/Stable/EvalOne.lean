/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization

/-!
# The monomial symmetric functions at letters equal to `1`

The value `f(1ᵈ)` of a symmetric function `f` at `d` letters equal to `1` is
`TauCeti.SymmetricFunction.eval R 1 f`, the evaluation at the constant family
`1 : Fin d → A`. For the monomial symmetric function `m_μ` it is the number of monomials in `d`
variables whose nonzero exponents are the parts of `μ`. Choosing the variables that occur and
arranging the parts of `μ` on them gives

`m_μ(1ᵈ) = binom(d, ℓ(μ)) · ℓ(μ)! / ∏_i m_i(μ)!`,

where `ℓ(μ)` is the number of parts of `μ` and `m_i(μ)` the number of parts equal to `i`. The last
two factors form the number `Multiset.countPerms` of arrangements of the parts. The same formula in
any finite alphabet is `MvPolynomial.eval_one_msymm`.

## Main results

* `TauCeti.SymmetricFunction.eval_of_stableMsymm_of_lt`: an evaluation at `d` elements kills `m_μ`
  when `μ` has more than `d` parts.
* `TauCeti.SymmetricFunction.eval_one_of_stableMsymm`: the value `m_μ(1ᵈ)`, for every `d`.
* `TauCeti.SymmetricFunction.eval_one_of_stableMsymm_mul`: for `ℓ(μ) ≤ d`,
  `m_μ(1ᵈ) · (d - ℓ(μ))! · ∏_i m_i(μ)! = d!`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Proposition 7.8.3.
* The statements are adapted from the Lean 4 formalization AxiomMath/EnumerativeCombinatorics
  (C. Defant, Apache-2.0), file
  `EnumerativeCombinatorics/SymmetricFunction/Specialization/EvalOnesMonomial.lean` at commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa: `EnumerativeCombinatorics.card_expMultisetFiber`,
  `EnumerativeCombinatorics.card_expMultisetFiber_mul_prod_factorial` and
  `EnumerativeCombinatorics.evalOnes_monomialSymm_eq_card`.
-/

public section

namespace TauCeti

namespace SymmetricFunction

open MvPolynomial
open scoped _root_.Nat

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] {d n : ℕ}

/-- **An evaluation at `d` elements kills `m_μ` when `μ` has more than `d` parts.** -/
theorem eval_of_stableMsymm_of_lt (a : Fin d → A) (μ : n.Partition) (h : d < μ.parts.card) :
    eval R a (DirectSum.of _ n (stableMsymm R μ)) = 0 := by
  rw [eval_of, coe_stableSymmetricProj_stableMsymm,
    msymm_eq_zero_of_card_lt R μ (by simpa using h), map_zero]

/-- **The value of a monomial symmetric function at `d` letters equal to `1`**: `m_μ(1ᵈ)` is
`binom(d, ℓ(μ))`, for `ℓ(μ)` the number of parts of `μ`, times the number of arrangements of the
parts of `μ`. -/
theorem eval_one_of_stableMsymm (μ : n.Partition) :
    eval R (1 : Fin d → A) (DirectSum.of _ n (stableMsymm R μ)) =
      (d.choose μ.parts.card : A) * (μ.parts.countPerms : A) := by
  rw [eval_of, coe_stableSymmetricProj_stableMsymm, aeval_def, ← eval_map, map_msymm,
    eval_one_msymm, Fintype.card_fin]

/-- **The value of a monomial symmetric function at `d` letters equal to `1`**, with denominators
cleared: if `μ` has `ℓ(μ) ≤ d` parts, `m_i(μ)` of them equal to `i`, then
`m_μ(1ᵈ) · (d - ℓ(μ))! · ∏_i m_i(μ)! = d!`. -/
theorem eval_one_of_stableMsymm_mul (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    eval R (1 : Fin d → A) (DirectSum.of _ n (stableMsymm R μ)) *
      (((d - μ.parts.card)! : A) * ∏ i ∈ μ.parts.toFinset, ((μ.parts.count i)! : A)) =
        (d ! : A) := by
  rw [eval_one_of_stableMsymm]
  simpa using eval_one_msymm_mul (σ := Fin d) (R := A) μ (by simpa using hμ)

end SymmetricFunction

end TauCeti
