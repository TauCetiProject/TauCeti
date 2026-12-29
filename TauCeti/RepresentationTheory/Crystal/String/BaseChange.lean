/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.BaseChange.Subquotient
public import TauCeti.RepresentationTheory.Crystal.String.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Basis
-- for the definition of `TauCeti.stringLengthQuotientBasis` by reindexing
import all TauCeti.RepresentationTheory.Crystal.String.Quotient

/-!
# Base change of the filtration by string length

Let `V` be a module over a commutative ring `A` with a basis `G` indexed by a set `B`, let `ε` and
`φ` be functions from `B` to `ℕ`, and let `W l` be the span of the `G b` with `ε b + φ b ≥ l`, as in
`TauCeti.RepresentationTheory.Crystal.String.Quotient`. Let `R` be an `A`-algebra, not necessarily
flat, and let `W_R l` be the span in `R ⊗[A] V` of the `1 ⊗ G b` with `ε b + φ b ≥ l`. This is the
same filtration for the basis `G.baseChange R`, and `R ⊗[A] (W l / W (l + 1))` is
`W_R l / W_R (l + 1)`, by `Module.Basis.baseChangeSubquotientSpanImageEquiv`. This file shows that
the equivalence sends the classes of the `G b` with `ε b + φ b = l` to those of the `1 ⊗ G b`.

Let `F` be an endomorphism of `V`. The theorems on strings in
`TauCeti.RepresentationTheory.Crystal.String.Quotient`, such as
`TauCeti.map_stringLengthQuotientBasis_lowering`, have two kinds of hypotheses. The linear ones pass
from `G` and `F` to `G.baseChange R` and `F.baseChange R`:

* if `F` maps `W l` and `W (l + 1)` into themselves, then its base change maps `W_R l` and
  `W_R (l + 1)` into themselves, by `Module.Basis.span_baseChange_image_le_comap` at each of the two
  steps;
* if `F (G b)` is `a • G (fᵏ b)`, or `0` if `fᵏ b` is not defined, up to an element of `W (l + 1)`,
  then the same holds over `R` with the image of `a` as coefficient and an element of
  `W_R (l + 1)`, by `Module.Basis.baseChange_apply_sub_mem_span_image`.

The others are on `ε`, `φ` and the partial maps on `B`. They do not involve `A` and are the same
over `R`.

This can be used for divided powers at a root of unity. The deduction of the formula for the `k`-th
divided power from the one for `k = 1` in `TauCeti.dividedPower_apply_sub_mem_span` assumes that the
quantum integers `[1], …, [k]` are nonzerodivisors. It may fail over `R` if one of them becomes a
zero divisor there. They are nonzerodivisors in `ℤ[v, v⁻¹]`, and a formula that is established over
that ring passes to `R` by base change.

## Main results

* `TauCeti.map_baseChange_stringLengthQuotientBasis`: the equivalence of `R ⊗[A] (W l / W (l + 1))`
  with `W_R l / W_R (l + 1)` sends basis to basis.

## References

* S. Ryom-Hansen, *A q-analogue of Kempf's vanishing theorem*, Mosc. Math. J. 3 (2003), 173--187,
  Lemma 3.2 and Section 3.7.
-/

public section

open _root_.Module Submodule TensorProduct

namespace TauCeti

variable {A V B : Type*} [CommRing A] [AddCommGroup V] [Module A V] (R : Type*) [Ring R]
  [Algebra A R]

/-- **The quotients of the filtration by string length commute with base change.** The equivalence
`Module.Basis.baseChangeSubquotientSpanImageEquiv` sends the base change of the basis of a quotient
of the filtration for `G` to the basis of the quotient for `G.baseChange R`. -/
@[simp]
theorem map_baseChange_stringLengthQuotientBasis (ε φ : B → ℕ) (G : Basis B A V) (l : ℕ) :
    ((stringLengthQuotientBasis ε φ G l).baseChange R).map
        (G.baseChangeSubquotientSpanImageEquiv R {b | l < ε b + φ b} {b | l ≤ ε b + φ b}) =
      stringLengthQuotientBasis ε φ (G.baseChange R) l := by
  rw [stringLengthQuotientBasis, stringLengthQuotientBasis, Basis.baseChange_reindex,
    ← G.map_baseChange_subquotientSpanImage]
  -- mapping a basis commutes with reindexing it
  exact Basis.eq_of_apply_eq fun b ↦ by simp only [Basis.map_apply, Basis.reindex_apply]

end TauCeti
