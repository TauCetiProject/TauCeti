/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.BaseChange.Subquotient
public import TauCeti.RepresentationTheory.Crystal.String.Quotient

/-!
# Base change of the filtration by string length

Let `V` be a module over a commutative ring `A` with a basis `G` indexed by a set `B`, let `ε` and
`φ` be functions from `B` to `ℕ`, and let `W l` be the span of the `G b` with `ε b + φ b ≥ l`, as in
`TauCeti.RepresentationTheory.Crystal.String.Quotient`. Let `R` be an `A`-algebra, not necessarily
flat, and let `W_R l` be the span in `R ⊗[A] V` of the `1 ⊗ G b` with `ε b + φ b ≥ l`. This is the
same filtration for the basis `G.baseChange R`, and `R ⊗[A] (W l / W (l + 1))` is
`W_R l / W_R (l + 1)`, by `Module.Basis.baseChangeSubquotientSpanImageEquiv`. This file shows that
the equivalence sends the classes of the `G b` with `ε b + φ b = l` to those of the `1 ⊗ G b`.

Let `F` be an endomorphism of `V`. If `F` maps `W l` into itself, then its base change maps `W_R l`
into itself, by `Module.Basis.span_baseChange_image_le_comap`. If `F (G b)` is a multiple
`a • G (fᵏ b)` up to a combination of some of the `G b'`, then the same holds over `R` with the
image of `a` as coefficient. These are the hypotheses of the theorems on strings in
`TauCeti.RepresentationTheory.Crystal.String.Quotient`, such as
`TauCeti.map_stringLengthQuotientBasis_lowering`, which therefore apply to `G.baseChange R` and
`F.baseChange R`.

This gives the action of divided powers at a root of unity. There the formula for the `k`-th divided
power cannot be deduced from the one for `k = 1`, since `TauCeti.dividedPower_apply_sub_mem_span`
needs the quantum integers `[1], …, [k]` to be nonzerodivisors. They are nonzerodivisors in
`A = ℤ[v, v⁻¹]`, so one deduces the formula over `A` and extends scalars to `R`.

## Main results

* `TauCeti.map_baseChange_stringLengthQuotientBasis`: the equivalence of `R ⊗[A] (W l / W (l + 1))`
  with `W_R l / W_R (l + 1)` sends basis to basis.
* `TauCeti.baseChange_apply_sub_mem_span_image`: a formula for `F (G b)` gives one for the base
  change of `F`.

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
theorem map_baseChange_stringLengthQuotientBasis (ε φ : B → ℕ) (G : Basis B A V) (l : ℕ) :
    ((stringLengthQuotientBasis ε φ G l).baseChange R).map
        (G.baseChangeSubquotientSpanImageEquiv R {b | l < ε b + φ b} {b | l ≤ ε b + φ b}) =
      stringLengthQuotientBasis ε φ (G.baseChange R) l := by
  refine Basis.eq_of_apply_eq fun b ↦ ?_
  rw [Basis.map_apply, Basis.baseChange_apply, stringLengthQuotientBasis_apply,
    Basis.baseChangeSubquotientSpanImageEquiv_tmul_mk, stringLengthQuotientBasis_apply]
  simp only [Basis.baseChange_apply]

/-- Let `F (G b)` be `a • G b'` up to a combination of the `G b''` with `b'' ∈ s`, where `o` is
`some b'`, or let `F (G b)` be such a combination, where `o` is `none`. Then the same holds for the
base changes of `F` and `G`, with the image of `a` in `R` as coefficient. In the theorems on
strings, `o` is `Option.iterate f k b`. -/
theorem baseChange_apply_sub_mem_span_image {G : Basis B A V} {F : End A V} {a : A} {b : B}
    {o : Option B} {s : Set B} (hF : F (G b) - a • o.elim 0 G ∈ span A (G '' s)) :
    F.baseChange R (G.baseChange R b) - algebraMap A R a • o.elim 0 (G.baseChange R) ∈
      span R (G.baseChange R '' s) := by
  have ho : o.elim 0 (G.baseChange R) = 1 ⊗ₜ[A] o.elim 0 G := by
    cases o with
    | none => exact (tmul_zero V (1 : R)).symm
    | some b' => exact G.baseChange_apply R b'
  rw [ho, Basis.baseChange_apply, LinearMap.baseChange_tmul, algebraMap_smul, ← tmul_smul,
    ← tmul_sub]
  exact G.tmul_mem_span_baseChange_image R hF 1

end TauCeti
