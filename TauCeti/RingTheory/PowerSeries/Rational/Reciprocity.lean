/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.RingTheory.PowerSeries.Rational.RatFunc
public import TauCeti.RingTheory.PowerSeries.Reciprocity
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.LinearRecurrence

/-!
# Popoviciu's reciprocity as an identity of rational functions

Let `K` be a field, let `Q ≠ 0` be a polynomial over `K` of degree at most `d`, and let `f : ℤ → K`
satisfy the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every integer `n`. Then the series
`F = ∑_{n ≥ 0} f(n) Xⁿ` and `G = ∑_{n ≥ 1} f(-n) Xⁿ` are both rational, and
`G(X) = -F(1 / X)` as rational functions. A power series has no value at `1 / X`, so the right side
is formed from the rational function `PowerSeries.IsRational.ratFunc` with Laurent expansion `F`.

## Main results

* `TauCeti.isRational_mk_natCast`, `TauCeti.isRational_negSeries`: the series `F` and `G` are
  rational.
* `TauCeti.ratFunc_negSeries`: Popoviciu's reciprocity, `G(X) = -F(1 / X)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, Proposition 4.2.3.
* M. Beck and R. Sanyal, *Combinatorial Reciprocity Theorems*, American Mathematical Society, 2018,
  Theorem 4.1.6, p. 111.
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `TauCeti.ratFunc_negSeries`, with the two rationality
  statements, and its proof are adapted from
  `exists_isExpansion_mk_and_isExpansion_negSeries_neg_ratFuncInvX` in
  `EnumerativeCombinatorics/RationalSeries/Reciprocity.lean`.
-/

public section

open Equiv Finset PowerSeries
open scoped Polynomial

namespace TauCeti

variable {K : Type*} [Field K] {Q : K[X]} {d : ℕ} {f : ℤ → K}

/-- Popoviciu's reciprocity with denominators cleared: numerators for the two series, over `Q` and
over its reflection. -/
private theorem exists_mul_coe_eq_and_negSeries_mul_coe_eq (hQ : Q.natDegree ≤ d)
    (hf : ∀ n : ℤ, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0) :
    ∃ P : K[X], P.natDegree ≤ d ∧ mk (fun n : ℕ ↦ f n) * (Q : K⟦X⟧) = P ∧
      negSeries f * (Q.reflect d : K⟦X⟧) = (-P.reflect d : K[X]) := by
  obtain ⟨P, hPd, hP⟩ := exists_degree_lt_coe_eq _ fun _ ↦ coeff_coe_mul_mk_natCast_eq_zero hQ hf
  refine ⟨P, Polynomial.natDegree_le_of_degree_le hPd.le, by rw [mul_comm, hP], ?_⟩
  rw [mul_comm, coe_reflect_mul_negSeries hQ hf hP.symm, Polynomial.coe_neg]

/-- If `f : ℤ → K` satisfies the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every integer `n`,
for a polynomial `Q ≠ 0` of degree at most `d`, then `∑_{n ≥ 0} f(n) Xⁿ` is a rational series. This
is `PowerSeries.isRational_mk_of_sum_coeff_mul_eq_zero` for the restriction of `f` to `ℕ`. -/
theorem isRational_mk_natCast (hQ : Q.natDegree ≤ d) (hQ0 : Q ≠ 0)
    (hf : ∀ n : ℤ, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0) :
    IsRational (mk fun n : ℕ ↦ f n) :=
  isRational_mk_of_sum_coeff_mul_eq_zero hQ hQ0 <| (coeff_coe_mul_mk_eq_zero_iff hQ _).1 fun _ ↦
    coeff_coe_mul_mk_natCast_eq_zero hQ hf

/-- If `f : ℤ → K` satisfies the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every integer `n`,
for a polynomial `Q ≠ 0` of degree at most `d`, then `∑_{n ≥ 1} f(-n) Xⁿ` is a rational series. -/
theorem isRational_negSeries (hQ : Q.natDegree ≤ d) (hQ0 : Q ≠ 0)
    (hf : ∀ n : ℤ, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0) :
    IsRational (negSeries f) := by
  obtain ⟨P, -, -, hG⟩ := exists_mul_coe_eq_and_negSeries_mul_coe_eq hQ hf
  exact isRational_iff_exists_ne_zero.2 ⟨_, _, Polynomial.reflect_eq_zero_iff.not.2 hQ0, hG⟩

/-- **Popoviciu's reciprocity**. Let `Q ≠ 0` be a polynomial of degree at most `d` over a field and
let `f` be a function on `ℤ` with `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for every integer `n`. If `F` is
the rational function with expansion `∑_{n ≥ 0} f(n) Xⁿ` at `0`, then `-F(1 / X)` is the rational
function with expansion `∑_{n ≥ 1} f(-n) Xⁿ` at `0`. The substitution `X ↦ 1 / X` is the
automorphism `TauCeti.RatFunc.branchPointAut` of `K(X)` for the exchange of `0` and `∞`. -/
theorem ratFunc_negSeries (hQ : Q.natDegree ≤ d) (hQ0 : Q ≠ 0)
    (hf : ∀ n : ℤ, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0) :
    (isRational_negSeries hQ hQ0 hf).ratFunc =
      -RatFunc.branchPointAut K (swap 0 2) (isRational_mk_natCast hQ hQ0 hf).ratFunc := by
  obtain ⟨P, hP, hF, hG⟩ := exists_mul_coe_eq_and_negSeries_mul_coe_eq hQ hf
  rw [(IsRational.ratFunc_eq_div_iff _ hQ0).2 hF,
    (IsRational.ratFunc_eq_div_iff _ (Polynomial.reflect_eq_zero_iff.not.2 hQ0)).2 hG,
    RatFunc.branchPointAut_swap_zero_two_algebraMap_div_algebraMap hP hQ, map_neg, neg_div]

end TauCeti
