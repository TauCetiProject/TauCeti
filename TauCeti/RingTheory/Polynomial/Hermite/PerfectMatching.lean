/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Weighted
import Mathlib.Data.Nat.Choose.Sum

/-!
# Hermite polynomials as matching polynomials

For a finite type `ι` with `n` elements, the probabilists' Hermite polynomial `Hₙ` counts the
partial matchings of `ι` with signs:

`Hₙ(x) = ∑_{S ⊆ ι} ∑_{M} (-1)^{|M|} x^{n - |S|}`,

the inner sum running over the perfect matchings `M` of `S`, with `|M|` the number of edges of
`M`. In other words `Hₙ` is the matching polynomial of the complete graph on `n` vertices, written
here as a sum over the sets of matched vertices and their perfect matchings: the form in which
Wick–Isserlis expansions of Gaussian moments produce it, rather than through
`SimpleGraph.matchingPolynomial`. It evaluates, for instance, the mean characteristic polynomial
of a Gaussian matrix.

## Main results

* `Polynomial.hermite_card_eq_sum_perfectMatching`: the expansion of `Hₙ` in `ℤ[X]`.
* `Polynomial.aeval_hermite_card_eq_sum_perfectMatching`: the expansion evaluated in any ring.

The proof groups the subsets `S` by cardinality: a set with `2m` elements has `(2m - 1)‼`
perfect matchings (`TauCeti.PerfectMatching.card_perfectMatching`), each with `m` edges, and a
set of odd cardinality has none, which matches the explicit coefficients of `Hₙ`
(`Polynomial.coeff_hermite_explicit`).

## References

* C. D. Godsil, *Algebraic Combinatorics*, Chapman & Hall, 1993, Chapter 1.
-/

public section

open Finset TauCeti
open scoped Nat

namespace Polynomial

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The matching expansion of `Hₙ(x)` in a commutative ring, by comparison of coefficients. -/
private lemma aeval_hermite_card_eq_sum_perfectMatching_of_comm {R : Type*} [CommRing R]
    (x : R) :
    aeval x (hermite (Fintype.card ι)) =
      ∑ S : Finset ι, ∑ M : PerfectMatching S, (-1) ^ #M.edgeFinset * x ^ #Sᶜ := by
  -- The number of perfect matchings of a `k`-element set.
  set h : ℕ → R := fun k ↦ if Even k then ((k - 1)‼ : R) else 0 with hh
  have hcard (S : Finset ι) : (Fintype.card (PerfectMatching S) : R) = h #S := by
    by_cases hk : Even #S
    · obtain ⟨m, hm⟩ := hk
      rw [card_perfectMatching S (m := m) (by rw [Fintype.card_coe]; omega)]
      simp [hh, hm, ← two_mul]
    · have : IsEmpty (PerfectMatching S) :=
        isEmpty_perfectMatching_of_not_even (by rwa [Fintype.card_coe])
      simp [hh, hk]
  set F : ℕ → R := fun k ↦ (-1) ^ (k / 2) * x ^ (Fintype.card ι - k) * h k with hF
  have hS (S : Finset ι) :
      ∑ M : PerfectMatching S, (-1) ^ #M.edgeFinset * x ^ #Sᶜ = F #S := by
    simp only [hF, PerfectMatching.card_edgeFinset, Fintype.card_coe, card_compl, sum_const,
      card_univ, nsmul_eq_mul, hcard]
    ring
  -- Group the subsets by cardinality and compare with the coefficients of `Hₙ`, read backwards.
  simp_rw [hS]
  rw [← powerset_univ, sum_powerset_apply_card F, card_univ,
    aeval_eq_sum_range' (n := Fintype.card ι + 1) (by rw [natDegree_hermite]; omega),
    ← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card ι = k + r :=
    ⟨Fintype.card ι - k, by have := mem_range.1 hk; omega⟩
  simp only [hF, hr, Nat.add_sub_cancel_left, show k + r + 1 - 1 - k = r by omega]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
  · rw [← two_mul, coeff_hermite_explicit, Nat.choose_symm_add]
    simp only [hh, even_two_mul, ite_true, Nat.mul_div_cancel_left m two_pos, zsmul_eq_mul,
      nsmul_eq_mul]
    push_cast
    ring
  · rw [coeff_hermite_of_odd_add (by rw [add_assoc]; exact hodd.add_even (by simp))]
    simp [hh, Nat.not_even_iff_odd.2 hodd]

/-- **Hermite polynomials count partial matchings.** For a finite type `ι` with `n` elements,
`Hₙ` is the sum, over the subsets `S` of `ι` and the perfect matchings `M` of `S`, of
`(-1)^{|M|} X^{n - |S|}`, where `|M|` is the number of edges of `M`: it is the matching
polynomial of the complete graph on `ι`. -/
theorem hermite_card_eq_sum_perfectMatching :
    hermite (Fintype.card ι) =
      ∑ S : Finset ι, ∑ M : PerfectMatching S, (-1) ^ #M.edgeFinset * X ^ #Sᶜ := by
  rw [← aeval_hermite_card_eq_sum_perfectMatching_of_comm ι (X : ℤ[X])]
  -- `aeval X` is the identity of `ℤ[X]`; the `Algebra ℤ ℤ[X]` instance found here agrees with the
  -- one in `aeval_X_left_apply` only up to unfolding, so the lemma is applied with `exact`.
  exact (aeval_X_left_apply _).symm

/-- **Hermite polynomials count partial matchings**, evaluated in any ring: `Hₙ(x)` is the sum,
over the subsets `S` of an `n`-element type `ι` and the perfect matchings `M` of `S`, of
`(-1)^{|M|} x^{n - |S|}`. -/
theorem aeval_hermite_card_eq_sum_perfectMatching {R : Type*} [Ring R] (x : R) :
    aeval x (hermite (Fintype.card ι)) =
      ∑ S : Finset ι, ∑ M : PerfectMatching S, (-1) ^ #M.edgeFinset * x ^ #Sᶜ := by
  simp [hermite_card_eq_sum_perfectMatching]

end Polynomial
