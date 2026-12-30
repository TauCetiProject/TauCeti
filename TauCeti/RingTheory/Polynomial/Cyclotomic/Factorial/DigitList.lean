/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Coeff.List
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial

/-!
# Computing normalized factorial digits from coefficient lists

A polynomial written as a descending coefficient list has a normalized expansion in the
factorial polynomials `P_n = (1 - q) ⋯ (1 - q^n)`, computed by synthetic division. At step `n`,
the remainder modulo `q^(n+1) - 1` gives the digit, and the negative of the quotient is the next
residual.
`factorialDigitsList` computes the first `N` digits, using one division per digit. Reading the
output lists as polynomials gives the normalized digits `Polynomial.factorialDigit`.

The successive monic divisions follow Habiro's proof of Lemma 3.1 in *Cyclotomic completions of
polynomial rings*, arXiv:math/0209324v1, p. 7.
-/

public section

open Polynomial TauCeti.Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The first `N` normalized factorial digits of a descending coefficient list `l`, in order of
increasing digit index. Each digit at index `n` is a descending coefficient list of length `n+1`,
padded with leading zeros. The definition is exposed for computations by reduction. -/
@[expose] def factorialDigitsList (l : List R) (N : ℕ) : List (List R) :=
  go N 0 l
where
  /-- Compute `N` digits starting at index `n` from the descending list of the residual at `n`. -/
  go : ℕ → ℕ → List R → List (List R)
    | 0, _, _ => []
    | N + 1, n, residual =>
      let (quotient, remainder) := divModByMonicList (List.replicate n 0 ++ [-1]) residual
      remainder :: go N (n + 1) (quotient.map (-·))

/-- Zero precision returns an empty list of digits. -/
@[simp] theorem factorialDigitsList_zero (l : List R) : factorialDigitsList l 0 = [] :=
  (rfl)

private theorem X_pow_length_add_ofCoeffList_replicate_zero_append_neg_one (n : ℕ) :
    X ^ (List.replicate n (0 : R) ++ [-1]).length +
      ofCoeffList (List.replicate n (0 : R) ++ [-1]).reverse = X ^ (n + 1) - 1 := by
  rw [ofCoeffList_reverse_concat]
  simp [List.reverse_replicate, sub_eq_add_neg]

private theorem map_ofCoeffList_reverse_factorialDigitsFrom (g : R[X]) (N n : ℕ) (l : List R)
    (hl : ofCoeffList l.reverse = g.factorialResidual n) :
    (factorialDigitsList.go N n l).map (fun digit ↦ ofCoeffList digit.reverse) =
      (List.range' n N).map g.factorialDigit := by
  induction N generalizing n l with
  | zero => simp [factorialDigitsList.go]
  | succ N ih =>
    simp only [factorialDigitsList.go, List.range'_succ, List.map_cons, List.cons.injEq]
    refine ⟨?_, ih (n + 1) _ ?_⟩
    · rw [← modByMonicList, ofCoeffList_reverse_modByMonicList,
        X_pow_length_add_ofCoeffList_replicate_zero_append_neg_one, hl, factorialDigit_def]
    · rw [← List.map_reverse, ofCoeffList_map_neg, ← divByMonicList,
        ofCoeffList_reverse_divByMonicList,
        X_pow_length_add_ofCoeffList_replicate_zero_append_neg_one, hl, factorialResidual_succ]

/-- Reading the computed digit lists as polynomials gives exactly the first `N` normalized digits
of `ofCoeffList l.reverse`. In particular, padding the input with leading zeros is allowed. -/
@[simp] theorem map_ofCoeffList_reverse_factorialDigitsList (l : List R) (N : ℕ) :
    (factorialDigitsList l N).map (fun digit ↦ ofCoeffList digit.reverse) =
      (List.range N).map (ofCoeffList l.reverse).factorialDigit := by
  rw [factorialDigitsList, List.range_eq_range']
  exact map_ofCoeffList_reverse_factorialDigitsFrom (ofCoeffList l.reverse) N 0 l
    (factorialResidual_zero _).symm

/-- The algorithm computes one digit for every index below the requested precision. -/
@[simp] theorem length_factorialDigitsList (l : List R) (N : ℕ) :
    (factorialDigitsList l N).length = N := by
  simpa only [List.length_map, List.length_range] using
    congrArg List.length (map_ofCoeffList_reverse_factorialDigitsList l N)

private theorem map_length_factorialDigitsFrom (N n : ℕ) (l : List R) :
    (factorialDigitsList.go N n l).map List.length = List.range' (n + 1) N := by
  induction N generalizing n l with
  | zero => simp [factorialDigitsList.go]
  | succ N ih =>
    simp only [factorialDigitsList.go, List.range'_succ, List.map_cons,
      length_divModByMonicList_snd, List.length_append, List.length_replicate,
      List.length_singleton, ih]

/-- The descending coefficient list for the `n`th digit has `n+1` entries, including zero
coefficients. -/
@[simp] theorem length_getElem_factorialDigitsList (l : List R) (N n : ℕ)
    (hn : n < (factorialDigitsList l N).length) :
    ((factorialDigitsList l N)[n]).length = n + 1 := by
  have h := List.getElem_of_eq (map_length_factorialDigitsFrom N 0 l) (i := n)
    (by simpa only [List.length_map, factorialDigitsList] using hn)
  simpa only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, Nat.add_comm,
    factorialDigitsList] using h

/-- The `n`th output list represents the normalized factorial digit of the input polynomial. -/
@[simp] theorem ofCoeffList_reverse_getElem_factorialDigitsList (l : List R) (N n : ℕ)
    (hn : n < (factorialDigitsList l N).length) :
    ofCoeffList ((factorialDigitsList l N)[n]).reverse =
      (ofCoeffList l.reverse).factorialDigit n := by
  have h := List.getElem_of_eq (map_ofCoeffList_reverse_factorialDigitsList l N) (i := n)
    (by simpa only [List.length_map] using hn)
  simpa only [List.getElem_map, List.getElem_range] using h

-- These computations fix the padding convention and the sign of the quotient carried forward.
example : factorialDigitsList ([] : List ℤ) 3 = [[0], [0, 0], [0, 0, 0]] := by decide

example : factorialDigitsList ([0, -1, 2] : List ℤ) 2 = [[1], [0, 1]] := by decide

example : factorialDigitsList ([1, 0] : List ℤ) 2 = [[1], [0, -1]] := by decide

-- The descending list of `(P_0 + P_1 + P_2)^2`, whose third digit requires a carry.
example : factorialDigitsList ([1, -2, -3, 10, -2, -12, 9] : List ℤ) 3 =
    [[1], [-1, 3], [-1, -3, 6]] := by decide

end TauCeti
