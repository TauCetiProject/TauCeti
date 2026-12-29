/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Pseudocharacter.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.IntegralNewton
public import Mathlib.RingTheory.Nilpotent.Defs
import TauCeti.RingTheory.TraceFunctional.Newton

/-!
# The Cayley–Hamilton identity for pseudocharacters

Let `T` be a central function on a monoid, and write `S_n(x)` for its alternating cycle sum at the
constant tuple `(x, …, x)` with `n` entries. For the trace of a matrix, `S_n(x)` is `n!` times the
`n`-th elementary symmetric function of the eigenvalues. This file computes the cycle sums at the
tuples `(y, x, …, x)` in terms of the numbers `S_j(x)` and `T(y x ^ j)`.

For a pseudocharacter `T` of dimension `d` the cycle sum at `(y, x, …, x)`, with `d` entries equal
to `x`, is zero for all `y`. This is the **Cayley–Hamilton identity**: the element

`∑_{j ≤ d} (-1) ^ j (d! / (d - j)!) S_{d - j}(x) x ^ j`

is in the radical of the trace pairing of `T`. Its leading coefficient is `± d!`, so if `d!` is a
unit then `x` satisfies a monic polynomial of degree `d` modulo the radical.

The same formulas give the values of `T` on nilpotent elements, which are zero if the coefficients
are reduced, and on idempotents, which are natural numbers `≤ d` if the coefficients have no zero
divisors.

## Main results

* `TauCeti.cycleSum_cons_const`: the cycle sum at `(y, x, …, x)`.
* `TauCeti.cycleSum_const_eq_eval_integralNewtonPolynomial`: `S_n(x)` is the value of the integral
  Newton polynomial at the numbers `T(x ^ i)`.
* `TauCeti.IsPseudocharacter.sum_smul_pow_mem_traceRadical`: the Cayley–Hamilton identity.
* `TauCeti.IsPseudocharacter.map_eq_zero_of_isNilpotent`: a pseudocharacter with values in a reduced
  ring is zero on nilpotent elements.
* `TauCeti.IsPseudocharacter.exists_nat_eq_of_isIdempotentElem`: the values on idempotents.
* `TauCeti.IsPseudocharacter.mem_traceRadical_of_isIdempotentElem`: an idempotent on which `T` is
  zero is in the radical.

## References

* R. Rouquier, *Caractérisation des caractères et pseudo-caractères*, J. Algebra 180 (1996),
  571–586.
* J. Bellaïche, G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), Section 1.2.
-/

public section

open Finset

namespace TauCeti

section Monoid

variable {A R : Type*} [CommRing A] [Monoid R] {T : R → A}

omit [Monoid R] in
/-- A constant tuple is obtained from a shorter constant tuple by adding a first entry. -/
private theorem const_eq_cons (n : ℕ) (x : R) :
    (fun _ : Fin (n + 1) ↦ x) = Fin.cons x fun _ : Fin n ↦ x :=
  (Fin.cons_self_tail fun _ : Fin (n + 1) ↦ x).symm

/-- The recursion for the cycle sums at the tuples `(y, x, …, x)`. -/
theorem cycleSum_cons_const_succ (hT : ∀ a b, T (a * b) = T (b * a)) (n : ℕ) (x y : R) :
    cycleSum T (Fin.cons y fun _ : Fin (n + 1) ↦ x) =
      T y * cycleSum T (fun _ : Fin (n + 1) ↦ x) -
        (n + 1) * cycleSum T (Fin.cons (y * x) fun _ : Fin n ↦ x) := by
  have h (k : Fin (n + 1)) : cycleSum T (Function.update (fun _ ↦ x) k (y * x)) =
      cycleSum T (Fin.cons (y * x) fun _ : Fin n ↦ x) := by
    -- The transposition of `0` and `k` moves the entry `y * x` to the front.
    rw [← cycleSum_comp_perm hT _ (Equiv.swap 0 k)]
    congr 1
    ext i
    refine Fin.cases (by simp) (fun i ↦ ?_) i
    rw [Function.comp_apply, Function.update_apply, ite_eq_right, Fin.cons_succ]
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    exact Fin.succ_ne_zero i
  rw [cycleSum_cons hT]
  simp [h]

/-- **The cycle sum at `(y, x, …, x)`.** If `x` occurs `n` times, then the cycle sum of a central
function `T` is `∑_{j ≤ n} (-1) ^ j (n! / (n - j)!) S_{n - j}(x) T(y x ^ j)`, where `S_i(x)` is the
cycle sum at the constant `i`-tuple `(x, …, x)`. -/
theorem cycleSum_cons_const (hT : ∀ a b, T (a * b) = T (b * a)) (n : ℕ) (x y : R) :
    cycleSum T (Fin.cons y fun _ : Fin n ↦ x) =
      ∑ j ∈ range (n + 1), (-1) ^ j * n.descFactorial j * cycleSum T (fun _ : Fin (n - j) ↦ x) *
        T (y * x ^ j) := by
  induction n generalizing y with
  | zero => simp [cycleSum_cons hT]
  | succ n ih =>
    rw [cycleSum_cons_const_succ hT, ih, sum_range_succ' _ (n + 1), mul_sum, sub_eq_neg_add,
      ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_descFactorial_succ, Nat.add_sub_add_right, mul_assoc y, ← pow_succ']
      push_cast
      ring
    · simp [mul_comm]

/-- Cycle sums at constant tuples are integral Newton polynomials in the values `T(x ^ i)`. -/
theorem cycleSum_const_eq_eval_integralNewtonPolynomial (hT : ∀ a b, T (a * b) = T (b * a))
    (n : ℕ) (x : R) :
    cycleSum T (fun _ : Fin n ↦ x) =
      MvPolynomial.eval (fun i ↦ T (x ^ i)) (integralNewtonPolynomial n 1) := by
  have h (n m : ℕ) : cycleSum T (Fin.cons (x ^ m) fun _ : Fin n ↦ x) =
      MvPolynomial.eval (fun i ↦ T (x ^ i)) (integralNewtonPolynomial (n + 1) m) := by
    induction n generalizing m with
    | zero => simp [cycleSum_cons hT, integralNewtonPolynomial_succ]
    | succ n ih =>
      have hx := ih 1
      rw [pow_one, ← const_eq_cons] at hx
      rw [cycleSum_cons_const_succ hT, ← pow_succ, ih, hx, integralNewtonPolynomial_succ (n + 1)]
      simp
  cases n with
  | zero => simp
  | succ n => rw [← h, pow_one, ← const_eq_cons]

end Monoid

namespace IsPseudocharacter

variable {A R : Type*} [CommRing A] {d : ℕ}

section Semiring

variable [Semiring R] [Algebra A R] {T : R →ₗ[A] A} (hT : IsPseudocharacter T d)
include hT

/-- A pseudocharacter with values in a reduced ring is zero on nilpotent elements. -/
theorem map_eq_zero_of_isNilpotent [IsReduced A] {x : R} (hx : IsNilpotent x) : T x = 0 := by
  obtain ⟨m, hm⟩ := hx
  induction m using Nat.strong_induction_on generalizing x with
  | _ m ih =>
  -- The powers `x ^ i` with `i ≥ 2` have a smaller nilpotency index than `x`.
  have hpow (i : ℕ) : T (x ^ (i + 2)) = 0 := by
    rcases lt_or_ge m 2 with h | h
    · have hx0 : x ^ (i + 2) = 0 := pow_eq_zero_of_le (by omega) hm
      rw [hx0, _root_.map_zero]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact ih (k + 1) (by omega) (by rw [← pow_mul]; exact pow_eq_zero_of_le (by lia) hm)
  -- So the cycle sum at `(x, …, x)` is a power of `T x`.
  have hsum (n : ℕ) : cycleSum T (fun _ : Fin n ↦ x) = T x ^ n := by
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [const_eq_cons, cycleSum_cons_const hT.map_mul_comm, sum_range_succ',
        sum_eq_zero fun j _ ↦ by rw [← pow_succ', hpow, mul_zero]]
      simp [ihn, pow_succ]
  exact pow_eq_zero_iff (Nat.succ_ne_zero d) |>.mp ((hsum _).symm.trans (hT.cycleSum_eq_zero _))

/-- The value of a `d`-dimensional pseudocharacter at an idempotent is a natural number `≤ d`. -/
theorem exists_nat_eq_of_isIdempotentElem [NoZeroDivisors A] {e : R} (he : IsIdempotentElem e) :
    ∃ j ≤ d, T e = j := by
  obtain ⟨j, hj, h⟩ := T.exists_nat_mul_of_integralNewtonPolynomial_eq_zero (l := 1) (y := e)
    (d := d) (by simpa using he.eq) (by
      rw [← cycleSum_const_eq_eval_integralNewtonPolynomial hT.map_mul_comm,
        hT.cycleSum_eq_zero])
  exact ⟨j, hj, by simpa using h⟩

end Semiring

section Ring

variable [Ring R] [Algebra A R] {T : R →ₗ[A] A} (hT : IsPseudocharacter T d)
include hT

/-- **The Cayley–Hamilton identity** for a `d`-dimensional pseudocharacter `T`: the element
`∑_{j ≤ d} (-1) ^ j (d! / (d - j)!) S_{d - j}(x) x ^ j` is in the radical of the trace pairing of
`T`, where `S_i(x)` is the cycle sum of `T` at the constant `i`-tuple `(x, …, x)`. -/
theorem sum_smul_pow_mem_traceRadical (x : R) :
    ∑ j ∈ range (d + 1), ((-1) ^ j * d.descFactorial j * cycleSum T fun _ : Fin (d - j) ↦ x) •
      x ^ j ∈ T.traceRadical hT.map_mul_comm := by
  refine (LinearMap.mem_traceRadical_iff_left _ _).mpr fun y ↦ ?_
  simpa [mul_sum, cycleSum_cons_const hT.map_mul_comm] using
    hT.cycleSum_eq_zero (Fin.cons y fun _ ↦ x)

/-- An idempotent on which a `d`-dimensional pseudocharacter `T` is zero is in the radical of the
trace pairing, if `d!` is a unit. -/
theorem mem_traceRadical_of_isIdempotentElem (hd : IsUnit (d.factorial : A)) {e : R}
    (he : IsIdempotentElem e) (h0 : T e = 0) : e ∈ T.traceRadical hT.map_mul_comm := by
  -- The cycle sums at `(e, …, e)` are zero, so one term of the Cayley–Hamilton identity remains.
  have hsum (n : ℕ) (hn : n ≠ 0) : cycleSum T (fun _ : Fin n ↦ e) = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [cycleSum_const_eq_eval_integralNewtonPolynomial hT.map_mul_comm,
      T.eval_integralNewtonPolynomial_of_geometric (l := 1) (by simpa using he.eq) n 0]
    simp [prod_range_succ', h0]
  have h := hT.sum_smul_pow_mem_traceRadical e
  rw [sum_range_succ, sum_eq_zero fun j hj ↦ by
    rw [hsum _ (Nat.sub_ne_zero_of_lt (mem_range.mp hj)), mul_zero, zero_smul], zero_add,
    Nat.descFactorial_self] at h
  have hu : IsUnit ((-1) ^ d * (d.factorial : A) * cycleSum T fun _ : Fin (d - d) ↦ e) := by
    have h1 : cycleSum T (fun _ : Fin (d - d) ↦ e) = 1 := by rw [Nat.sub_self, cycleSum_fin_zero]
    rw [h1, mul_one]
    exact (isUnit_one.neg.pow d).mul hd
  have hed : e ^ d ∈ T.traceRadical hT.map_mul_comm := by
    simpa [smul_smul] using
      ((T.traceRadical hT.map_mul_comm).restrictScalars A).smul_mem (hu.unit⁻¹ : Aˣ).val h
  rcases d with _ | d
  · simpa using (T.traceRadical hT.map_mul_comm).mul_mem_left e hed
  · rwa [he.pow_succ_eq] at hed

end Ring

end IsPseudocharacter

end TauCeti
