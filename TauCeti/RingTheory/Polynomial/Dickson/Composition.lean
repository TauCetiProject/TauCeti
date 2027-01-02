/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson
import TauCeti.NumberTheory.LucasSequence.Specializations

/-!
# Composition and derivatives of Dickson polynomials of the first kind

Write `D_n(X, a)` for the Dickson polynomial `dickson 1 a n` of the first kind. It is determined by
`D_n(x + y, x y) = x ^ n + y ^ n`, so substituting one Dickson polynomial into another multiplies
the indices, once the parameter is adjusted: `D_m(D_n(X, a), a ^ n) = D_{mn}(X, a)`. For the
parameter `1` this is Mathlib's `Polynomial.dickson_one_one_mul`; here it holds for every parameter,
over every commutative ring, as the index-multiplication identity `TauCeti.lucasV_mul` of Lucas
sequences.

The derivative of a Dickson polynomial of the first kind is a multiple of one of the second kind.
This too comes from an identity of Lucas sequences, `TauCeti.two_mul_lucasU_succ_eq`.

## Main results

* `Polynomial.dickson_one_comp_dickson_one`: `D_m(D_n(X, a), a ^ n) = D_{mn}(X, a)`.
* `Polynomial.derivative_dickson_one_add_one`: the derivative of `D_{n + 1}(X, a)` is
  `(n + 1) E_n(X, a)`, for the Dickson polynomial `E_n(X, a) = dickson 2 a n` of the second kind.
* `Polynomial.derivative_dickson_one_eq_zero`: the derivative of `D_n(X, a)` vanishes if `n = 0` in
  the coefficient ring.

## References

* R. Lidl, H. Niederreiter, *Finite Fields*, Encyclopedia of Mathematics and its Applications 20,
  2nd ed., Cambridge University Press, 1997, Chapter 7, §2.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.4.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), file
  `POLY/Composition/Dickson.lean`, is a prior formalization of the composition law. The proof here
  uses Lucas sequences instead.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- **The composition law for Dickson polynomials of the first kind**:
`D_m(D_n(X, a), a ^ n) = D_{mn}(X, a)`. The case `a = 1` is Mathlib's
`Polynomial.dickson_one_one_mul`; for the values, this is `TauCeti.lucasV_mul`. -/
@[simp]
theorem dickson_one_comp_dickson_one (a : R) (m n : ℕ) :
    (dickson 1 (a ^ n) m).comp (dickson 1 a n) = dickson 1 a (m * n) := by
  have h (b : R) (p : R[X]) (k : ℕ) : TauCeti.lucasV p (C b) k = (dickson 1 b k).comp p := by
    rw [TauCeti.lucasV_eq_dickson_eval, ← map_dickson, eval_map, comp]
  have hmul := TauCeti.lucasV_mul X (C a) n m
  simpa only [← C_pow, h, comp_X, mul_comm n m] using hmul.symm

/-- **The derivative of a Dickson polynomial of the first kind** is a multiple of one of the second
kind: `D_{n + 1}(X, a)' = (n + 1) E_n(X, a)`, where `E_n(X, a) = dickson 2 a n`. -/
theorem derivative_dickson_one_add_one (a : R) (n : ℕ) :
    derivative (dickson 1 a (n + 1)) = (n + 1 : R[X]) * dickson 2 a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [dickson_zero]; norm_num
  | one => rw [one_add_one_eq_two, dickson_two]; simp
  | more n ih₀ ih₁ =>
    have h : 2 * dickson 2 a (n + 2) = X * dickson 2 a (n + 1) + dickson 1 a (n + 2) := by
      simpa [TauCeti.lucasU_succ_eq_dickson_eval, TauCeti.lucasV_eq_dickson_eval, ← map_dickson,
        eval_map, eval₂_C_X] using TauCeti.two_mul_lucasU_succ_eq X (C a) (n + 2)
    rw [dickson_add_two 1 a (n + 1), derivative_sub, derivative_mul, derivative_X,
      derivative_C_mul, ih₀, ih₁]
    push_cast
    rw [dickson_add_two 2 a n] at h ⊢
    linear_combination -h

/-- If `n` is zero in the coefficient ring, the derivative of the Dickson polynomial `D_n(X, a)` of
the first kind vanishes. -/
theorem derivative_dickson_one_eq_zero (a : R) {n : ℕ} (hn : (n : R) = 0) :
    derivative (dickson 1 a n) = 0 := by
  rcases n with _ | n
  · rw [dickson_zero]
    simp
  · rw [derivative_dickson_one_add_one, ← Nat.cast_add_one, ← C_eq_natCast, hn, C_0, zero_mul]

end Polynomial
