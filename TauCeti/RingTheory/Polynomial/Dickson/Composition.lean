/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Polynomial.Dickson
import TauCeti.NumberTheory.LucasSequence.Specializations
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Composition, top coefficients and derivatives of Dickson polynomials

Write `D_n(X, a)` for the Dickson polynomial `dickson 1 a n` of the first kind. It is determined by
`D_n(x + y, x y) = x ^ n + y ^ n`, so substituting one Dickson polynomial into another multiplies
the indices, once the parameter is adjusted: `D_m(D_n(X, a), a ^ n) = D_{mn}(X, a)`. For the
parameter `1` this is Mathlib's `Polynomial.dickson_one_one_mul`; here it holds for every parameter,
over every commutative ring, as the index-multiplication identity `TauCeti.lucasV_mul` of Lucas
sequences.

Dickson polynomials are homogeneous when `X` has weight one and the parameter weight two, which
says how they change under `X ↦ s X`. Their coefficient below the leading one vanishes, and the next
one determines the parameter whenever the index is invertible.

## Main results

* `Polynomial.dickson_one_comp`: `D_m(D_n(X, a), a ^ n) = D_{mn}(X, a)`.
* `Polynomial.dickson_sq_mul_comp_C_mul_X`: `D_n(s X, s² a) = s ^ n D_n(X, a)`, for every kind.
* `Polynomial.isMonicOfDegree_dickson`: Dickson polynomials of index `n ≠ 0` are monic of
  degree `n`.
* `Polynomial.nextCoeff_dickson`, `Polynomial.coeff_dickson_add_two`: the coefficients of
  `X ^ (n - 1)` and `X ^ (n - 2)`.
* `Polynomial.derivative_dickson_one`: the derivative of `D_{n + 1}(X, a)` is `(n + 1) E_n(X, a)`,
  for the Dickson polynomial `E_n(X, a) = dickson 2 a n` of the second kind.

## References

* R. Lidl, H. Niederreiter, *Finite Fields*, Encyclopedia of Mathematics and its Applications 20,
  2nd ed., Cambridge University Press, 1997, Chapter 7, §2.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.4.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-! ### Composites -/

/-- **The composition law for Dickson polynomials of the first kind**:
`D_m(D_n(X, a), a ^ n) = D_{mn}(X, a)`. The case `a = 1` is Mathlib's
`Polynomial.dickson_one_one_mul`; for the values, this is `TauCeti.lucasV_mul`. -/
@[simp]
theorem dickson_one_comp (a : R) (m n : ℕ) :
    (dickson 1 (a ^ n) m).comp (dickson 1 a n) = dickson 1 a (m * n) := by
  have h (b : R) (p : R[X]) (k : ℕ) : TauCeti.lucasV p (C b) k = (dickson 1 b k).comp p := by
    rw [TauCeti.lucasV_eq_dickson_eval, ← map_dickson, eval_map, comp]
  have hmul := TauCeti.lucasV_mul X (C a) n m
  rwa [← C_pow, h, h, h, comp_X, comp_X, mul_comm, eq_comm] at hmul

/-- **The Dickson polynomials are homogeneous**, as an identity of polynomials: for every kind `k`,
`D_n(s X, s² a) = s ^ n D_n(X, a)`. See `Polynomial.dickson_sq_mul_eval_mul` for the values. -/
@[simp]
theorem dickson_sq_mul_comp_C_mul_X (k : ℕ) (s a : R) (n : ℕ) :
    (dickson k (s ^ 2 * a) n).comp (C s * X) = C (s ^ n) * dickson k a n := by
  have h := dickson_sq_mul_eval_mul k (C s) X (C a) n
  rwa [← C_pow, ← C_mul, ← map_dickson, ← map_dickson, eval_map, eval_map, eval₂_C_X, ← C_pow] at h

/-! ### Top coefficients -/

/-- For every kind `k`, the Dickson polynomial of index `n ≠ 0` is monic of degree `n`. -/
theorem isMonicOfDegree_dickson [Nontrivial R] (k : ℕ) (a : R) {n : ℕ} (hn : n ≠ 0) :
    IsMonicOfDegree (dickson k a n) n := by
  have h := coeff_dickson_self k a hn
  have hdeg : (dickson k a n).natDegree = n :=
    (natDegree_dickson_le k a n).antisymm (le_natDegree_of_ne_zero (by rw [h]; exact one_ne_zero))
  exact ⟨hdeg, by rw [Monic, leadingCoeff, hdeg, h]⟩

/-- For every kind `k`, the coefficient of `X ^ n` in the Dickson polynomial of index `n + 1` is
`0`. -/
@[simp]
theorem coeff_dickson_add_one (k : ℕ) (a : R) (n : ℕ) : (dickson k a (n + 1)).coeff n = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dickson_add_two, coeff_sub, coeff_X_mul, ih, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((natDegree_dickson_le k a n).trans_lt n.lt_succ_self),
      mul_zero, sub_zero]

/-- For every kind `k`, the coefficient below the leading one vanishes in the Dickson polynomials
of positive index. At index `0` it vanishes too, since the polynomial is constant. -/
@[simp]
theorem nextCoeff_dickson (k : ℕ) (a : R) (n : ℕ) : (dickson k a n).nextCoeff = 0 := by
  nontriviality R
  rcases n with _ | n
  · have h : (dickson k a 0).natDegree = 0 := Nat.le_zero.mp (natDegree_dickson_le k a 0)
    rw [nextCoeff, ite_eq_left h]
  · have h := (isMonicOfDegree_dickson k a n.succ_ne_zero).natDegree_eq
    rw [nextCoeff_of_natDegree_pos (h ▸ n.succ_pos), h, Nat.succ_sub_one, coeff_dickson_add_one]

/-- For every kind `k`, the coefficient of `X ^ n` in the Dickson polynomial of index `n + 2` is
`(k - n - 3) a`. For the first kind it is `-(n + 2) a`. -/
theorem coeff_dickson_add_two (k : ℕ) (a : R) (n : ℕ) :
    (dickson k a (n + 2)).coeff n = (k - n - 3) * a := by
  induction n with
  | zero =>
    rw [dickson_two, coeff_sub, coeff_X_pow, coeff_C_mul,
      show (3 - k : R[X]) = C (3 - k : R) by simp [C_ofNat], coeff_C_zero]
    simp
    ring
  | succ n ih =>
    rw [dickson_add_two, coeff_sub, coeff_X_mul, ih, coeff_C_mul,
      coeff_dickson_self k a n.succ_ne_zero]
    push_cast
    ring

/-! ### Derivatives -/

/-- **The derivative of a Dickson polynomial of the first kind** is a multiple of one of the second
kind: `D_{n + 1}' = (n + 1) E_n`. -/
theorem derivative_dickson_one (a : R) (n : ℕ) :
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

end Polynomial
