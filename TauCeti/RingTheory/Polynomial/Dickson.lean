/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Data.Nat.Choose.Pascal

/-!
# Values and top coefficients of Dickson polynomials

Dickson polynomials of the first kind express the power sums of two elements with prescribed
product: if `x * y = a`, then `(dickson 1 a n).eval (x + y) = x ^ n + y ^ n`.

The Eichler–Selberg weights `P_k(t, a)`, defined by
`∑_{k ≥ 2} P_k(t, a) x ^ (k - 2) = (1 - t x + a x²)⁻¹`, are the Dickson values
`(dickson 2 a (k - 2)).eval t`, so no new polynomial family is introduced for them. This file proves
the generating function and the closed forms the trace formula consumes. The central one is the
evaluation at a sum `x + y` with `x * y = a`: when `t` and `a` are the trace and determinant of a
`2 × 2` matrix with eigenvalues `x` and `y`, the weight `P_{n+2}(t, a)` is the trace of the matrix
on homogeneous polynomials of degree `n`.

## Main results

* `Polynomial.dickson_one_eval_add`: if `x * y = a`, then
  `(dickson 1 a n).eval (x + y) = x ^ n + y ^ n`.
* `Polynomial.natDegree_dickson_le`, `Polynomial.coeff_dickson_self`: `dickson k a n` has degree
  at most `n`, and for `n ≠ 0` its coefficient of `X ^ n` is `1`.
* `Polynomial.natDegree_dickson`, `Polynomial.isMonicOfDegree_dickson`: over a nontrivial ring
  `dickson k a n` has degree `n`, and for `n ≠ 0` it is monic.
* `Polynomial.nextCoeff_dickson`, `Polynomial.coeff_dickson_add_two`: for every kind `k`, the
  coefficient below the leading one vanishes, and the coefficient of `X ^ n` in
  `dickson k a (n + 2)` is `(k - n - 3) a`. For the first kind this is `-(n + 2) a`, which
  determines `a` when `n + 2` is invertible.
* `Polynomial.dickson_param_zero`: for `n ≠ 0`, `dickson k 0 n = X ^ n` for every kind `k`.
* `Polynomial.dickson_two_eval_add`: if `x * y = a`, then
  `(dickson 2 a n).eval (x + y) = ∑ i ∈ range (n + 1), x ^ i * y ^ (n - i)`.
* `Polynomial.dickson_two_eval_add_mul_sub`: if `x * y = a`, then
  `(dickson 2 a n).eval (x + y) * (x - y) = x ^ (n + 1) - y ^ (n + 1)`, the quotient formula with
  the division cleared.
* `Polynomial.dickson_two_sq_eval_two_mul`: `(dickson 2 (x ^ 2) n).eval (2 * x) = (n + 1) * x ^ n`,
  the repeated-root case `t² = 4 a`, where the quotient formula says nothing.
* `Polynomial.map_eval_dickson`: a ring homomorphism `f` maps `(dickson k a n).eval b` to
  `(dickson k (f a) n).eval (f b)`.
* `Polynomial.dickson_sq_mul_eval_mul`: for every kind `k`,
  `(dickson k (s ^ 2 * a) n).eval (s * t) = s ^ n * (dickson k a n).eval t`; as an identity of
  polynomials this is `Polynomial.dickson_sq_mul_comp_C_mul`.
* `Polynomial.dickson_two_sq_eval_mul`:
  `(dickson 2 (s ^ 2) n).eval (s * t) = s ^ n * (Chebyshev.S R n).eval t`, the division-free form
  of `P_k(t, s²) = s ^ (k - 2) * U_{k-2}(t / (2 s))`.
* `Polynomial.mk_dickson_two_eval_mul_one_sub_add_eq_one`: the generating function
  `(∑ₙ (dickson 2 a n).eval t * Xⁿ) * (1 - t X + a X²) = 1`.
* `Polynomial.dickson_two_eval_zero_two_mul`, `Polynomial.dickson_eval_one_add_three`,
  `Polynomial.dickson_eval_neg_one_add_three`: the weights `P_{n+2}(t, 1)` at the traces
  `t = 0, 1, -1` of the elliptic elements of `SL(2, ℤ)`, which have periods `4`, `6` and `3` in `n`
  (`Polynomial.dickson_eval_one_six_mul_add`, `Polynomial.dickson_eval_neg_one_three_mul_add`).
  The periods at `t = ±1` hold for Dickson polynomials of every kind with parameter `1`.
* `TauCeti.X_pow_eq_sum_dickson_two`: `X ^ n = ∑_{2i ≤ n} (C(n, i) - C(n, i - 1)) eⁱ E_{n-2i}`
  for `E_j = dickson 2 e j`, which inverts `E_n = X ^ n - (n - 1) e X ^ (n - 2) + ⋯` for `n ≥ 2`.
* `TauCeti.iterate_eval_dickson`: for every kind `k`, iterating `(x, y) ↦ (y, t y - a x)` steps
  the values `E_j = (dickson k a j).eval t` from `(E_j, E_{j+1})` to `(E_{j+m}, E_{j+m+1})`.
* `TauCeti.dickson_eval_intCast`: for every kind `k`, at integers `a` and `t`,
  `(dickson k a m).eval t` is the image of the integer that `m` such steps compute from
  `(3 - k, t)`, which the kernel can evaluate.

## References

* D. Zagier, *The Eichler–Selberg trace formula on `SL₂(ℤ)`*, appendix to S. Lang,
  *Introduction to Modular Forms*, Springer, 1976.
* A. Popa and D. Zagier, *An elementary proof of the Eichler–Selberg trace formula*,
  J. Reine Angew. Math. **762** (2020), 105–122, arXiv:1711.00327.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), files
  `POLY/Composition/Descent.lean` and `POLY/Composition/DicksonFactor.lean`, is a prior
  formalization, for the first kind, of the homogeneity as an identity of polynomials, the degree
  and the two coefficients below the leading one.
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Evaluation of a Dickson polynomial commutes with ring homomorphisms. -/
@[simp]
theorem map_eval_dickson {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (k : ℕ) (a b : R) (n : ℕ) :
    f ((dickson k a n).eval b) = (dickson k (f a) n).eval (f b) := by
  rw [← RingHom.coe_coe f, ← eval_map_apply, map_dickson]

/-- **The Dickson polynomial of the first kind at `x + y` is the power sum `x ^ n + y ^ n`**, when
its parameter is `x * y`. This generalizes Mathlib's `dickson_one_one_eval_add_inv` from the
parameter one, using the same recurrence. -/
theorem dickson_one_eval_add {x y a : R} (h : x * y = a) (n : ℕ) :
    (dickson 1 a n).eval (x + y) = x ^ n + y ^ n := by
  subst h
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp
  | more n ih₀ ih₁ =>
    simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C, ih₀, ih₁]
    ring

/-- **The Dickson polynomial `dickson k a n` has degree at most `n`**, for every kind `k` and
parameter `a`. -/
theorem natDegree_dickson_le (k : ℕ) (a : R) : ∀ n : ℕ, (dickson k a n).natDegree ≤ n
  | 0 => by
    rw [dickson_zero]
    exact (natDegree_sub_le _ _).trans (by simp)
  | 1 => by simpa using natDegree_X_le
  | n + 2 => by
    rw [dickson_add_two]
    have h₁ := natDegree_dickson_le k a (n + 1)
    have h₀ := natDegree_dickson_le k a n
    have hX : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
    refine (natDegree_sub_le_of_le natDegree_mul_le (natDegree_C_mul_le _ _)).trans ?_
    omega

/-- **The coefficient of `X ^ n` in `dickson k a n` is `1`** for `n ≠ 0`, for every kind `k` and
parameter `a`: together with `natDegree_dickson_le`, the Dickson polynomials of positive index
are monic of degree `n` over a nontrivial ring. -/
theorem coeff_dickson_self (k : ℕ) (a : R) {n : ℕ} (hn : n ≠ 0) : (dickson k a n).coeff n = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dickson_add_two, coeff_sub, coeff_X_mul, ih, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((natDegree_dickson_le k a n).trans_lt (by omega)), mul_zero,
      sub_zero]

/-- Over a nontrivial ring, for every kind `k`, the Dickson polynomial of index `n` has degree
`n`. -/
@[simp]
theorem natDegree_dickson [Nontrivial R] (k : ℕ) (a : R) (n : ℕ) :
    (dickson k a n).natDegree = n := by
  refine (natDegree_dickson_le k a n).antisymm ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact Nat.zero_le _
  · exact le_natDegree_of_ne_zero (by rw [coeff_dickson_self k a hn]; exact one_ne_zero)

/-- Over a nontrivial ring, for every kind `k`, the Dickson polynomial of index `n ≠ 0` is monic of
degree `n`. -/
theorem isMonicOfDegree_dickson [Nontrivial R] (k : ℕ) (a : R) {n : ℕ} (hn : n ≠ 0) :
    IsMonicOfDegree (dickson k a n) n :=
  ⟨natDegree_dickson k a n, by
    rw [Monic, leadingCoeff, natDegree_dickson, coeff_dickson_self k a hn]⟩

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
  · rw [nextCoeff, natDegree_dickson, ite_eq_left rfl]
  · rw [nextCoeff_of_natDegree_pos (by simp), natDegree_dickson, Nat.succ_sub_one,
      coeff_dickson_add_one]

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

/-- With parameter `0`, the Dickson polynomial of positive index `n` is `X ^ n`, for every kind `k`.
At index `0` it is `3 - k`; see `Polynomial.dickson_two_zero` for the kind `k = 2`, where this is
`1`. -/
@[simp]
theorem dickson_param_zero (k : ℕ) {n : ℕ} (hn : n ≠ 0) : dickson k (0 : R) n = X ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => exact absurd rfl hn
  | one => simp
  | more n _ ih => rw [dickson_add_two, ih n.succ_ne_zero, C_0, zero_mul, sub_zero, ← pow_succ']

/-- **The Dickson polynomial of the second kind at `x + y` is the complete homogeneous symmetric
polynomial in `x` and `y`**, when its parameter is `x * y`.

When `x` and `y` are the eigenvalues of a `2 × 2` matrix, `x + y` and `x * y` are its trace and
determinant, and the right side is the trace of the matrix on homogeneous polynomials of degree
`n`; this is how the Eichler–Selberg weights enter as traces. The right side is the value of the
complete homogeneous symmetric polynomial `MvPolynomial.hsymm` at `![x, y]`, as computed by
`TauCeti.eval_hsymm_fin_two`. Compare `dickson_one_eval_add`, the first-kind analogue, where the
value is the power sum `x ^ n + y ^ n`. -/
theorem dickson_two_eval_add {x y a : R} (h : x * y = a) (n : ℕ) :
    (dickson 2 a n).eval (x + y) = ∑ i ∈ range (n + 1), x ^ i * y ^ (n - i) := by
  subst h
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp [sum_range_succ, add_comm]
  | more n ih₀ ih₁ =>
    -- peel the top term off each complete homogeneous sum, `hₘ₊₁ = x ^ (m + 1) + y * hₘ`
    simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C, ih₀, ih₁, Nat.add_sub_cancel,
      geom_sum₂_succ_eq x y (n := n + 1 + 1), geom_sum₂_succ_eq x y (n := n + 1)]
    ring

/-- **The Dickson value times `x - y` is `x ^ (n + 1) - y ^ (n + 1)`**, when `x * y = a`.

This is the quotient formula `P_k(t, a) = (x ^ (k - 1) - y ^ (k - 1)) / (x - y)` for the roots `x`,
`y` of `X² - t X + a`, stated multiplied out so that it holds in any commutative ring and at a
repeated root; for the value at a repeated root itself use `dickson_two_sq_eval_two_mul`, and for
the quotient itself, over a field at distinct roots, `dickson_two_eval_add_eq_div`. -/
theorem dickson_two_eval_add_mul_sub {x y a : R} (h : x * y = a) (n : ℕ) :
    (dickson 2 a n).eval (x + y) * (x - y) = x ^ (n + 1) - y ^ (n + 1) := by
  rw [dickson_two_eval_add h, ← geom_sum₂_mul, Nat.add_one_sub_one]

/-- **The quotient formula at distinct roots**: over a field, if `x * y = a` and `x ≠ y`, then
`(dickson 2 a n).eval (x + y) = (x ^ (n + 1) - y ^ (n + 1)) / (x - y)`. -/
theorem dickson_two_eval_add_eq_div {K : Type*} [Field K] {x y a : K} (h : x * y = a) (hxy : x ≠ y)
    (n : ℕ) : (dickson 2 a n).eval (x + y) = (x ^ (n + 1) - y ^ (n + 1)) / (x - y) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hxy) (dickson_two_eval_add_mul_sub h n)

/-- **At a repeated root the Dickson value is `(n + 1) * x ^ n`**: this is the value at `t = 2 * x`
with parameter `a = x ^ 2`, where `X² - t X + a = (X - x)²` has the repeated root `x`.

These are the `t² = 4 a` terms `P_k(2 x, x²) = (k - 1) * x ^ (k - 2)` of the Eichler–Selberg trace
formula, where `dickson_two_eval_add_mul_sub` degenerates to `0 = 0`. The other sign, `t = -2 * x`,
is the case `-x`, since `(-x) ^ 2 = x ^ 2`. -/
@[simp]
theorem dickson_two_sq_eval_two_mul (x : R) (n : ℕ) :
    (dickson 2 (x ^ 2) n).eval (2 * x) = (n + 1) * x ^ n := by
  rw [two_mul, dickson_two_eval_add (sq x).symm, ← Nat.cast_add_one]
  exact geom_sum₂_self x (n + 1)

/-- **The Dickson polynomials are homogeneous** of degree `n` when the parameter is given weight
two: for every kind `k`, scaling the argument by `s` and the parameter by `s ^ 2` scales the value
by `s ^ n`. -/
@[simp]
theorem dickson_sq_mul_eval_mul (k : ℕ) (s t a : R) (n : ℕ) :
    (dickson k (s ^ 2 * a) n).eval (s * t) = s ^ n * (dickson k a n).eval t := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih₀ ih₁ =>
    simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C, ih₀, ih₁]
    ring

/-- **The Dickson polynomials are homogeneous**, as an identity of polynomials: for every kind `k`,
`D_n(s q, s² a) = s ^ n D_n(q, a)` for every polynomial `q`. See
`Polynomial.dickson_sq_mul_eval_mul` for the values. -/
@[simp]
theorem dickson_sq_mul_comp_C_mul (k : ℕ) (s a : R) (q : R[X]) (n : ℕ) :
    (dickson k (s ^ 2 * a) n).comp (C s * q) = C (s ^ n) * (dickson k a n).comp q := by
  have h (b : R) (p : R[X]) : (dickson k b n).comp p = (dickson k (C b) n).eval p := by
    rw [← map_dickson, eval_map, comp]
  simp only [h, C_mul, C_pow, dickson_sq_mul_eval_mul]

/-- **The Dickson polynomials have the parity of their index**, for every kind `k`: negating the
argument multiplies the value by `(-1) ^ n`. For even `n` the values at `t` and `-t` agree
(rewrite with `Even.neg_one_pow`), and for odd `n` they are opposite (`Odd.neg_one_pow`).

This is not a simp lemma, since it would rewrite the left side of the simp lemma
`dickson_eval_neg_one_three_mul_add`. -/
theorem dickson_eval_neg (k : ℕ) (a t : R) (n : ℕ) :
    (dickson k a n).eval (-t) = (-1) ^ n * (dickson k a n).eval t := by
  simpa using dickson_sq_mul_eval_mul k (-1 : R) t a n

/-- **The Dickson polynomials are homogeneous under square roots of unity**, as an identity of
polynomials: for every kind `k`, if `s ^ 2 = 1`, then `D_n(s q, a) = s ^ n D_n(q, a)` for every
polynomial `q`. For `s = -1` and `q = X` this is the parity `Polynomial.dickson_eval_neg` as an
identity of polynomials. -/
theorem dickson_comp_C_mul_of_sq_eq_one (k : ℕ) {s : R} (a : R) (q : R[X]) (n : ℕ)
    (hs : s ^ 2 = 1) : (dickson k a n).comp (C s * q) = C (s ^ n) * (dickson k a n).comp q := by
  simpa [hs] using dickson_sq_mul_comp_C_mul k s a q n

/-- **The Dickson polynomial of the second kind with square parameter is a rescaled Chebyshev
polynomial**.

Since `Chebyshev.S R n` is `U_n(X / 2)`, this is the division-free form of the identity
`P_k(t, s²) = s ^ (k - 2) * U_{k-2}(t / (2 s))` relating the Eichler–Selberg weights to the
Chebyshev polynomials of the second kind; at `s = 1` it is Mathlib's
`dickson_two_one_eq_chebyshev_S` evaluated at `t`. For `Chebyshev.U` itself take `2 * t` for `t`:
`Chebyshev.S_comp_two_mul_X` and `eval_comp` turn `(Chebyshev.S R n).eval (2 * t)` into
`(Chebyshev.U R n).eval t` without inverting `2`. -/
@[simp]
theorem dickson_two_sq_eval_mul (s t : R) (n : ℕ) :
    (dickson 2 (s ^ 2) n).eval (s * t) = s ^ n * (Chebyshev.S R n).eval t := by
  rw [← mul_one (s ^ 2), dickson_sq_mul_eval_mul, dickson_two_one_eq_chebyshev_S]

/-- **The generating function of the Dickson values**:
`(∑ₙ (dickson 2 a n).eval t * Xⁿ) * (1 - t X + a X²) = 1` in `R⟦X⟧`.

This identifies the Eichler–Selberg weights with the Dickson values in any commutative ring, with
no inverse taken. Over a field, `PowerSeries.eq_inv_iff_mul_eq_one`
turns it into `PowerSeries.mk (fun n ↦ (dickson 2 a n).eval t) = (1 - C t * X + C a * X ^ 2)⁻¹`. -/
theorem mk_dickson_two_eval_mul_one_sub_add_eq_one (t a : R) :
    (PowerSeries.mk fun n ↦ (dickson 2 a n).eval t) *
      (1 - PowerSeries.C t * PowerSeries.X + PowerSeries.C a * PowerSeries.X ^ 2) = 1 := by
  simp only [mul_comm (PowerSeries.mk _), add_mul, sub_mul, one_mul, sq, mul_assoc]
  -- compare coefficients; at `X ^ (n + 2)` this is the recurrence `dickson_add_two`
  ext (_ | _ | n) <;> norm_num

/-! ### The weights at the traces `0` and `±1`

The elliptic elements `S = !![0, -1; 1, 0]`, `U = !![1, -1; 1, 0]` and `U² = !![0, -1; 1, -1]` of
`SL(2, ℤ)` have traces `0`, `1` and `-1`, so their traces on binary forms of degree `n` are the
weights `P_{n+2}(0, 1)`, `P_{n+2}(1, 1)` and `P_{n+2}(-1, 1)`. With parameter `1` the recurrence
makes these periodic in `n`; at `t = ±1` only the recurrence is used, so the periods hold for the
values `(dickson k 1 n).eval (±1)` of every kind `k`. -/

/-- `P_{2m+2}(0, a) = (-a) ^ m`. -/
@[simp]
theorem dickson_two_eval_zero_two_mul (a : R) (m : ℕ) :
    (dickson 2 a (2 * m)).eval 0 = (-a) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [mul_add, mul_one, dickson_add_two]
    simp [ih, pow_succ]
    ring

/-- With parameter `1`, the Dickson values at `1` change sign under `n ↦ n + 3`, for every kind
`k`; for `k = 2` this is `P_{n+5}(1, 1) = -P_{n+2}(1, 1)`. -/
theorem dickson_eval_one_add_three (k n : ℕ) :
    (dickson k (1 : R) (n + 3)).eval 1 = -(dickson k (1 : R) n).eval 1 := by
  simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C, one_mul]
  ring

/-- With parameter `1`, the Dickson values at `-1` are unchanged under `n ↦ n + 3`, for every kind
`k`; for `k = 2` this is `P_{n+5}(-1, 1) = P_{n+2}(-1, 1)`. -/
theorem dickson_eval_neg_one_add_three (k n : ℕ) :
    (dickson k (1 : R) (n + 3)).eval (-1) = (dickson k (1 : R) n).eval (-1) := by
  simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C, one_mul]
  ring

/-- With parameter `1`, the Dickson values at `1` have period `6` in the index, for every kind
`k`. -/
@[simp]
theorem dickson_eval_one_six_mul_add (k j r : ℕ) :
    (dickson k (1 : R) (6 * j + r)).eval 1 = (dickson k (1 : R) r).eval 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, add_right_comm, dickson_eval_one_add_three, dickson_eval_one_add_three,
      neg_neg, ih]

/-- With parameter `1`, the Dickson values at `-1` have period `3` in the index, for every kind
`k`. -/
@[simp]
theorem dickson_eval_neg_one_three_mul_add (k j r : ℕ) :
    (dickson k (1 : R) (3 * j + r)).eval (-1) = (dickson k (1 : R) r).eval (-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, add_right_comm, dickson_eval_neg_one_add_three, ih]

end Polynomial

namespace TauCeti

open Polynomial

variable {R : Type*} [CommRing R]

/-! ### Powers of `X` -/

/-- The coefficient `C(n, i) - C(n, n + 1 - i)` of `X_pow_eq_sum_dickson_two`. -/
private def dicksonTwoCoeff (n i : ℕ) : ℤ :=
  n.choose i - n.choose (n + 1 - i)

/-- The term `eⁱ E_{n-2i}` of `X_pow_eq_sum_dickson_two`, extended by `0` past `2 i = n`. -/
private noncomputable def dicksonTwoTerm (e : R) (n i : ℕ) : R[X] :=
  if n < 2 * i then 0 else C (e ^ i) * dickson 2 e (n - 2 * i)

/-- Pascal's rule for the coefficients: `c(n + 1, i + 1) = c(n, i + 1) + c(n, i)` for `i ≤ n`
(`Nat.choose_succ_succ_sub_choose_succ_sub`). -/
private theorem dicksonTwoCoeff_add_one {n i : ℕ} (hi : i ≤ n) :
    dicksonTwoCoeff (n + 1) (i + 1) = dicksonTwoCoeff n (i + 1) + dicksonTwoCoeff n i := by
  simp only [dicksonTwoCoeff, Nat.add_sub_add_right]
  exact Nat.choose_succ_succ_sub_choose_succ_sub hi

/-- Multiplying by `X` raises the terms: `X E₀ = E₁`, and `X E_m = E_{m+1} + e E_{m-1}` for
`m ≥ 1`. At `2 i = n + 1` this fails, as `E_{n-2i}` is then the `0` past the end. -/
private theorem X_mul_dicksonTwoTerm (e : R) {n i : ℕ} (hi : 2 * i ≠ n + 1) :
    X * dicksonTwoTerm e n i = dicksonTwoTerm e (n + 1) i + dicksonTwoTerm e (n + 1) (i + 1) := by
  rcases lt_trichotomy n (2 * i) with h | rfl | h
  · -- past the end, all three terms are `0`
    simp (disch := omega) only [dicksonTwoTerm, ite_eq_left, mul_zero, add_zero]
  · -- `X E₀ = E₁`, and `E_{-1}` is past the end
    have h₁ : 2 * i + 1 < 2 * (i + 1) := by omega
    norm_num [dicksonTwoTerm, h₁]
    ring
  · -- `X E_{m+1} = E_{m+2} + e E_m` for `m + 1 = n - 2 i`
    obtain ⟨m, hm⟩ : ∃ m, n - 2 * i = m + 1 := ⟨n - 2 * i - 1, by omega⟩
    have hm₂ : n + 1 - 2 * i = m + 2 := by omega
    have hm₀ : n + 1 - 2 * (i + 1) = m := by omega
    simp (disch := omega) only [dicksonTwoTerm, ite_eq_right, hm, hm₂, hm₀, dickson_add_two,
      pow_succ, C_mul]
    ring

/-- **Powers of `X` in terms of the Dickson polynomials of the second kind**:
`X ^ n = ∑_{2i ≤ n} (C(n, i) - C(n, i - 1)) eⁱ E_{n-2i}` for `E_j = dickson 2 e j`, which inverts
`E_n = X ^ n - (n - 1) e X ^ (n - 2) + ⋯` for `n ≥ 2`. The subtracted coefficient is written
`n.choose (n + 1 - i)`: by symmetry it is `C(n, i - 1)` for `i ≥ 1`, and it is `0` at `i = 0`. -/
theorem X_pow_eq_sum_dickson_two (e : R) (n : ℕ) :
    (X : R[X]) ^ n = ∑ i ∈ range (n / 2 + 1),
      ((n.choose i : ℤ) - n.choose (n + 1 - i)) • (C (e ^ i) * dickson 2 e (n - 2 * i)) := by
  -- induct on `n` with Pascal's rule and the recurrences `X E₀ = E₁` and
  -- `X E_m = E_{m+1} + e E_{m-1}` for `m ≥ 1`, writing `c` and `F` for the coefficients and terms
  set c := dicksonTwoCoeff
  set F := dicksonTwoTerm e
  have hF (n : ℕ) : X ^ n = ∑ i ∈ range (n + 1), c n i • F n i := by
    induction n with
    | zero => norm_num [c, F, dicksonTwoCoeff, dicksonTwoTerm]
    | succ n ih =>
      -- multiplying by `X` raises each term; at `2 i = n + 1` the coefficient `c n i` is `0`
      have hterm (i : ℕ) :
          X * (c n i • F n i) = c n i • F (n + 1) i + c n i • F (n + 1) (i + 1) := by
        rw [mul_smul_comm, ← smul_add]
        by_cases h : 2 * i = n + 1
        · have hi : n + 1 - i = i := by omega
          simp [c, dicksonTwoCoeff, hi]
        · exact congrArg (c n i • ·) (X_mul_dicksonTwoTerm e h)
      -- the term `i = n + 1` is past the end, and both coefficients at `i = 0` are `1`
      have hlast : F (n + 1) (n + 1) = 0 := by
        simp (disch := omega) only [F, dicksonTwoTerm, ite_eq_left]
      have hc₀ (n : ℕ) : c n 0 = 1 := by simp [c, dicksonTwoCoeff]
      calc X ^ (n + 1)
          = ∑ i ∈ range (n + 1), c n i • F (n + 1) i +
              ∑ i ∈ range (n + 1), c n i • F (n + 1) (i + 1) := by
            rw [pow_succ', ih, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun i _ ↦ hterm i
        _ = ∑ i ∈ range n, (c n (i + 1) + c n i) • F (n + 1) (i + 1) + c n 0 • F (n + 1) 0 := by
            rw [sum_range_succ' (fun i ↦ c n i • F (n + 1) i),
              sum_range_succ (fun i ↦ c n i • F (n + 1) (i + 1)), hlast, smul_zero, add_zero]
            simp only [add_smul, sum_add_distrib]
            abel
        _ = ∑ i ∈ range (n + 1 + 1), c (n + 1) i • F (n + 1) i := by
            rw [sum_range_succ, sum_range_succ', hlast, smul_zero, add_zero, hc₀, hc₀]
            congr 1
            refine sum_congr rfl fun i hi ↦ ?_
            rw [mem_range] at hi
            exact congrArg (· • F (n + 1) (i + 1)) (dicksonTwoCoeff_add_one hi.le).symm
  -- the terms past `i = n / 2` vanish
  have hlen : n / 2 + 1 ≤ n + 1 := by omega
  rw [hF n, ← sum_range_add_sum_Ico _ hlen,
    sum_eq_zero (s := Ico (n / 2 + 1) (n + 1)) fun i hi ↦ ?_, add_zero]
  · refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    simp (disch := omega) only [c, F, dicksonTwoCoeff, dicksonTwoTerm, ite_eq_right]
  · rw [mem_Ico] at hi
    simp (disch := omega) only [F, dicksonTwoTerm, ite_eq_left, smul_zero]

/-! ### Evaluation by the recurrence -/

/-- **The Dickson values follow their recurrence**: for every kind `k`, the update
`(x, y) ↦ (y, t y - a x)`, iterated `m` times, takes `(E_j, E_{j+1})` to `(E_{j+m}, E_{j+m+1})`,
where `E_j = (dickson k a j).eval t`. -/
theorem iterate_eval_dickson (k : ℕ) (a t : R) (m j : ℕ) :
    (fun p : R × R ↦ (p.2, t * p.2 - a * p.1))^[m]
        ((dickson k a j).eval t, (dickson k a (j + 1)).eval t) =
      ((dickson k a (j + m)).eval t, (dickson k a (j + m + 1)).eval t) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    -- the last step is the recurrence `E_{j+m+2} = t E_{j+m+1} - a E_{j+m}`
    rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc]
    simp [dickson_add_two]

/-- **Dickson values at integers by the recurrence**: for every kind `k`, at integers `a` and `t`,
the value `(dickson k a m).eval t` is the image of the first entry of `m` steps of
`(x, y) ↦ (y, t y - a x)` from `(E₀, E₁) = (3 - k, t)`. As `Nat.iterate` is exposed, the kernel
can evaluate this integer. -/
theorem dickson_eval_intCast (k : ℕ) (a t : ℤ) (m : ℕ) :
    (dickson k (a : R) m).eval (t : R) =
      (((fun p : ℤ × ℤ ↦ (p.2, t * p.2 - a * p.1))^[m] (3 - (k : ℤ), t)).1 : R) := by
  have h := map_eval_dickson (Int.castRingHom R) k a t m
  have h₀ := iterate_eval_dickson k a t m 0
  simp only [eq_intCast] at h
  norm_num at h₀
  rw [← h, h₀]

end TauCeti
