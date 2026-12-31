/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Derivative

/-!
# The derivative and the raising relation of the Jacobi polynomials

For the Jacobi polynomials `Pₙ^{(α,β)} = Polynomial.jacobi α β n` over a commutative `ℚ`-algebra
this file proves the derivative formula (DLMF 18.9.15)

`(Pₙ₊₁^{(α,β)})' = ((n + α + β + 2) / 2) Pₙ^{(α+1,β+1)}`

and the raising relation

`(X - 1) (X + 1) (Pₙ^{(α+1,β+1)})' + ((β + 1) (X - 1) + (α + 1) (X + 1)) Pₙ^{(α+1,β+1)}
  = 2 (n + 1) Pₙ₊₁^{(α,β)}`,

which expresses `Pₙ₊₁^{(α,β)}` through `Pₙ^{(α+1,β+1)}` and its derivative. Over the reals it is
the polynomial content of the differentiation formula (DLMF 18.9.16)

`d/dx ((1 - x)^(α+1) (1 + x)^(β+1) Pₙ^{(α+1,β+1)}(x))
  = -2 (n + 1) (1 - x)^α (1 + x)^β Pₙ₊₁^{(α,β)}(x)`,

the inductive step of the Rodrigues formula for the Jacobi polynomials.

Both proofs are termwise computations in the products `(X - 1)^i (X + 1)^k` of the defining sum,
and both reduce to the coefficient identities
`Polynomial.jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_snd` and
`Polynomial.jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_fst`. For the derivative formula, the
derivative of a combination of the products of total degree `n + 1` is re-expanded in the products
of total degree `n` by `Polynomial.derivative_sum_smul_X_add_C_pow_mul_X_add_C_pow`, and the
resulting coefficient identity is the sum of the two coefficient identities.

The proof of the raising relation expands both sides in these products, indexed by the
antidiagonal `i + k = n`. Multiplying by `(X - 1) (X + 1)` turns the derivative of
`(X - 1)^i (X + 1)^k` into `i (X - 1)^i (X + 1)^(k+1) + k (X - 1)^(i+1) (X + 1)^k`, and the two
resulting families match the two halves of `(n + 1) = i + k` on the antidiagonal of `n + 1`, one
coefficient identity for each half.

## Main statements

* `Polynomial.derivative_jacobi`: the derivative of the polynomial of index `n + 1` is a scalar
  multiple of the polynomial of index `n` with both parameters raised by one. It is a `simp`
  lemma: it rewrites the derivative of a Jacobi polynomial whose index is a successor `n + 1` to
  that scalar multiple. An index that is only known to be positive is not matched.
* `Polynomial.X_sub_one_mul_X_add_one_mul_derivative_jacobi_add_one`: the raising relation.
* `Polynomial.one_sub_X_sq_mul_derivative_derivative_jacobi`: the Jacobi differential equation
  (DLMF Table 18.8.1), valid for arbitrary parameters.
* `Polynomial.coeff_one_sub_X_sq_mul_derivative_derivative_add_of_natDegree_le`: the Jacobi
  differential operator is triangular in the monomial basis.
* `Polynomial.eq_C_mul_jacobi_of_ode`: over a field of characteristic zero, when
  `(n + α + β + 1)_n ≠ 0`, every polynomial solution of degree at most `n` of the Jacobi equation
  of index `n` is a multiple of `Pₙ^{(α,β)}`; `Polynomial.eq_C_mul_jacobi_of_ode_real` is the case
  of real parameters with `-2 < α + β`.
* `Polynomial.iterate_derivative_jacobi`: the iterated derivative over a commutative `ℚ`-algebra,
  with arbitrary parameters and a rising-factorial coefficient.
* `Polynomial.iterate_derivative_jacobi_zero_zero`: over a field of characteristic zero, the
  `n`-th derivative of the Legendre polynomial `P_l` is `((l + n)! / (2ⁿ l!)) P_{l-n}^{(n,n)}`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov>, 18.5.8 (the
  explicit sum), 18.9.15 (the derivative) and 18.9.16 (the differentiation formula).
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, (4.10.1).
-/

public section

open scoped Nat

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The derivative -/

/-- The coefficient identity behind `Polynomial.derivative_jacobi`: the sum of
`Polynomial.jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_fst` and
`Polynomial.jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_snd` at the indices `(m, k)`. -/
private lemma derivative_jacobi_coeff (α β : R) (m k : ℕ) :
    ((m : R) + 1) * jacobiCoeff α β (m + 1) k + ((k : R) + 1) * jacobiCoeff α β m (k + 1) =
      ((m + k : ℕ) + α + β + 2) * jacobiCoeff (α + 1) (β + 1) m k := by
  push_cast
  linear_combination -jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_fst α β m k -
    jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_snd α β m k

/-- The derivative of the Jacobi polynomial of index `n + 1` is a scalar multiple of the Jacobi
polynomial of index `n` with both parameters raised by one:
`(Pₙ₊₁^{(α,β)})' = ((n + α + β + 2) / 2) Pₙ^{(α+1,β+1)}` (DLMF 18.9.15). The scalar vanishes for
`α + β = -(n + 2)`, where `Pₙ₊₁^{(α,β)}` is constant. -/
@[simp]
theorem derivative_jacobi (α β : R) (n : ℕ) :
    derivative (jacobi α β (n + 1)) =
      ((1 : ℚ) / 2) • (C (n + α + β + 2) * jacobi (α + 1) (β + 1) n) := by
  -- The shifted-power rule at the shifts `-1` and `1`, whose products are those of `jacobi_def`.
  have hd := fun f : ℕ → R => derivative_sum_smul_X_add_C_pow_mul_X_add_C_pow (-1) 1 f n
  simp only [C_1, C_neg, ← sub_eq_add_neg] at hd
  -- One factor `1 / 2` of the normalization `1 / 2 ^ (n + 1)` stays in front.
  have h2 : (1 : ℚ) / 2 ^ (n + 1) = 1 / 2 * (1 / 2 ^ n) := by ring
  -- Expand the derivative in the shifted powers of index `n`.
  rw [jacobi_def, jacobi_def, derivative_smul, hd]
  -- Collect the scalars; what remains is a termwise comparison of coefficients.
  rw [mul_smul_comm, smul_smul, ← smul_eq_C_mul, h2]
  congr 1
  rw [smul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 (mem_range.1 hk))
  -- With `n = m + k`, the exponent `n + 1 - k` of `X - 1` at index `n + 1` is `m + 1`.
  have hexp : m + k + 1 - k = m + 1 := by omega
  simp only [hexp, Nat.add_sub_add_right, Nat.add_sub_cancel, smul_smul]
  rw [← derivative_jacobi_coeff]

/-- The iterated derivative of a Jacobi polynomial over a commutative `ℚ`-algebra:
for `n ≤ l`, `(P_l^{(α,β)})^{(n)} = 2⁻ⁿ (l + α + β + 1)_n P_{l-n}^{(α+n,β+n)}`,
where `(x)_n` is the rising factorial (DLMF 18.9.15 iterated). -/
theorem iterate_derivative_jacobi (α β : R) {l n : ℕ} (hn : n ≤ l) :
    derivative^[n] (jacobi α β l) =
      ((1 : ℚ) / 2 ^ n) • (C ((ascPochhammer R n).smeval (l + α + β + 1)) *
        jacobi (α + n) (β + n) (l - n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdegree : l - n = (l - (n + 1)) + 1 := by omega
    have hparam : (l - (n + 1) : ℕ) + (α + n) + (β + n) + 2 =
        (l : R) + α + β + 1 + n := by
      rw [Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]
      ring
    have h2 : (1 : ℚ) / 2 ^ (n + 1) = (1 / 2 ^ n) * (1 / 2) := by ring
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp only [derivative_smul, derivative_C_mul]
    rw [hdegree, derivative_jacobi, hparam, mul_smul_comm, smul_smul, ← h2]
    simp only [← eval_eq_smeval, ascPochhammer_succ_eval, map_mul, mul_assoc, Nat.cast_succ,
      add_assoc]

/-! ### The raising relation -/

/-- `2ⁿ Pₙ^{(α,β)}` as a sum over the antidiagonal `i + k = n`. -/
private noncomputable def jacobiSum (α β : R) (n : ℕ) : R[X] :=
  ∑ p ∈ antidiagonal n, C (jacobiCoeff α β p.1 p.2) * ((X - 1) ^ p.1 * (X + 1) ^ p.2)

private theorem jacobi_eq_smul_jacobiSum (α β : R) (n : ℕ) :
    jacobi α β n = ((1 : ℚ) / 2 ^ n) • jacobiSum α β n := by
  rw [jacobi_def, jacobiSum, ← Nat.sum_antidiagonal_swap,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap_prod_mk, smul_eq_C_mul]

omit [Algebra ℚ R] in
/-- Multiplying by `(X - 1) (X + 1)` turns the derivative of `(X - 1)^i (X + 1)^k` into a
combination of `(X - 1)^i (X + 1)^(k+1)` and `(X - 1)^(i+1) (X + 1)^k`. -/
private theorem X_sub_one_mul_X_add_one_mul_derivative_pow_mul_pow (i k : ℕ) :
    (X - 1) * (X + 1) * derivative ((X - 1 : R[X]) ^ i * (X + 1) ^ k) =
      (i : R[X]) * ((X - 1) ^ i * (X + 1) ^ (k + 1)) +
        (k : R[X]) * ((X - 1) ^ (i + 1) * (X + 1) ^ k) := by
  rcases i with _ | i <;> rcases k with _ | k <;>
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_add, derivative_X,
      derivative_one, C_eq_natCast] <;>
    push_cast <;> ring

/-- The raising relation for the sums `jacobiSum`, without the powers of `2`. -/
private theorem raising_jacobiSum (α β : R) (n : ℕ) :
    (X - 1) * (X + 1) * derivative (jacobiSum (α + 1) (β + 1) n) +
        (C (β + 1) * (X - 1) + C (α + 1) * (X + 1)) * jacobiSum (α + 1) (β + 1) n =
      (n + 1 : R[X]) * jacobiSum α β (n + 1) := by
  -- split `n + 1 = k + i` on the antidiagonal of `n + 1`, and shift each half to that of `n`
  have hsplit : (n + 1 : R[X]) * jacobiSum α β (n + 1) =
      ∑ p ∈ antidiagonal (n + 1), C (p.2 * jacobiCoeff α β p.1 p.2) *
          ((X - 1) ^ p.1 * (X + 1) ^ p.2) +
        ∑ p ∈ antidiagonal (n + 1), C (p.1 * jacobiCoeff α β p.1 p.2) *
          ((X - 1) ^ p.1 * (X + 1) ^ p.2) := by
    rw [jacobiSum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h : ((p.1 + p.2 : ℕ) : R[X]) = n + 1 := by rw [mem_antidiagonal.1 hp]; push_cast; ring
    rw [← h]
    simp only [map_mul, map_natCast, Nat.cast_add]
    ring
  rw [hsplit, Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ, jacobiSum, derivative_sum,
    mul_sum, mul_sum, ← sum_add_distrib]
  simp only [Nat.cast_zero, zero_mul, map_zero, zero_add, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have hd := X_sub_one_mul_X_add_one_mul_derivative_pow_mul_pow (R := R) p.1 p.2
  have hl := congrArg C (jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_snd α β p.1 p.2)
  have hr := congrArg C (jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_fst α β p.1 p.2)
  simp only [derivative_C_mul, map_mul, map_add, map_one, map_natCast, Nat.cast_add,
    Nat.cast_one] at hd hl hr ⊢
  linear_combination C (jacobiCoeff (α + 1) (β + 1) p.1 p.2) * hd +
    ((X - 1) ^ p.1 * (X + 1) ^ (p.2 + 1)) * hl + ((X - 1) ^ (p.1 + 1) * (X + 1) ^ p.2) * hr

/-- The raising relation of the Jacobi polynomials:
`(X - 1) (X + 1) (Pₙ^{(α+1,β+1)})' + ((β + 1) (X - 1) + (α + 1) (X + 1)) Pₙ^{(α+1,β+1)} =
2 (n + 1) Pₙ₊₁^{(α,β)}`. Over the reals, multiplied by `-(1 - x)^α (1 + x)^β`, it is the
differentiation formula
`d/dx ((1 - x)^(α+1) (1 + x)^(β+1) Pₙ^{(α+1,β+1)}(x)) =
-2 (n + 1) (1 - x)^α (1 + x)^β Pₙ₊₁^{(α,β)}(x)` (DLMF 18.9.16), the inductive step of the Rodrigues
formula. -/
theorem X_sub_one_mul_X_add_one_mul_derivative_jacobi_add_one (α β : R) (n : ℕ) :
    (X - 1) * (X + 1) * derivative (jacobi (α + 1) (β + 1) n) =
      (2 * (n + 1)) • jacobi α β (n + 1) -
        (C (β + 1) * (X - 1) + C (α + 1) * (X + 1)) * jacobi (α + 1) (β + 1) n := by
  have h2 : (2 * (n + 1)) • ((1 : ℚ) / 2 ^ (n + 1)) • jacobiSum α β (n + 1) =
      ((1 : ℚ) / 2 ^ n) • ((n + 1 : R[X]) * jacobiSum α β (n + 1)) := by
    have e : ((n : R[X]) + 1) * jacobiSum α β (n + 1) =
        ((n + 1 : ℕ) : ℚ) • jacobiSum α β (n + 1) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      push_cast
      ring
    rw [e, smul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    push_cast
    field_simp
    ring
  rw [jacobi_eq_smul_jacobiSum, jacobi_eq_smul_jacobiSum, derivative_smul, h2, mul_smul_comm,
    mul_smul_comm, ← smul_sub]
  congr 1
  linear_combination raising_jacobiSum α β n

/-- The Jacobi differential equation (DLMF Table 18.8.1), valid for arbitrary parameters `α β`
over a commutative ℚ-algebra. -/
theorem one_sub_X_sq_mul_derivative_derivative_jacobi (α β : R) (n : ℕ) :
    (1 - X ^ 2) * derivative (derivative (jacobi α β n)) +
      (C (β - α) - C (α + β + 2) * X) * derivative (jacobi α β n) +
      C (n * (n + α + β + 1)) * jacobi α β n = 0 := by
  rcases n with _ | n
  · simp [jacobi_zero]
  · have h := X_sub_one_mul_X_add_one_mul_derivative_jacobi_add_one α β n
    have hHalf : algebraMap ℚ R[X] (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ R[X]) 2, ← map_mul]
      norm_num
    rw [derivative_jacobi, derivative_smul, derivative_C_mul]
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      map_add, map_one] at h
    simp only [Algebra.smul_def, Nat.cast_add, Nat.cast_one, map_add, map_sub, map_mul,
      map_one, map_ofNat, map_natCast]
    linear_combination
      -(algebraMap ℚ R[X] (1 / 2) * (n + C α + C β + 2)) * h -
        (n + 1) * (n + C α + C β + 2) * jacobi α β (n + 1) * hHalf

/-! ### Uniqueness of the polynomial solutions -/

omit [Algebra ℚ R] in
/-- On a polynomial of natural degree at most `k`, the Jacobi differential operator of index `n`,
`p ↦ (1 - X²) p'' + (β - α - (α + β + 2) X) p' + n (n + α + β + 1) p`, multiplies the coefficient
of `X ^ k` by `(n - k) (n + k + α + β + 1)`. This is the triangularity of the operator in the
monomial basis; its diagonal entries are the differences of the eigenvalues
`n (n + α + β + 1) - k (k + α + β + 1)`. -/
theorem coeff_one_sub_X_sq_mul_derivative_derivative_add_of_natDegree_le (α β : R) (n : ℕ)
    {p : R[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    ((1 - X ^ 2) * derivative (derivative p) + (C (β - α) - C (α + β + 2) * X) * derivative p +
        C (n * (n + α + β + 1)) * p).coeff k =
      ((n : R) - k) * (n + k + α + β + 1) * p.coeff k := by
  have h₁ : p.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₂ : p.coeff (k + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  -- `X² p''` in terms of the Euler operator `p ↦ X p'`, whose action on coefficients is known.
  have hX : X ^ 2 * derivative (derivative p) =
      X * derivative (X * derivative p) - X * derivative p := by
    simp only [derivative_mul, derivative_X, one_mul]
    ring
  have e : (1 - X ^ 2) * derivative (derivative p) + (C (β - α) - C (α + β + 2) * X) *
      derivative p + C (n * (n + α + β + 1)) * p =
      derivative (derivative p) - (X * derivative (X * derivative p) - X * derivative p) +
        C (β - α) * derivative p - C (α + β + 2) * (X * derivative p) +
        C (n * (n + α + β + 1)) * p := by
    rw [← hX]
    ring
  rw [e]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_derivative, coeff_derivative, h₁, h₂,
    zero_mul]
  ring

/-- The recurrence `(i + 2)(i + 1) p_{i+2} = (i(i + 1) − n(n + 1)) pᵢ` for the coefficients of
the Legendre polynomial `Pₙ = Pₙ^{(0,0)}`, from Legendre's equation. -/
theorem coeff_jacobi_zero_zero_add_two (n i : ℕ) :
    ((i : R) + 2) * (i + 1) * (jacobi (0 : R) 0 n).coeff (i + 2) =
      ((i : R) * (i + 1) - n * (n + 1)) * (jacobi (0 : R) 0 n).coeff i := by
  have h := congrArg (·.coeff i) (one_sub_X_sq_mul_derivative_derivative_jacobi (0 : R) 0 n)
  simp only [sub_self, map_zero, zero_add, add_zero, zero_sub, neg_mul, sub_mul, one_mul,
    coeff_add, coeff_sub, coeff_neg, coeff_zero, coeff_C_mul, mul_assoc,
    coeff_X_sq_mul_derivative_derivative, coeff_X_mul_derivative, coeff_derivative_derivative,
    Nat.cast_descFactorial_two] at h
  linear_combination h

variable {K : Type*} [Field K] [CharZero K]

/-- Uniqueness of the polynomial solutions of the Jacobi differential equation: over a field of
characteristic zero, when `(n + α + β + 1)_n ≠ 0`, a polynomial of degree at most `n` solving the
Jacobi equation of index `n` is a scalar multiple of `Pₙ^{(α,β)}`, namely
`(p.coeff n / (Pₙ^{(α,β)}).coeff n) Pₙ^{(α,β)}`.

The hypothesis separates the eigenvalues: `n (n + α + β + 1) - k (k + α + β + 1)` is
`(n - k) (n + k + α + β + 1)`, and for `k < n` the second factor is a factor of
`(n + α + β + 1)_n`. Without it uniqueness fails: at `α = β = -1` and `n = 1` the equation is
`(1 - X²) p'' = 0`, solved by every polynomial of degree at most one, while
`jacobi (-1) (-1) 1 = 0`. -/
theorem eq_C_mul_jacobi_of_ode {α β : K} {n : ℕ}
    (h : (ascPochhammer K n).smeval (n + α + β + 1) ≠ 0) {p : K[X]} (hp : p.natDegree ≤ n)
    (hode : (1 - X ^ 2) * derivative (derivative p) +
        (C (β - α) - C (α + β + 2) * X) * derivative p + C (n * (n + α + β + 1)) * p = 0) :
    p = C (p.coeff n / (jacobi α β n).coeff n) * jacobi α β n := by
  have hJ0 : (jacobi α β n).coeff n ≠ 0 := coeff_jacobi_self_ne_zero h
  -- The difference `q` solves the same equation and has no coefficient of `X ^ n`.
  set c := p.coeff n / (jacobi α β n).coeff n
  rw [← sub_eq_zero]
  set q := p - C c * jacobi α β n with hq
  have hqn : q.natDegree ≤ n := (natDegree_sub_le_of_le hp
    ((natDegree_C_mul_le _ _).trans (natDegree_jacobi_le α β n))).trans (max_self n).le
  have hqc : q.coeff n = 0 := by
    simp only [hq, coeff_sub, coeff_C_mul, c, div_mul_cancel₀ _ hJ0, sub_self]
  have hqode : (1 - X ^ 2) * derivative (derivative q) +
      (C (β - α) - C (α + β + 2) * X) * derivative q + C (n * (n + α + β + 1)) * q = 0 := by
    simp only [hq, derivative_sub, derivative_C_mul]
    linear_combination hode - C c * one_sub_X_sq_mul_derivative_derivative_jacobi α β n
  -- A nonzero `q` would have degree `k < n`, where the operator acts on the leading coefficient
  -- by the nonzero factor `(n - k) (n + k + α + β + 1)`.
  by_contra hq0
  have hk : q.natDegree < n := lt_of_le_of_ne hqn fun h ↦
    leadingCoeff_ne_zero.mpr hq0 (by rw [leadingCoeff, h, hqc])
  have hcoeff := congrArg (fun r : K[X] ↦ r.coeff q.natDegree) hqode
  simp only [coeff_one_sub_X_sq_mul_derivative_derivative_add_of_natDegree_le α β n le_rfl,
    coeff_zero, coeff_natDegree] at hcoeff
  have h₁ : (n : K) - q.natDegree ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.ne')
  -- `n + k + α + β + 1` vanishing would make `-k` a root of `(n + α + β + 1)_n`.
  have h₂ : (n : K) + q.natDegree + α + β + 1 ≠ 0 := fun h₀ ↦ h <| by
    rw [← eval_eq_smeval, ascPochhammer_eval_eq_zero_iff]
    exact ⟨q.natDegree, hk, by linear_combination h₀⟩
  exact mul_ne_zero (mul_ne_zero h₁ h₂) (leadingCoeff_ne_zero.mpr hq0) hcoeff

/-- Uniqueness of the polynomial solutions of the Jacobi differential equation over `ℝ`: for
`-2 < α + β`, a real polynomial of degree at most `n` solving the Jacobi equation of index `n` is
`(p.coeff n / (Pₙ^{(α,β)}).coeff n) Pₙ^{(α,β)}`. -/
theorem eq_C_mul_jacobi_of_ode_real {α β : ℝ} (hαβ : -2 < α + β) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n)
    (hode : (1 - X ^ 2) * derivative (derivative p) +
        (C (β - α) - C (α + β + 2) * X) * derivative p + C (n * (n + α + β + 1)) * p = 0) :
    p = C (p.coeff n / (jacobi α β n).coeff n) * jacobi α β n :=
  eq_C_mul_jacobi_of_ode (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add hαβ n) hp hode

/-! ### Iterated derivatives of the Legendre polynomials -/

/-- The iterated derivative of the Legendre polynomial: for `n ≤ l`,
`P_l^{(n)} = ((l + n)! / (2ⁿ l!)) P_{l-n}^{(n,n)}`. -/
theorem iterate_derivative_jacobi_zero_zero {l n : ℕ} (hn : n ≤ l) :
    derivative^[n] (jacobi (0 : K) 0 l) =
      C (((l + n)! : K) / (2 ^ n * l !)) * jacobi (n : K) n (l - n) := by
  have hpoch : (ascPochhammer K n).smeval ((l : K) + 1) = ((l + n)! : K) / l ! := by
    rw [← eval_eq_smeval, eq_div_iff (Nat.cast_ne_zero.2 l.factorial_ne_zero)]
    simpa [mul_comm] using factorial_mul_ascPochhammer K l n
  have hconst : (↑((1 : ℚ) / 2 ^ n) : K) * (((l + n)! : K) / l !) =
      ((l + n)! : K) / (2 ^ n * l !) := by
    push_cast
    ring
  rw [iterate_derivative_jacobi (0 : K) 0 hn]
  simp only [add_zero, zero_add, hpoch, ← Rat.cast_smul_eq_qsmul K, smul_eq_C_mul,
    ← mul_assoc, ← map_mul, hconst]

end Polynomial
