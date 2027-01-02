/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Data.Nat.Factorial.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Derivative and recurrences of the generalized Laguerre polynomials

For the generalized Laguerre polynomials `Lₙ^{(α)} = Polynomial.laguerre α n` over a commutative
`ℚ`-algebra this file proves the classical identities that relate neighbouring indices and
parameters:

* `Polynomial.derivative_laguerre`: `(Lₙ₊₁^{(α)})' = -Lₙ^{(α+1)}` (DLMF 18.9.23), the identity
  that moves the parameter;
* `Polynomial.laguerre_add_one_sub`: `Lₙ₊₁^{(α)} = Lₙ₊₁^{(α+1)} - Lₙ^{(α+1)}` (DLMF 18.9.13);
* `Polynomial.sum_range_succ_laguerre`: `∑_{k ≤ n} Lₖ^{(α)} = Lₙ^{(α+1)}` (DLMF 18.18.37);
* `Polynomial.X_mul_laguerre_add_one`:
  `X Lₙ^{(α+1)} = (n + α + 1) Lₙ^{(α)} - (n + 1) Lₙ₊₁^{(α)}` (DLMF 18.9.14);
* `Polynomial.laguerre_succ_succ`, the three-term recurrence (DLMF 18.9.1 with Table 18.9.1)
  `(n + 2) Lₙ₊₂^{(α)} = (2n + α + 3 - X) Lₙ₊₁^{(α)} - (n + α + 1) Lₙ^{(α)}`;
* `Polynomial.X_mul_derivative_laguerre_add_one`, the raising relation
  `X (Lₙ^{(α+1)})' = (n + 1) Lₙ₊₁^{(α)} - (α + 1 - X) Lₙ^{(α+1)}`, the inductive step of
  the Rodrigues formula;
* `Polynomial.X_mul_derivative_derivative_laguerre` is the Laguerre differential equation, valid
  for arbitrary parameter `α`.
* `Polynomial.coeff_X_mul_derivative_derivative_add_of_natDegree_le`: the Laguerre differential
  operator is triangular in the monomial basis.
* `Polynomial.eq_natCast_natDegree_of_laguerre_ode` identifies the spectral parameter of a nonzero
  polynomial solution with its degree.
* `Polynomial.eq_C_mul_laguerre_of_ode`: over a field of characteristic zero, every polynomial
  solution of degree at most `n` of the Laguerre equation of index `n` is a multiple of
  `Lₙ^{(α)}`, for every value of the parameter.

Every identity involving the index `n - 1` is stated at successor indices, since the
`n`-indexed forms are false at `n = 0` under truncated
subtraction (for instance `(L₀^{(α)})' = 0`, while `-L₀^{(α+1)} = -1`).

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov>, Chapter 18:
  18.9.1 with Table 18.9.1, 18.9.13, 18.9.14, 18.9.23 and 18.18.37.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The derivative of a Laguerre polynomial raises the parameter and lowers the index:
`(Lₙ₊₁^{(α)})' = -Lₙ^{(α+1)}` (DLMF 18.9.23). It is stated at index `n + 1` because the
`n`-indexed form fails at `n = 0`. -/
@[simp]
theorem derivative_laguerre (α : R) (n : ℕ) :
    derivative (laguerre α (n + 1)) = -laguerre (α + 1) n := by
  ext k
  rw [coeff_derivative, coeff_neg]
  rcases le_or_gt k n with hk | hk
  · rw [coeff_laguerre_of_le_eq_algebraMap_mul_eval α (by omega : k + 1 ≤ n + 1),
      coeff_laguerre_of_le_eq_algebraMap_mul_eval _ hk, Nat.add_sub_add_right,
      Nat.one_div_factorial_mul_factorial_succ_right (n - k) k]
    simp only [map_mul, map_add, map_natCast, map_one]
    have hα : α + ((k + 1 : ℕ) : R) + 1 = α + 1 + k + 1 := by push_cast; ring
    rw [hα]
    ring
  · simp [coeff_laguerre_of_lt _ (by omega : n + 1 < k + 1), coeff_laguerre_of_lt _ hk]

/-- The contiguous relation in the parameter: `Lₙ₊₁^{(α)} = Lₙ₊₁^{(α+1)} - Lₙ^{(α+1)}`
(DLMF 18.9.13). -/
theorem laguerre_add_one_sub (α : R) (n : ℕ) :
    laguerre α (n + 1) = laguerre (α + 1) (n + 1) - laguerre (α + 1) n := by
  ext k
  rw [coeff_sub]
  rcases lt_trichotomy k (n + 1) with hk | rfl | hk
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
    rw [coeff_laguerre_of_le_eq_algebraMap_mul_eval α hk.le,
      coeff_laguerre_of_le_eq_algebraMap_mul_eval _ hk.le,
      coeff_laguerre_of_le_eq_algebraMap_mul_eval _ (Nat.le_add_left k m),
      (by omega : m + k + 1 - k = m + 1), Nat.add_sub_cancel,
      Nat.one_div_factorial_mul_factorial_succ_left m k]
    simp only [map_mul, map_add, map_natCast, map_one]
    -- `(a)ₘ₊₁ = a (a + 1)ₘ` and `(a + 1)ₘ₊₁ = (a + 1)ₘ (a + 1 + m)` for `a = α + k + 1`
    have e : (ascPochhammer R (m + 1)).eval (α + k + 1) =
        (α + k + 1) * (ascPochhammer R m).eval (α + 1 + k + 1) := by
      rw [ascPochhammer_succ_left]
      simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one]
      rw [show α + k + 1 + 1 = α + 1 + k + 1 by ring]
    rw [e, ascPochhammer_succ_eval]
    ring
  · simp
  · simp [coeff_laguerre_of_lt _ hk, coeff_laguerre_of_lt _ (by omega : n < k)]

/-- The sum formula in the degree: `∑_{k ≤ n} Lₖ^{(α)} = Lₙ^{(α+1)}` (DLMF 18.18.37). -/
theorem sum_range_succ_laguerre (α : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), laguerre α k = laguerre (α + 1) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, laguerre_add_one_sub, add_sub_cancel]

/-- Multiplication by `X` lowers the parameter:
`X Lₙ^{(α+1)} = (n + α + 1) Lₙ^{(α)} - (n + 1) Lₙ₊₁^{(α)}` (DLMF 18.9.14). -/
theorem X_mul_laguerre_add_one (α : R) (n : ℕ) :
    X * laguerre (α + 1) n = C (n + α + 1) * laguerre α n - (n + 1) • laguerre α (n + 1) := by
  ext k
  rw [coeff_sub, coeff_C_mul, nsmul_eq_mul, ← C_eq_natCast, coeff_C_mul]
  rcases k with _ | j
  · rw [coeff_X_mul_zero, coeff_laguerre_of_le_eq_algebraMap_mul_eval α (Nat.zero_le n),
      coeff_laguerre_of_le_eq_algebraMap_mul_eval α (Nat.zero_le (n + 1)), Nat.sub_zero,
      Nat.sub_zero, ascPochhammer_succ_eval, Nat.one_div_factorial_mul_factorial_succ_left n 0]
    push_cast
    ring
  rw [coeff_X_mul]
  rcases lt_trichotomy j n with hj | rfl | hj
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + (j + 1) := ⟨n - (j + 1), by omega⟩
    rw [coeff_laguerre_of_le_eq_algebraMap_mul_eval _ hj.le,
      coeff_laguerre_of_le_eq_algebraMap_mul_eval α hj,
      coeff_laguerre_of_le_eq_algebraMap_mul_eval α (by omega : j + 1 ≤ m + (j + 1) + 1),
      (by omega : m + (j + 1) - j = m + 1), (by omega : m + (j + 1) + 1 - (j + 1) = m + 1),
      Nat.add_sub_cancel, Nat.one_div_factorial_mul_factorial_succ_right (m + 1) j,
      Nat.one_div_factorial_mul_factorial_succ_left m (j + 1)]
    simp only [map_mul, map_add, map_natCast, map_one]
    have ha : α + 1 + j + 1 = α + ((j + 1 : ℕ) : R) + 1 := by push_cast; ring
    rw [ha, ascPochhammer_succ_eval]
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    ring
  · have hq : ((-1 : ℚ) ^ j / j.factorial) = -((j + 1) * ((-1) ^ (j + 1) / (j + 1).factorial)) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    rw [coeff_laguerre_self, coeff_laguerre_of_lt α (Nat.lt_succ_self j), coeff_laguerre_self, hq]
    simp only [map_neg, map_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    ring
  · simp [coeff_laguerre_of_lt _ hj, coeff_laguerre_of_lt _ (by omega : n < j + 1),
      coeff_laguerre_of_lt _ (by omega : n + 1 < j + 1)]

/-- The three-term recurrence of the generalized Laguerre polynomials (DLMF 18.9.1 with
Table 18.9.1), at shifted indices:
`(n + 2) Lₙ₊₂^{(α)} = (2n + α + 3 - X) Lₙ₊₁^{(α)} - (n + α + 1) Lₙ^{(α)}`. -/
theorem laguerre_succ_succ (α : R) (n : ℕ) :
    (n + 2) • laguerre α (n + 2) =
      (C (2 * n + α + 3) - X) * laguerre α (n + 1) - C (n + α + 1) * laguerre α n := by
  have h₁ := X_mul_laguerre_add_one α (n + 1)
  have h₂ := X_mul_laguerre_add_one α n
  have h₃ := laguerre_add_one_sub α n
  rw [show n + 1 + 1 = n + 2 by ring] at h₁
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_mul,
    map_natCast, map_one, map_ofNat] at h₁ h₂ ⊢
  linear_combination h₁ + X * h₃ - h₂

/-- The raising relation: `X (Lₙ^{(α+1)})' = (n + 1) Lₙ₊₁^{(α)} - (α + 1 - X) Lₙ^{(α+1)}`. It
expresses `Lₙ₊₁^{(α)}` through `Lₙ^{(α+1)}` and its derivative, and is the inductive step of the
Rodrigues formula. It follows from DLMF 18.9.13, 18.9.14 and 18.9.23. -/
theorem X_mul_derivative_laguerre_add_one (α : R) (n : ℕ) :
    X * derivative (laguerre (α + 1) n) =
      (n + 1) • laguerre α (n + 1) - (C (α + 1) - X) * laguerre (α + 1) n := by
  rcases n with _ | m
  · simp [laguerre_zero, laguerre_one]
  · have h₁ := X_mul_laguerre_add_one α (m + 1)
    have h₂ := X_mul_laguerre_add_one (α + 1) m
    have h₃ := laguerre_add_one_sub α m
    rw [derivative_laguerre]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one] at h₁ h₂ ⊢
    linear_combination -h₁ - h₂ - (C α + m + 2) * h₃

/-- The Laguerre differential equation (DLMF Table 18.8.1), valid for arbitrary parameter `α`. -/
theorem X_mul_derivative_derivative_laguerre (α : R) (n : ℕ) :
    X * derivative (derivative (laguerre α n)) +
      (C (α + 1) - X) * derivative (laguerre α n) + C (n : R) * laguerre α n = 0 := by
  rcases n with _ | n
  · simp [laguerre_zero]
  · have h := X_mul_derivative_laguerre_add_one α n
    rw [derivative_laguerre, derivative_neg]
    simp only [nsmul_eq_mul, map_natCast] at h ⊢
    linear_combination -h

/-! ### Uniqueness of the polynomial solutions -/

/-- On a polynomial of natural degree at most `k`, the Laguerre differential operator of index `n`,
`p ↦ X p'' + (α + 1 - X) p' + n p`, multiplies the coefficient of `X ^ k` by `n - k`. This is the
triangularity of the operator in the monomial basis; its diagonal entries are the differences
`n - k` of the eigenvalues. -/
theorem coeff_X_mul_derivative_derivative_add_of_natDegree_le {S : Type*} [CommRing S] (α : S)
    (n : ℕ) {p : S[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    (X * derivative (derivative p) + (C (α + 1) - X) * derivative p + C (n : S) * p).coeff k =
      ((n : S) - k) * p.coeff k := by
  have h : p.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [sub_mul, coeff_add, coeff_sub, coeff_X_mul_derivative, coeff_C_mul,
    coeff_derivative, h, zero_mul, mul_zero, zero_add]
  ring

variable {K : Type*} [Field K] [CharZero K]

/-- **Uniqueness of the polynomial solutions of the Laguerre differential equation**: over a field
of characteristic zero, a polynomial of degree at most `n` solving the Laguerre equation of index
`n` is `(p.coeff n / (Lₙ^{(α)}).coeff n) Lₙ^{(α)}`. No hypothesis on the parameter is needed,
because the eigenvalues `k` of the operator are distinct. -/
theorem eq_C_mul_laguerre_of_ode {α : K} {n : ℕ} {p : K[X]} (hp : p.natDegree ≤ n)
    (hode : X * derivative (derivative p) + (C (α + 1) - X) * derivative p + C (n : K) * p = 0) :
    p = C (p.coeff n / (laguerre α n).coeff n) * laguerre α n := by
  have hL0 : (laguerre α n).coeff n ≠ 0 := coeff_laguerre_self_ne_zero α n
  -- The difference `q` solves the same equation and has no coefficient of `X ^ n`.
  set c := p.coeff n / (laguerre α n).coeff n
  rw [← sub_eq_zero]
  set q := p - C c * laguerre α n with hq
  have hqn : q.natDegree ≤ n := (natDegree_sub_le_of_le hp
    ((natDegree_C_mul_le _ _).trans (natDegree_laguerre_le α n))).trans (max_self n).le
  have hqc : q.coeff n = 0 := by
    simp only [hq, coeff_sub, coeff_C_mul, c, div_mul_cancel₀ _ hL0, sub_self]
  have hqode : X * derivative (derivative q) + (C (α + 1) - X) * derivative q +
      C (n : K) * q = 0 := by
    simp only [hq, derivative_sub, derivative_C_mul]
    linear_combination hode - C c * X_mul_derivative_derivative_laguerre α n
  -- A nonzero `q` would have degree `k < n`, where the operator acts on the leading coefficient
  -- by the nonzero factor `n - k`.
  by_contra hq0
  have hk : q.natDegree < n := lt_of_le_of_ne hqn fun h ↦
    leadingCoeff_ne_zero.mpr hq0 (by rw [leadingCoeff, h, hqc])
  have hcoeff := congrArg (fun r : K[X] ↦ r.coeff q.natDegree) hqode
  simp only [coeff_X_mul_derivative_derivative_add_of_natDegree_le α n le_rfl, coeff_zero,
    coeff_natDegree] at hcoeff
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hk.ne'))
    (leadingCoeff_ne_zero.mpr hq0) hcoeff

/-- The spectral parameter of a nonzero polynomial solution of the Laguerre differential equation
is its degree. -/
theorem eq_natCast_natDegree_of_laguerre_ode {S : Type*} [CommRing S] [NoZeroDivisors S]
    (p : S[X]) {α μ : S} (hp : p ≠ 0)
    (hode : X * derivative (derivative p) + (C (α + 1) - X) * derivative p + C μ * p = 0) :
    μ = p.natDegree := by
  let L : S[X] := X * derivative (derivative p) + (C (α + 1) - X) * derivative p +
    C (p.natDegree : S) * p
  have hparam : (p.natDegree : S) + (μ - p.natDegree) = μ := by ring
  have hsum : L + C (μ - p.natDegree) * p = 0 := by
    dsimp only [L]
    rw [add_assoc, ← add_mul, ← map_add, hparam, hode]
  have hL : L.coeff p.natDegree = 0 := by
    simp only [L, coeff_X_mul_derivative_derivative_add_of_natDegree_le α p.natDegree le_rfl,
      sub_self, zero_mul]
  have hc := congrArg (fun q : S[X] => q.coeff p.natDegree) hsum
  simp only [coeff_add, coeff_C_mul, hL, zero_add, coeff_zero] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (leadingCoeff_ne_zero.mpr hp))

end Polynomial
