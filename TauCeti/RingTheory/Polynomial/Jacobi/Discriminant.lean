/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# The discriminant of the Jacobi polynomials

This file computes the discriminant of the Jacobi polynomial `Pₙ^{(α,β)} = Polynomial.jacobi α β n`:

`discr Pₙ^{(α,β)} = 2^{-n(n-1)} ∏_{ν=1}^{n} ν^{ν-2n+2} (ν+α)^{ν-1} (ν+β)^{ν-1} (n+ν+α+β)^{n-ν}`.

* `Polynomial.discr_jacobi`: the formula over a field of characteristic zero, for parameters with
  `(n + α + β + 1)ₙ ≠ 0`, which means that `Pₙ^{(α,β)}` has degree `n`.
* `Polynomial.discr_jacobi_real`: the case of real parameters with `-2 < α + β`.

The proof is by induction on `n`: the derivative formula and the raising relation express the
discriminant of `Pₙ₊₁^{(α,β)}` through that of `Pₙ^{(α+1,β+1)}` and its values at `±1`.

## References

* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, §6.71, (6.71.5).
-/

open Finset
open scoped Nat

namespace Polynomial

/-- If the degree hypothesis holds for `Pₙ₊₁^{(α,β)}`, then it holds for `Pₙ^{(α+1,β+1)}`. -/
private theorem ascPochhammer_smeval_ne_zero_of_succ {R : Type*} [CommRing R] {α β : R} {n : ℕ}
    (h : (ascPochhammer R (n + 1)).smeval ((n + 1 : ℕ) + α + β + 1) ≠ 0) :
    (ascPochhammer R n).smeval (n + (α + 1) + (β + 1) + 1) ≠ 0 := by
  rw [← eval_eq_smeval, TauCeti.ascPochhammer_succ_eval_left, eval_eq_smeval] at h
  convert right_ne_zero_of_mul h using 2
  push_cast; ring

variable {K : Type*} [Field K] [CharZero K]

/-- The recursion for the discriminant of the Jacobi polynomials, from index `n` and parameters
`(α + 1, β + 1)` to index `n + 1` and parameters `(α, β)`, if `Pₙ₊₁^{(α,β)}` has degree `n + 1`. -/
private theorem discr_jacobi_succ {α β : K} {n : ℕ}
    (h : (ascPochhammer K (n + 1)).smeval ((n + 1 : ℕ) + α + β + 1) ≠ 0) :
    2 ^ (2 * n) * (n + 1) ^ n * (jacobi α β (n + 1)).discr =
      (n + 1) * (n + α + β + 2) ^ n * ((ascPochhammer K n).smeval (α + 2) *
        (ascPochhammer K n).smeval (β + 2) / n ! ^ 2) * (jacobi (α + 1) (β + 1) n).discr := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [discr_of_degree_eq_one (degree_jacobi α β 1 h), ← C_1, -map_one]
  have hev : (jacobi (α + 1) (β + 1) n).eval 1 * (jacobi (α + 1) (β + 1) n).eval (-1) = (-1) ^ n *
      ((ascPochhammer K n).smeval (α + 2) * (ascPochhammer K n).smeval (β + 2) / n ! ^ 2) := by
    simp only [eval_one_jacobi, eval_neg_one_jacobi, add_assoc, one_add_one_eq_two, Rat.smul_def]
    push_cast; ring
  have hder : C 2 * derivative (jacobi α β (n + 1)) =
      C (n + α + β + 2) * jacobi (α + 1) (β + 1) n := by
    rw [derivative_jacobi, Algebra.smul_def, ← mul_assoc, algebraMap_apply, ← C_mul]; simp
  have hr := X_sub_one_mul_X_add_one_mul_derivative_jacobi_add_one α β n
  have hg := natDegree_jacobi α β (n + 1) h
  have hf := natDegree_jacobi (α + 1) (β + 1) n (ascPochhammer_smeval_ne_zero_of_succ h)
  have hlg := coeff_jacobi_self_ne_zero h
  generalize jacobi α β (n + 1) = g, jacobi (α + 1) (β + 1) n = f at *
  -- The leading coefficients, and the resultants of `f` and `g` with their derivatives.
  have hlc := congrArg (fun p ↦ p.coeff n) hder
  simp only [coeff_C_mul, coeff_derivative] at hlc
  have hB := resultant_deriv (natDegree_pos_iff_degree_pos.1 (by omega : 0 < f.natDegree))
  have hG := resultant_deriv (natDegree_pos_iff_degree_pos.1 (by omega : 0 < g.natDegree))
  have hA := resultant_C_mul_right g (derivative g) (n + 1) n 2
  rw [hf, leadingCoeff, hf] at hB
  rw [hg, Nat.triangle_succ, Nat.add_sub_cancel, leadingCoeff, hg, pow_add] at hG
  rw [hder, resultant_C_mul_right, hG] at hA
  -- The raising relation computes the resultant of `g` and `f`.
  rw [eq_sub_iff_add_eq, nsmul_eq_mul, ← C_eq_natCast, mul_comm _ f, ← C_1] at hr
  have hR := resultant_C_mul_left g f (n + 1) n ((2 * (n + 1) : ℕ) : K)
  rw [← hr, resultant_add_mul_left _ _ _ _ _ (by rw [add_comm]; gcongr; compute_degree) hf.le,
    show n + 1 = 1 + 1 + (n - 1) by omega, resultant_mul_left_of_natDegree_le (by compute_degree)
      (hf ▸ natDegree_derivative_le f) hf.le,
    resultant_mul_left_of_natDegree_le (natDegree_X_sub_C_le _) (natDegree_X_add_C _).le hf.le,
    resultant_X_sub_C_left _ _ _ hf.le, resultant_X_add_C_left _ _ _ hf.le, resultant_comm, hB,
    mul_comm (n - 1), (Nat.even_mul_pred_self n).neg_one_pow, one_mul, hev,
    show 1 + 1 + (n - 1) = n + 1 by omega] at hR
  push_cast [mul_pow] at hR
  refine mul_left_cancel₀ (a := (-1) ^ (n * (n - 1) / 2) * (-1) ^ n * g.coeff (n + 1) * 2)
    (by simp [hlg]) ?_
  linear_combination -(2 ^ n * (n + 1) ^ n) * hA - (n + α + β + 2) ^ (n + 1) * hR -
    (n + α + β + 2) ^ n * (-1) ^ (n * (n - 1) / 2) * (-1) ^ n * f.discr *
      ((ascPochhammer K n).smeval (α + 2) * (ascPochhammer K n).smeval (β + 2) / n ! ^ 2) * hlc

/-- **The discriminant of the Jacobi polynomials**, over a field of characteristic zero: if
`(n + α + β + 1)ₙ ≠ 0`, that is, if `Pₙ^{(α,β)}` has degree `n`, then `discr Pₙ^{(α,β)}` is
`2^{-n(n-1)} ∏_{ν=1}^{n} ν^{ν-2n+2} (ν+α)^{ν-1} (ν+β)^{ν-1} (n+ν+α+β)^{n-ν}`. -/
public theorem discr_jacobi {α β : K} {n : ℕ}
    (h : (ascPochhammer K n).smeval (n + α + β + 1) ≠ 0) :
    (jacobi α β n).discr = (2 : K) ^ (-(n * (n - 1) : ℤ)) *
      ∏ ν ∈ Icc 1 n, ((ν : K) ^ ((ν : ℤ) - 2 * n + 2) * (ν + α) ^ (ν - 1) *
        (ν + β) ^ (ν - 1) * (n + ν + α + β) ^ (n - ν)) := by
  induction n generalizing α β with
  | zero => simp [← C_1, -map_one]
  | succ n ih =>
    have hn : (n + 1 : K) ≠ 0 := n.cast_add_one_ne_zero
    -- The powers of `ν`, with the factor `ν = n + 1` split off.
    have hν : (n + 1 : K) ^ n * ∏ i ∈ range (n + 1), (i + 1 : K) ^ (i + 1 - 2 * (n + 1) + 2 : ℤ) =
        (n + 1) * ((∏ i ∈ range n, (i + 1 : K) ^ (i + 1 - 2 * n + 2 : ℤ)) / n ! ^ 2) := by
      rw [prod_range_succ, mul_left_comm, mul_comm, ← prod_range_add_one_eq_factorial,
        Nat.cast_prod, ← prod_pow, ← prod_div_distrib, ← zpow_natCast, ← zpow_add₀ hn]
      congr 1
      · convert zpow_one _ using 2; ring
      · refine prod_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_add_one, ← zpow_natCast, ← zpow_sub₀ i.cast_add_one_ne_zero]; ring_nf
    -- The other powers, with the factor `ν = 1` split off.
    have hs : ∏ i ∈ range (n + 1), ((i + 1 + α) ^ i * (i + 1 + β) ^ i *
        (n + 1 + (i + 1) + α + β) ^ (n - i)) = (n + α + β + 2) ^ n *
          ((ascPochhammer K n).smeval (α + 2) * (ascPochhammer K n).smeval (β + 2) *
            ∏ i ∈ range n, ((i + 1 + (α + 1)) ^ i * (i + 1 + (β + 1)) ^ i *
              (n + (i + 1) + (α + 1) + (β + 1)) ^ (n - (i + 1)))) := by
      rw [prod_range_succ', mul_comm, Nat.sub_zero]
      simp only [← eval_eq_smeval, TauCeti.ascPochhammer_eval_eq_prod_range, ← prod_mul_distrib]
      congr 1
      · push_cast; ring
      · exact prod_congr rfl fun i _ ↦ by push_cast; ring
    have h2 : (2 : K) ^ (-(n * (n - 1) : ℤ)) =
        2 ^ (2 * n) * 2 ^ (-((n + 1) * (n + 1 - 1) : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; push_cast; ring_nf
    refine mul_left_cancel₀ (a := 2 ^ (2 * n) * (n + 1 : K) ^ n) (by simp [hn]) ?_
    rw [discr_jacobi_succ h, ih (ascPochhammer_smeval_ne_zero_of_succ h), h2]
    simp only [prod_Icc_one_eq_prod_range, Nat.add_sub_cancel, Nat.add_sub_add_right, Nat.cast_add,
      Nat.cast_one, mul_assoc ((_ : K) ^ (_ : ℤ)),
      prod_mul_distrib (f := fun i : ℕ ↦ (i + 1 : K) ^ (_ : ℤ))]
    grind

/-- **The discriminant of the Jacobi polynomials over `ℝ`**: for `-2 < α + β`, in particular for
`-1 < α` and `-1 < β`, the formula of `Polynomial.discr_jacobi` holds for every `n`. -/
public theorem discr_jacobi_real {α β : ℝ} (h : -2 < α + β) (n : ℕ) :
    (jacobi α β n).discr = (2 : ℝ) ^ (-(n * (n - 1) : ℤ)) *
      ∏ ν ∈ Icc 1 n, ((ν : ℝ) ^ ((ν : ℤ) - 2 * n + 2) * (ν + α) ^ (ν - 1) *
        (ν + β) ^ (ν - 1) * (n + ν + α + β) ^ (n - ν)) :=
  discr_jacobi (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add h n)

end Polynomial
