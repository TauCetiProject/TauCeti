/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Lagrange.Solution
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The tree function

Over a commutative `ℚ`-algebra `A`, the tree function is the power series
`T = ∑_{n ≥ 1} nⁿ⁻¹ Xⁿ / n!`, the exponential generating function of rooted labelled trees. It
is the unique solution of `T = X e^T`, so it is the solution `PowerSeries.lagrangeSolution` of
`f = X φ(f)` for `φ = exp`, and Lagrange inversion computes the coefficients of its powers and
of the series `e^(aT)`.

## Main definitions

* `PowerSeries.treeFunction A`: the series `∑_{n ≥ 1} nⁿ⁻¹ Xⁿ / n!` over `A`.

## Main results

* `PowerSeries.lagrangeSolution_exp`: the solution of `f = X e^f` is the tree function.
* `PowerSeries.treeFunction_eq`, `PowerSeries.eq_treeFunction`: `T = X e^T`, and `T` is its only
  solution.
* `PowerSeries.natCast_mul_coeff_treeFunction_pow`: `n [Xⁿ] Tᵏ = k nⁿ⁻ᵏ / (n - k)!` for `k ≤ n`.
* `PowerSeries.coeff_rescale_exp_subst_treeFunction`: `[Xⁿ] e^(aT) = a (a + n)ⁿ⁻¹ / n!` for
  `n ≥ 1` and every `a ∈ A`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  Proposition 5.3.1 and Example 5.4.4.
* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley,
  1994, (5.60), for the series `e^(aT)`.
-/

public section

namespace PowerSeries

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The tree function `T = ∑_{n ≥ 1} nⁿ⁻¹ Xⁿ / n!`, the exponential generating function of rooted
labelled trees. -/
def treeFunction : A⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else algebraMap ℚ A ((n : ℚ) ^ (n - 1) / n.factorial)

variable {A}

/-- The coefficient of `Xⁿ` in the tree function is `nⁿ⁻¹ / n!` for `n ≥ 1`, and `0` for
`n = 0`. -/
@[simp]
theorem coeff_treeFunction (n : ℕ) :
    coeff n (treeFunction A) =
      if n = 0 then 0 else algebraMap ℚ A ((n : ℚ) ^ (n - 1) / n.factorial) :=
  coeff_mk _ _

@[simp]
theorem constantCoeff_treeFunction : constantCoeff (treeFunction A) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_treeFunction, ite_eq_left rfl]

/-- The tree function has constant coefficient `0`, so it can be substituted into any power
series. -/
@[simp]
theorem HasSubst.treeFunction : HasSubst (treeFunction A) :=
  .of_constantCoeff_zero' constantCoeff_treeFunction

/-- Over a `ℚ`-algebra, dividing an identity by `n ≥ 1` turns the factor `1 / (n - 1)!` into
`1 / n!`. -/
private theorem eq_mul_algebraMap_one_div_factorial {x y : A} {n : ℕ} (hn : 1 ≤ n)
    (h : (n : A) * x = y * algebraMap ℚ A (1 / (n - 1).factorial)) :
    x = y * algebraMap ℚ A (1 / n.factorial) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
  calc x = algebraMap ℚ A ((m + 1 : ℕ) : ℚ)⁻¹ * ((m + 1 : ℕ) * x) := by
        rw [← mul_assoc, ← map_natCast (algebraMap ℚ A), ← map_mul, inv_mul_cancel₀ hm, map_one,
          one_mul]
    _ = y * algebraMap ℚ A (1 / (m + 1).factorial) := by
        rw [h, Nat.add_sub_cancel, mul_left_comm, ← map_mul, Nat.factorial_succ]
        congr 2
        push_cast
        field_simp

variable (A) in
/-- The solution of `f = X e^f` is the tree function. -/
@[simp]
theorem lagrangeSolution_exp : lagrangeSolution (exp A) = treeFunction A := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := natCast_mul_coeff_lagrangeSolution_pow (exp A) (k := 1) hn
  rw [pow_one, Nat.cast_one, one_mul, exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp] at h
  rw [eq_mul_algebraMap_one_div_factorial hn h, coeff_treeFunction, ite_eq_right hn.ne']
  simp only [div_eq_mul_inv, one_mul, map_mul, map_pow, map_natCast]

variable (A) in
/-- **The tree function** (Stanley EC2, Proposition 5.3.1): `T = X e^T`. -/
theorem treeFunction_eq : treeFunction A = X * (exp A).subst (treeFunction A) := by
  rw [← lagrangeSolution_exp]
  exact lagrangeSolution_eq _

/-- The tree function is the only solution of `f = X e^f`. -/
theorem eq_treeFunction {f : A⟦X⟧} (h : f = X * (exp A).subst f) : f = treeFunction A := by
  rw [← lagrangeSolution_exp]
  exact eq_lagrangeSolution h

/-- **The powers of the tree function** (Stanley EC2, Example 5.4.4, (5.66)): for `k ≤ n`,
`n [Xⁿ] Tᵏ = k nⁿ⁻ᵏ / (n - k)!`. -/
theorem natCast_mul_coeff_treeFunction_pow {k n : ℕ} (hkn : k ≤ n) :
    (n : A) * coeff n (treeFunction A ^ k) =
      algebraMap ℚ A ((k : ℚ) * (n : ℚ) ^ (n - k) / (n - k).factorial) := by
  rw [← lagrangeSolution_exp, natCast_mul_coeff_lagrangeSolution_pow _ hkn,
    exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp]
  simp only [div_eq_mul_inv, one_mul, map_mul, map_pow, map_natCast, mul_assoc]

/-- The series `e^(aT)` (Graham–Knuth–Patashnik, (5.60), at `t = 1`): for `n ≥ 1` and every
`a ∈ A`, `[Xⁿ] e^(aT) = a (a + n)ⁿ⁻¹ / n!`. Here `e^(aX)` is `rescale a (exp A)`. -/
theorem coeff_rescale_exp_subst_treeFunction (a : A) {n : ℕ} (hn : 1 ≤ n) :
    coeff n ((rescale a (exp A)).subst (treeFunction A)) =
      a * (a + n) ^ (n - 1) * algebraMap ℚ A (1 / n.factorial) := by
  refine eq_mul_algebraMap_one_div_factorial hn ?_
  rw [← lagrangeSolution_exp, natCast_mul_coeff_subst_lagrangeSolution _ _ hn, derivative_rescale,
    derivative_exp, exp_pow_eq_rescale_exp, mul_assoc, exp_mul_exp_eq_exp_add, coeff_C_mul,
    coeff_rescale, coeff_exp, mul_assoc]

end PowerSeries
