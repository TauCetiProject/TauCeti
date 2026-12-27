/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Exp.Basic
public import TauCeti.Algebra.Polynomial.Eval.AlgebraMap
public import TauCeti.RingTheory.Polynomial.Nilpotent

/-!
# Polynomial exponential paths of nilpotent elements

Let `x` be a nilpotent element of a ring with a rational module structure.
The ring may be noncommutative. The indeterminate commutes with the coefficients,
so `C x * X` is nilpotent. Its exponential is a finite sum with coefficients
`x ^ i / i!`. Rescaling the parameter thus gives a polynomial identity, and
evaluation at a central scalar `t` recovers the exponential of `t • x`.

Nilpotence matters even for evaluation at zero. For the unit element of the
rationals the polynomial exponential is zero, whereas the exponential of the
zero generator is one.
-/

public section

open Polynomial TauCeti

variable {R : Type*} [Ring R] [Module ℚ R]

namespace Polynomial

/-- The polynomial path given by the finite exponential of a nilpotent generator. -/
noncomputable def expPath (x : R) : R[X] := IsNilpotent.exp (C x * X)

theorem expPath_def (x : R) : expPath x = IsNilpotent.exp (C x * X) := (rfl)

@[simp] theorem expPath_zero : expPath (0 : R) = 1 := by
  simp [expPath_def]

end Polynomial

namespace IsNilpotent

variable {x : R}

/-- The path of the negative of a nilpotent generator is a right inverse of its path. -/
theorem expPath_mul_expPath_neg_self (hx : IsNilpotent x) : expPath x * expPath (-x) = 1 := by
  simpa only [expPath_def, map_neg, neg_mul] using hx.C_mul_X.exp_mul_exp_neg_self

/-- The path of the negative of a nilpotent generator is also a left inverse. -/
theorem expPath_neg_mul_expPath_self (hx : IsNilpotent x) : expPath (-x) * expPath x = 1 := by
  simpa only [expPath_def, map_neg, neg_mul] using hx.C_mul_X.exp_neg_mul_exp_self

/-- The coefficient of order `i` is the divided power in the rational algebra.
The algebra structure supplies the scalar map in `Associative.dividedPower`. -/
@[simp] theorem coeff_expPath {S : Type*} [Ring S] [Algebra ℚ S] {y : S}
    (hy : IsNilpotent y) (i : ℕ) :
    (expPath y).coeff i = Associative.dividedPower i y := by
  obtain ⟨d, hd⟩ := hy.C_mul_X
  have he : (C y * X) ^ (d + i + 1) = 0 := pow_eq_zero_of_le (by omega) hd
  rw [expPath_def, exp_eq_sum he, Associative.dividedPower_def]
  simp_rw [C_mul_X_eq_monomial, monomial_pow, one_mul, smul_monomial]
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · exact coeff_monomial_same _ _
  · exact fun _ _ hj ↦ coeff_monomial_of_ne _ hj.symm

variable {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R]

/-- Rescaling a nilpotent exponential path by a central scalar rescales its generator. -/
@[simp] theorem expPath_comp_smul_X (hx : IsNilpotent x) (s : 𝕜) :
    (expPath x).comp (s • X) = expPath (s • x) := by
  let φ : R[X] →ₐ[𝕜] R[X] :=
    eval₂AlgHom CAlgHom (s • X) (fun _ ↦ (commute_X _).symm.smul_right s)
  -- Both sides evaluate p at s • X with coefficient map C. The algebra homomorphism
  -- uses CAlgHom, whose underlying ring homomorphism is C by definition.
  have hφ (p : R[X]) : φ p = p.comp (s • X) := rfl
  rw [← hφ, expPath_def, expPath_def, hx.C_mul_X.map_exp, map_mul]
  simp only [hφ, C_comp, X_comp, mul_smul_comm, ← smul_mul_assoc, smul_C]

/-- At a central scalar `s`, the path of a nilpotent generator `x` evaluates to `exp (s • x)`. -/
@[simp] theorem eval_expPath_algebraMap (hx : IsNilpotent x) (s : 𝕜) :
    (expPath x).eval (algebraMap 𝕜 R s) = exp (s • x) := by
  rw [← evalAlgebraMapRingHom_apply, expPath_def, hx.C_mul_X.map_exp]
  simp [evalAlgebraMapRingHom_apply, Algebra.smul_def, Algebra.commutes]

/-- At a natural number, the path evaluates to the exponential of a repeated sum. -/
@[simp] theorem eval_expPath_natCast (hx : IsNilpotent x) (n : ℕ) :
    (expPath x).eval (n : R) = exp (n • x) := by
  simpa using hx.eval_expPath_algebraMap n

end IsNilpotent
