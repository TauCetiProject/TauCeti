/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev polynomials of odd and of even index in the double angle

Since `T₂(cos φ) = cos 2φ`, the identities `cos (2n + 1)φ = cos φ · V_n(cos 2φ)` and
`sin (2n + 1)φ = sin φ · W_n(cos 2φ)` with the Chebyshev polynomials of the third and fourth kind
`V_n = U_n - U_{n-1}` and `W_n = U_n + U_{n-1}` are the polynomial identities
`T_{2n+1} = X · (U_n - U_{n-1}) ∘ T₂` and `U_{2n} = (U_n + U_{n-1}) ∘ T₂`. They hold over every
commutative ring. Over a domain in which `2 ≠ 0`, the polynomials `U_n ± U_{n-1}` have degree `n`.

## Main results

* `Polynomial.Chebyshev.T_two_mul_add_one_eq_X_mul_comp`: `T_{2n+1} = X · (U_n - U_{n-1}) ∘ T₂`.
* `Polynomial.Chebyshev.U_two_mul_eq_comp`: `U_{2n} = (U_n + U_{n-1}) ∘ T₂`.
* `Polynomial.Chebyshev.degree_U_add_smul_U_sub_one`: `U_n + ε U_{n-1}` has degree `n`.

## References

* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, 2003, §1.2.3.
-/

public section

namespace Polynomial.Chebyshev

variable (R : Type*) [CommRing R]

/-- **Odd Chebyshev polynomials of the first kind in the double angle**:
`T_{2n+1} = X · (U_n - U_{n-1}) ∘ T₂`, that is `cos (2n + 1)φ = cos φ · V_n(cos 2φ)` with the
Chebyshev polynomial of the third kind `V_n = U_n - U_{n-1}`. -/
theorem T_two_mul_add_one_eq_X_mul_comp (n : ℕ) :
    T R (2 * n + 1) = X * (U R n - U R (n - 1)).comp (T R 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, sub_self, U_one, U_zero, sub_comp, mul_comp, ofNat_comp, X_comp,
      one_comp, T_two, show (2 * 1 + 1 : ℤ) = 1 + 2 by norm_num, T_add_two, T_one,
      show (1 + 1 : ℤ) = 2 by norm_num]
    ring
  | more n h₀ h₁ =>
    -- Both sides satisfy `f_{n+2} = 2 T₂ f_{n+1} - f_n`.
    have hT := T_mul_T R (2 * (n + 1 : ℕ) + 1) 2
    have hU := U_add_two R n
    have hU₁ := U_add_two R (n - 1)
    push_cast at h₀ h₁ hT ⊢
    rw [show (2 * ((n : ℤ) + 2) + 1) = 2 * (n + 1) + 1 + 2 by ring,
      show ((n : ℤ) + 2 - 1) = n + 1 by ring]
    rw [show ((n : ℤ) + 1 - 1) = n by ring] at h₁
    rw [show (2 * ((n : ℤ) + 1) + 1 - 2) = 2 * n + 1 by ring] at hT
    rw [show ((n : ℤ) - 1 + 2) = n + 1 by ring, show ((n : ℤ) - 1 + 1) = n by ring] at hU₁
    have hc := congrArg (fun p ↦ p.comp (T R 2)) hU
    have hc₁ := congrArg (fun p ↦ p.comp (T R 2)) hU₁
    simp only [sub_comp, mul_comp, ofNat_comp, X_comp, Nat.cast_ofNat] at hc hc₁ h₀ h₁ ⊢
    linear_combination -hT + 2 * T R 2 * h₁ - h₀ - X * hc + X * hc₁

/-- **Even Chebyshev polynomials of the second kind in the double angle**:
`U_{2n} = (U_n + U_{n-1}) ∘ T₂`, that is `sin (2n + 1)φ = sin φ · W_n(cos 2φ)` with the Chebyshev
polynomial of the fourth kind `W_n = U_n + U_{n-1}`. -/
theorem U_two_mul_eq_comp (n : ℕ) : U R (2 * n) = (U R n + U R (n - 1)).comp (T R 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, mul_one, sub_self, U_one, U_zero, U_two, T_two, add_comp, mul_comp,
      ofNat_comp, X_comp, one_comp]
    ring
  | more n h₀ h₁ =>
    -- Both sides satisfy `f_{n+2} = 2 T₂ f_{n+1} - f_n`.
    have e₁ := U_add_two R (2 * n + 2)
    have e₂ := U_add_two R (2 * n + 1)
    have e₃ := U_add_two R (2 * n)
    have hc := congrArg (fun p ↦ p.comp (T R 2)) (U_add_two R n)
    have hc₁ := congrArg (fun p ↦ p.comp (T R 2)) (U_add_two R (n - 1))
    push_cast at h₀ h₁ ⊢
    rw [show (2 * ((n : ℤ) + 2)) = 2 * n + 2 + 2 by ring, show ((n : ℤ) + 2 - 1) = n + 1 by ring]
    rw [show (2 * ((n : ℤ) + 1)) = 2 * n + 2 by ring, show ((n : ℤ) + 1 - 1) = n by ring] at h₁
    rw [show (2 * (n : ℤ) + 2 + 1) = 2 * n + 1 + 2 by ring] at e₁
    rw [show (2 * (n : ℤ) + 1 + 1) = 2 * n + 2 by ring] at e₂
    simp only [show ((n : ℤ) - 1 + 2) = n + 1 by ring, show ((n : ℤ) - 1 + 1) = n by ring,
      sub_comp, add_comp, mul_comp, ofNat_comp, X_comp, Nat.cast_ofNat] at hc hc₁ h₀ h₁ ⊢
    linear_combination e₁ + 2 * X * e₂ + e₃ - 2 * U R (2 * n + 2) * T_two R + 2 * T R 2 * h₁ -
      h₀ - hc - hc₁

/-- Over a domain in which `2 ≠ 0`, the polynomial `U_n + ε U_{n-1}` has degree `n` for every `ε`;
for `ε = ∓1` these are the Chebyshev polynomials `V_n` and `W_n` of the third and fourth kind. -/
theorem degree_U_add_smul_U_sub_one [IsDomain R] [NeZero (2 : R)] (ε : R) (n : ℕ) :
    (U R n + ε • U R (n - 1)).degree = n := by
  rw [degree_add_eq_left_of_degree_lt, degree_U_natCast]
  refine (degree_smul_le _ _).trans_lt ?_
  rw [degree_U_natCast]
  rcases n with _ | n
  · simp
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring, degree_U_natCast]
    exact_mod_cast Nat.lt_succ_self n

end Polynomial.Chebyshev
