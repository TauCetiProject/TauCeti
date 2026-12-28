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
commutative ring. Over a domain in which `2 ≠ 0`, the polynomials `U_n ± U_{n-1}` have degree `n`
for natural `n`.

## Main results

* `Polynomial.Chebyshev.T_two_mul_add_one_eq_X_mul_comp`: `T_{2n+1} = X · (U_n - U_{n-1}) ∘ T₂`.
* `Polynomial.Chebyshev.U_two_mul_eq_comp`: `U_{2n} = (U_n + U_{n-1}) ∘ T₂`.
* `Polynomial.Chebyshev.degree_U_add_smul_U_sub_one`: `U_n + ε U_{n-1}` has degree `n` for `n : ℕ`.

## References

* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, 2003, §1.2.3.
-/

public section

namespace Polynomial.Chebyshev

variable (R : Type*) [CommRing R]

-- Compare both sides by the same recurrence, running it backwards for negative indices.
private theorem eq_mul_comp_of_recurrence (f : ℤ → R[X]) (a ε : R[X])
    (h₀ : f 0 = a) (h₁ : f 1 = a * (2 * T R 2 + ε.comp (T R 2)))
    (hf : ∀ n, f (n + 2) = 2 * T R 2 * f (n + 1) - f n) (n : ℤ) :
    f n = a * (U R n + ε * U R (n - 1)).comp (T R 2) := by
  let g (j : ℤ) := a * (U R j + ε * U R (j - 1)).comp (T R 2)
  have hg (j : ℤ) : g (j + 2) = 2 * T R 2 * g (j + 1) - g j := by
    have hu := congrArg (fun p ↦ p.comp (T R 2)) (U_add_one R j)
    simp only [g, show j + 2 - 1 = j + 1 by ring, add_sub_cancel_right, U_add_two,
      add_comp, sub_comp, mul_comp, ofNat_comp, X_comp] at hu ⊢
    linear_combination a * ε.comp (T R 2) * hu
  -- Fold the right side into the local function g so the induction can use hg.
  change f n = g n
  induction n using Chebyshev.induct with
  | zero => simp [g, h₀]
  | one => simp [g, h₁, U_one]
  | add_two j h₁ h₀ => rw [hf, hg, h₁, h₀]
  | neg_add_one j h₀ h₁ =>
    have h := hf (-↑j - 1)
    have h' := hg (-↑j - 1)
    rw [show -(j : ℤ) - 1 + 2 = -↑j + 1 by ring, sub_add_cancel, h₀, h₁] at h
    rw [show -(j : ℤ) - 1 + 2 = -↑j + 1 by ring, sub_add_cancel] at h'
    linear_combination h - h'

/-- **Odd Chebyshev polynomials of the first kind in the double angle**:
`T_{2n+1} = X · (U_n - U_{n-1}) ∘ T₂`, that is `cos (2n + 1)φ = cos φ · V_n(cos 2φ)` with the
Chebyshev polynomial of the third kind `V_n = U_n - U_{n-1}`. -/
theorem T_two_mul_add_one_eq_X_mul_comp (n : ℤ) :
    T R (2 * n + 1) = X * (U R n - U R (n - 1)).comp (T R 2) := by
  suffices h : T R (2 * n + 1) = X * (U R n + (-1) * U R (n - 1)).comp (T R 2) by
    simpa [sub_eq_add_neg] using h
  refine eq_mul_comp_of_recurrence R (fun j ↦ T R (2 * j + 1)) X (-1) ?_ ?_ ?_ n
  · simp
  · simp only [show (2 * 1 + 1 : ℤ) = 1 + 2 by norm_num, T_add_two, T_one,
      show (1 + 1 : ℤ) = 2 by norm_num, neg_comp, one_comp]
    ring
  · intro j
    have h := T_mul_T R (2 * (j + 1) + 1) 2
    rw [show 2 * (j + 1) + 1 + 2 = 2 * (j + 2) + 1 by ring,
      show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by ring] at h
    linear_combination -h

/-- **Even Chebyshev polynomials of the second kind in the double angle**:
`U_{2n} = (U_n + U_{n-1}) ∘ T₂`, that is `sin (2n + 1)φ = sin φ · W_n(cos 2φ)` with the Chebyshev
polynomial of the fourth kind `W_n = U_n + U_{n-1}`. -/
theorem U_two_mul_eq_comp (n : ℤ) : U R (2 * n) = (U R n + U R (n - 1)).comp (T R 2) := by
  suffices h : U R (2 * n) = 1 * (U R n + 1 * U R (n - 1)).comp (T R 2) by
    simpa using h
  refine eq_mul_comp_of_recurrence R (fun j ↦ U R (2 * j)) 1 1 ?_ ?_ ?_ n
  · simp
  · simp only [mul_one, U_two, T_two, one_comp]
    ring
  · intro j
    have e₁ := U_add_two R (2 * j + 2)
    have e₂ := U_add_two R (2 * j + 1)
    rw [show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring] at e₁
    rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring] at e₂
    rw [show 2 * (j + 2) = 2 * j + 2 + 2 by ring, show 2 * (j + 1) = 2 * j + 2 by ring]
    linear_combination e₁ + 2 * X * e₂ + U_add_two R (2 * j) - 2 * U R (2 * j + 2) * T_two R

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
