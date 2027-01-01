/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
public import TauCeti.RingTheory.PowerSeries.Pade.Basic
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Padé approximants from a three-term recurrence

Let `L` be a linear functional on `R[X]`, for a commutative ring `R`, with moments `m_j = L(X^j)`,
and let `p_n = monicThreeTerm α β n` and `p_n^{(0)} = corecursive α β n` be the polynomials of a
three-term recurrence. Let `B_n` and `A_n` be the reversed polynomials of `p_n` and of
`L(1) p_n^{(0)}`. If `L` vanishes on `p₁, …, p_n` and `p_{n+1}` is orthogonal to the polynomials of
degree at most `n`, then `A_{n+1} / B_{n+1}` is the Baker approximant `[n/n + 1]` of the moment
series `M = Σ_j m_j w^j`. No zeros of `p_{n+1}` and no positivity of `L` are needed.

Both `B_n` and `A_n` satisfy the reversed recurrence `y_{n+2} = (1 - α_{n+1} w) y_{n+1} -
β_{n+1} w² y_n`, so the residual `r_n = M B_n - A_n` does as well. The coefficient of `w^(n+k)` in
`r_n` is `L(X^k p_n)`. For `k = 0` this and the recurrence show by induction that `w^n` divides
`r_n`; for `k < n` orthogonality then shows that `w^(2n)` does.

## Main results

* `Polynomial.isBakerPade_reverse_monicThreeTerm`: the Baker approximant `[n/n + 1]` of the moment
  series.
* `Polynomial.coeff_mk_mul_reverse_monicThreeTerm_sub`: the coefficients of its residual, as values
  of `L`.

## References

* G. A. Baker and P. Graves-Morris, *Padé Approximants*, 2nd ed., Cambridge University Press, 1996,
  Chapter 5.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] {α β : ℕ → R}

/-- **The residual of the reversed recurrence polynomials.** For a linear functional `L` on `R[X]`
and the reversed polynomials `B` of `p_n` and `A` of `L(1) p_n^{(0)}`, the coefficient of `w^(n+k)`
in `B Σ_j L(X^j) w^j - A` is `L(X^k p_n)`. For `k = n` this is the first coefficient that the Baker
approximant of `Polynomial.isBakerPade_reverse_monicThreeTerm` leaves free. -/
theorem coeff_mk_mul_reverse_monicThreeTerm_sub (L : R[X] →ₗ[R] R) (n k : ℕ) :
    PowerSeries.coeff (n + k)
        (PowerSeries.mk (fun j ↦ L (X ^ j)) * ((monicThreeTerm α β n).reverse : PowerSeries R) -
          ((C (L 1) * (corecursive α β n).reverse : R[X]) : PowerSeries R)) =
      L (X ^ k * monicThreeTerm α β n) := by
  nontriviality R
  have hA : (C (L 1) * (corecursive α β n).reverse).coeff (n + k) = 0 := by
    rcases n with _ | n
    · simp
    · refine coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt ?_)
      refine (reverse_natDegree_le _).trans_lt ?_
      rw [natDegree_corecursive_succ]
      omega
  have h := coeff_mk_mul_reverse L X (monicThreeTerm α β n) k
  rw [natDegree_monicThreeTerm, aeval_X_left_apply] at h
  rw [map_sub, Polynomial.coeff_coe, hA, sub_zero, h]

section Residual

variable [Nontrivial R]

/-- The reversed recurrence polynomials satisfy the reversed recurrence. -/
private theorem reverse_monicThreeTerm_add_two (n : ℕ) :
    (monicThreeTerm α β (n + 2)).reverse =
      (1 - C (α (n + 1)) * X) * (monicThreeTerm α β (n + 1)).reverse -
        C (β (n + 1)) * X ^ 2 * (monicThreeTerm α β n).reverse := by
  simp only [reverse, natDegree_monicThreeTerm]
  rw [monicThreeTerm_add_two, reflect_sub, reflect_C_mul,
    reflect_add_eq_mul_X_pow (natDegree_monicThreeTerm α β n).le, show n + 2 = 1 + (n + 1) by ring,
    reflect_mul _ _ (natDegree_X_sub_C_le _) (natDegree_monicThreeTerm α β (n + 1)).le,
    reflect_sub, reflect_one_X, reflect_C]
  ring

/-- The reversed corecursive polynomials satisfy the reversed recurrence. -/
private theorem reverse_corecursive_add_two (n : ℕ) :
    (corecursive α β (n + 2)).reverse =
      (1 - C (α (n + 1)) * X) * (corecursive α β (n + 1)).reverse -
        C (β (n + 1)) * X ^ 2 * (corecursive α β n).reverse := by
  rcases n with _ | n
  · rw [corecursive_two, reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C]
    simp
  · simp only [corecursive_succ_eq_monicThreeTerm, reverse_monicThreeTerm_add_two]

variable (α β) in
/-- The residual `M B_n - A_n` of the moment series `M` of a linear functional `L`, for the reversed
polynomials `B_n` of `p_n` and `A_n` of `L(1) p_n^{(0)}`. -/
private noncomputable def residual (L : R[X] →ₗ[R] R) (n : ℕ) : PowerSeries R :=
  PowerSeries.mk (fun j ↦ L (X ^ j)) * ((monicThreeTerm α β n).reverse : PowerSeries R) -
    ((C (L 1) * (corecursive α β n).reverse : R[X]) : PowerSeries R)

/-- The residual satisfies the reversed recurrence. -/
private theorem residual_add_two (L : R[X] →ₗ[R] R) (n : ℕ) :
    residual α β L (n + 2) =
      ((1 - C (α (n + 1)) * X : R[X]) : PowerSeries R) * residual α β L (n + 1) -
        PowerSeries.X ^ 2 * (PowerSeries.C (β (n + 1)) * residual α β L n) := by
  simp only [residual, reverse_monicThreeTerm_add_two, reverse_corecursive_add_two]
  push_cast
  ring

/-- If `L` vanishes on `p₁, …, p_{n-1}`, then `w^n` divides the residual. -/
private theorem X_pow_dvd_residual (L : R[X] →ₗ[R] R) {n : ℕ}
    (hL : ∀ j, 0 < j → j < n → L (monicThreeTerm α β j) = 0) :
    PowerSeries.X ^ n ∣ residual α β L n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [pow_one, PowerSeries.X_dvd_iff, residual, monicThreeTerm_one, reverse, natDegree_X_sub_C,
      reflect_sub, reflect_one_X, reflect_C, corecursive_one]
    simp
  | more n ih₀ ih₁ =>
    have h₁ : PowerSeries.X ^ (n + 2) ∣ residual α β L (n + 1) := by
      refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact PowerSeries.X_pow_dvd_iff.1 (ih₁ fun j hj hjn ↦ hL j hj (by omega)) m hm
      · simpa [residual, hL (n + 1) n.succ_pos (by omega)] using
          coeff_mk_mul_reverse_monicThreeTerm_sub (α := α) (β := β) L (n + 1) 0
    rw [residual_add_two]
    refine dvd_sub (h₁.mul_left _) ?_
    rw [pow_add, mul_comm]
    exact mul_dvd_mul_left _ ((ih₀ fun j hj hjn ↦ hL j hj (by omega)).mul_left _)

end Residual

/-- **Padé approximants from a three-term recurrence.** Let `L` be a linear functional on `R[X]`
that vanishes on the recurrence polynomials `p₁, …, p_n` and on `X^k p_{n+1}` for `k ≤ n`. The
reversed polynomials `A` of `L(1) p_{n+1}^{(0)}` and `B` of `p_{n+1}` form the Baker approximant
`[n/n + 1]` of the moment series `Σ_j L(X^j) w^j`. -/
theorem isBakerPade_reverse_monicThreeTerm (L : R[X] →ₗ[R] R) {n : ℕ}
    (hL : ∀ j, 0 < j → j ≤ n → L (monicThreeTerm α β j) = 0)
    (horth : ∀ k ≤ n, L (X ^ k * monicThreeTerm α β (n + 1)) = 0) :
    PowerSeries.IsBakerPade (PowerSeries.mk fun j ↦ L (X ^ j)) n (n + 1)
      (C (L 1) * (corecursive α β (n + 1)).reverse) (monicThreeTerm α β (n + 1)).reverse := by
  nontriviality R using PowerSeries.isBakerPade_iff, natDegree_of_subsingleton
  refine PowerSeries.isBakerPade_iff.2 ⟨?_, ?_, ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans
      ((reverse_natDegree_le _).trans (natDegree_corecursive_succ α β n).le)
  · exact (reverse_natDegree_le _).trans (natDegree_monicThreeTerm α β (n + 1)).le
  · rw [eval_zero_reverse, leadingCoeff_monicThreeTerm]
  · rw [← dvd_neg, neg_sub]
    refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
    rcases lt_or_ge m (n + 1) with h | h
    · exact PowerSeries.X_pow_dvd_iff.1
        (X_pow_dvd_residual L fun j hj hjn ↦ hL j hj (Nat.lt_succ_iff.1 hjn)) m h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (coeff_mk_mul_reverse_monicThreeTerm_sub L (n + 1) k).trans (horth k (by omega))

end Polynomial
