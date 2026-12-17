/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Eigenvectors of linear vector fields and their zeros

A linear vector field `∑ (j, i) ∈ S, X j ∂ i` on polynomials preserves the degree. If a nonzero
polynomial `F` is an eigenvector of such a field of which only one term `X j ∂ i` is nonzero at a
point `x`, then no monomial of least degree in the Taylor expansion of `F` at a zero `x` contains
the variable `i`. Hence a nonzero `F` with `F x = 0` depends on a variable `i` for which there is
no such field.

## Main results

* `MvPolynomial.exists_pderiv_ne_zero_and_sum_X_mul_pderiv_ne_smul`: the statement above.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean`, declarations
`New.DiscreteSeries.IsEigenDirection` and `New.DiscreteSeries.exists_not_isEigenDirection`.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R]

/-- Let `F` be a nonzero polynomial that vanishes at `x`. Then `F` depends on a variable `i` such
that `F` is an eigenvector of no linear vector field `∑ (j, i) ∈ S, X j ∂ i` whose only term that
is nonzero at `x` is a multiple of `∂ i`. -/
theorem exists_pderiv_ne_zero_and_sum_X_mul_pderiv_ne_smul {F : MvPolynomial σ R} {x : σ → R}
    (hF : F ≠ 0) (hx : eval x F = 0) :
    ∃ i, pderiv i F ≠ 0 ∧ ∀ (S : Finset (σ × σ)) (j : σ), (j, i) ∈ S → x j ≠ 0 →
      (∀ p ∈ S, p ≠ (j, i) → x p.1 = 0) → ∀ μ : R, ∑ p ∈ S, X p.1 * pderiv p.2 F ≠ μ • F := by
  classical
  -- Take a monomial of least degree in the Taylor expansion `H` of `F` at `x`. It is not constant,
  -- so its exponent is `t + single i 1` for a variable `i`. Compare the coefficients of `t`.
  set H := taylor x F with hH
  have hH0 : H ≠ 0 := taylor_eq_zero.not.2 hF
  obtain ⟨n, hn, hmin⟩ := H.support.exists_min_image Finsupp.degree (support_nonempty.2 hH0)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact mem_support_iff.1 hn ((constantCoeff_taylor x F).trans hx)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hn0
  obtain ⟨t, rfl⟩ : ∃ t, n = t + Finsupp.single i 1 :=
    le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))
  have hlow (m : σ →₀ ℕ) (hm : m.degree ≤ t.degree) : H.coeff m = 0 := by
    by_contra h
    have := hmin m (mem_support_iff.2 h)
    rw [map_add, Finsupp.degree_single] at this
    omega
  have hder : (pderiv i H).coeff t ≠ 0 := by
    rw [coeff_pderiv]
    exact mul_ne_zero (mem_support_iff.1 hn) (Nat.cast_add_one_ne_zero _)
  refine ⟨i, fun h ↦ hder (by simp [hH, pderiv_taylor, h]), ?_⟩
  intro S j hj hxj hS μ h
  -- The fields `X u ∂ v` preserve the degree, so they do not contribute to the coefficient of `t`.
  have hX (u v : σ) : (X u * pderiv v H).coeff t = 0 := by
    rw [coeff_X_mul']
    refine ite_eq_right_iff.2 fun hu ↦ ?_
    have hdeg : (t - Finsupp.single u 1 + Finsupp.single v 1).degree = t.degree := by
      conv_rhs => rw [← t.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hu)]
      simp only [map_add, Finsupp.degree_single]
    rw [coeff_pderiv, hlow _ hdeg.le, zero_mul]
  refine mul_ne_zero hxj hder ?_
  have h' := congrArg (fun P ↦ (taylor x P).coeff t) h
  simp only [map_sum, map_mul, map_smul, taylor_X, ← pderiv_taylor, ← hH, coeff_sum] at h'
  rw [Finset.sum_eq_single_of_mem _ hj fun p hp hne ↦ by simp [hS p hp hne, hX]] at h'
  simpa [add_mul, hX, hlow t le_rfl] using h'

end MvPolynomial
