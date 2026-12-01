/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.Polynomial.Div

/-!
# The content of a univariate polynomial over a discrete valuation ring

Let `O` be a discrete valuation ring with uniformizer `ϖ`. Every nonzero `P ∈ O[X]` factors as
`C (ϖ ^ c) * Q` where `Q` has unit content, that is, some coefficient of `Q` is a unit
(`Polynomial.exists_eq_C_pow_mul_isUnit_coeff`), mirroring the multivariate factorization
`IsDiscreteValuationRing.exists_eq_C_pow_mul_isUnit_coeff` in
`TauCeti.RingTheory.DiscreteValuationRing.MvPolynomial`.
-/

public section

open IsDiscreteValuationRing

namespace Polynomial

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Content of a univariate polynomial over a discrete valuation ring.** A nonzero `P ∈ O[X]`
factors as `C (ϖ ^ c) * Q` with some coefficient of `Q` a unit, where `c` is the least valuation of
a coefficient of `P`. -/
theorem exists_eq_C_pow_mul_isUnit_coeff {ϖ : O} (hϖ : Irreducible ϖ) {P : O[X]} (hP : P ≠ 0) :
    ∃ (c : ℕ) (Q : O[X]), P = C (ϖ ^ c) * Q ∧ ∃ i, IsUnit (Q.coeff i) := by
  have hsupp : P.support.Nonempty := support_nonempty.2 hP
  obtain ⟨i₀, hi₀, hmin⟩ := P.support.exists_min_image (fun i ↦ addVal O (P.coeff i)) hsupp
  have hne : P.coeff i₀ ≠ 0 := mem_support_iff.1 hi₀
  obtain ⟨c, u, hc⟩ := eq_unit_mul_pow_irreducible hne hϖ
  have hdvd : ∀ i, ϖ ^ c ∣ P.coeff i := fun i ↦ by
    by_cases hi : i ∈ P.support
    · refine addVal_le_iff_dvd.1 (le_of_eq_of_le ?_ (hmin i hi))
      rw [hc, AddValuation.map_mul, (addVal_eq_zero_iff).2 u.isUnit, zero_add]
    · rw [notMem_support_iff.1 hi]
      exact dvd_zero _
  obtain ⟨Q, rfl⟩ := (C_dvd_iff_dvd_coeff _ _).2 hdvd
  refine ⟨c, Q, rfl, i₀, ?_⟩
  rw [coeff_C_mul, mul_comm (u : O)] at hc
  rw [mul_left_cancel₀ (pow_ne_zero c hϖ.ne_zero) hc]
  exact u.isUnit

end Polynomial
