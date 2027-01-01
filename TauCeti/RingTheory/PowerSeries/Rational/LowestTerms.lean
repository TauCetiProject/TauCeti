/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Rational
import Mathlib.RingTheory.Polynomial.Nilpotent

/-!
# Lowest terms of rational power series

A rational power series `f` satisfies `f * Q = P` for many pairs of polynomials `P` and `Q`. This
file treats the pairs in lowest terms, that is, with `P` and `Q` coprime. The denominator of such a
pair divides every other denominator of `f`, and its constant coefficient is a unit. Over a field
there is exactly one such pair with `Q(0) = 1`. For the zero series it is `(0, 1)`.

## Main results

* `IsCoprime.dvd_of_mul_coe_eq`: the denominator of a presentation in lowest terms divides every
  other denominator.
* `IsCoprime.isUnit_coeff_zero_of_mul_coe_eq`: the constant coefficient of the denominator of a
  presentation in lowest terms is a unit.
* `IsCoprime.C_coeff_zero_mul_eq_of_mul_coe_eq`: over a reduced ring, two denominators of the same
  series in lowest terms are proportional.
* `PowerSeries.IsRational.existsUnique_reduced`: a rational series over a field has exactly one
  presentation in lowest terms whose denominator has constant coefficient `1`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Corollary 4.2.1, p. 539 of the
  author's version, which characterizes the fractions in lowest terms by their recurrences.
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/RationalSeries/MinimalRecurrence.lean`: the divisibility of denominators
  is the last step of `not_exists_shorter_recurrence_of_isCoprime`, and the cancellation of common
  factors is a step of `exists_mk_mul_update_of_not_isCoprime`.
-/

public section

open scoped Polynomial

namespace PowerSeries

/-- A nonzero common factor of the numerator and the denominator of a power series can be
cancelled. -/
theorem mul_coe_mul_eq_coe_mul_iff {R : Type*} [CommRing R] [NoZeroDivisors R] {f : R⟦X⟧}
    {D P Q : R[X]} (hD : D ≠ 0) :
    f * ((D * Q : R[X]) : R⟦X⟧) = (D * P : R[X]) ↔ f * (Q : R⟦X⟧) = P := by
  rw [Polynomial.coe_mul, Polynomial.coe_mul, mul_left_comm,
    mul_right_inj' (Polynomial.coe_eq_zero_iff.not.2 hD)]

/-- If `f * Q = P` with `P` and `Q` coprime, then `Q` divides every polynomial `Q'` for which
`f * Q'` is a polynomial. -/
theorem _root_.IsCoprime.dvd_of_mul_coe_eq {R : Type*} [CommSemiring R] {f : R⟦X⟧}
    {P Q P' Q' : R[X]} (hPQ : IsCoprime P Q) (h : f * (Q : R⟦X⟧) = P) (h' : f * (Q' : R⟦X⟧) = P') :
    Q ∣ Q' := by
  refine hPQ.symm.dvd_of_dvd_mul_left ⟨P', Polynomial.coe_injective R ?_⟩
  rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h, ← h']
  ring

/-- If `f * Q = P` with `P` and `Q` coprime, then the constant coefficient of `Q` is a unit. -/
theorem _root_.IsCoprime.isUnit_coeff_zero_of_mul_coe_eq {R : Type*} [CommSemiring R] {f : R⟦X⟧}
    {P Q : R[X]} (hPQ : IsCoprime P Q) (h : f * (Q : R⟦X⟧) = P) : IsUnit (Q.coeff 0) := by
  refine (hPQ.map Polynomial.constantCoeff).isUnit_of_dvd' ⟨constantCoeff f, ?_⟩ dvd_rfl
  rw [Polynomial.constantCoeff_apply, ← Polynomial.constantCoeff_coe, ← h, map_mul,
    Polynomial.constantCoeff_coe, mul_comm]

/-- Over a reduced ring, if `f * Q = P` and `f * Q' = P'` are two presentations in lowest terms,
then `Q'(0) * Q = Q(0) * Q'`. If `ε ≠ 0` and `ε ^ 2 = 0`, this fails for the presentations `(1, 1)`
and `(1 + ε X, 1 + ε X)` of the series `1`. -/
theorem _root_.IsCoprime.C_coeff_zero_mul_eq_of_mul_coe_eq {R : Type*} [CommRing R] [IsReduced R]
    {f : R⟦X⟧} {P Q P' Q' : R[X]} (hPQ : IsCoprime P Q) (h : f * (Q : R⟦X⟧) = P)
    (hPQ' : IsCoprime P' Q') (h' : f * (Q' : R⟦X⟧) = P') :
    Polynomial.C (Q'.coeff 0) * Q = Polynomial.C (Q.coeff 0) * Q' := by
  obtain ⟨a, rfl⟩ := hPQ.dvd_of_mul_coe_eq h h'
  obtain ⟨b, hb⟩ := hPQ'.dvd_of_mul_coe_eq h' h
  have hQ : IsUnit (Q : R⟦X⟧) :=
    isUnit_iff_constantCoeff.2 (by simpa using hPQ.isUnit_coeff_zero_of_mul_coe_eq h)
  have hab : a * b = 1 := Polynomial.coe_injective R <| hQ.mul_left_cancel <| by
    rw [← Polynomial.coe_mul, ← mul_assoc, ← hb, Polynomial.coe_one, mul_one]
  obtain ⟨c, rfl⟩ : ∃ c, a = Polynomial.C c :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero <| Nat.eq_zero_of_not_pos fun ha ↦
      Polynomial.not_isUnit_of_natDegree_pos_of_isReduced a ha (.of_mul_eq_one b hab)⟩
  rw [Polynomial.coeff_mul_C, Polynomial.C_mul]
  ring

/-- **Lowest terms**: a rational power series `f` over a field satisfies `f * Q = P` for exactly one
pair `(P, Q)` of coprime polynomials such that `Q` has constant coefficient `1`. -/
theorem IsRational.existsUnique_reduced {K : Type*} [Field K] {f : K⟦X⟧} (hf : IsRational f) :
    ∃! p : K[X] × K[X], IsCoprime p.1 p.2 ∧ p.2.coeff 0 = 1 ∧ f * (p.2 : K⟦X⟧) = p.1 := by
  obtain ⟨P, Q, hQ, h⟩ := isRational_iff_exists_ne_zero.1 hf
  obtain ⟨Q, P, D, hrel, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors Q hQ P
  rw [mul_coe_mul_eq_coe_mul_iff (left_ne_zero_of_mul hQ)] at h
  have hPQ := hrel.symm.isCoprime
  have hQ₀ := (hPQ.isUnit_coeff_zero_of_mul_coe_eq h).ne_zero
  -- Divide both polynomials by the constant coefficient of the denominator.
  have hu : IsUnit (Polynomial.C (Q.coeff 0)⁻¹) := (inv_ne_zero hQ₀).isUnit.map Polynomial.C
  refine ⟨(Polynomial.C (Q.coeff 0)⁻¹ * P, Polynomial.C (Q.coeff 0)⁻¹ * Q),
    ⟨(isCoprime_mul_unit_left hu _ _).2 hPQ, by simp [hQ₀],
      (mul_coe_mul_eq_coe_mul_iff hu.ne_zero).2 h⟩, ?_⟩
  rintro ⟨P₁, Q₁⟩ ⟨hPQ₁, hQ₁, h₁⟩
  dsimp only at hPQ₁ hQ₁ h₁
  have hQQ : Q₁ = Polynomial.C (Q.coeff 0)⁻¹ * Q := by
    have h := hPQ.C_coeff_zero_mul_eq_of_mul_coe_eq h hPQ₁ h₁
    rw [hQ₁, Polynomial.C_1, one_mul] at h
    nth_rw 2 [h]
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hQ₀, Polynomial.C_1, one_mul]
  refine Prod.ext (Polynomial.coe_injective K ?_) hQQ
  rw [← h₁, hQQ, (mul_coe_mul_eq_coe_mul_iff hu.ne_zero).2 h]

end PowerSeries
