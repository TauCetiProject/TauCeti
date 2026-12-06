/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# The jet pairing on polynomials

When both inputs are polynomials, the jet pairing is symmetric. Applying the
transpose rule `MvPolynomial.jetPairing_subst_toMvPolynomial` to two monomials
then gives the factorial-weighted transpose identity for a linear substitution.
-/

public section

namespace MvPolynomial

/-- The jet pairing is symmetric on polynomials. -/
theorem jetPairing_coe_comm {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) :
    jetPairing p (q : MvPowerSeries σ R) = jetPairing q (p : MvPowerSeries σ R) := by
  classical
  simp only [jetPairing_eq_sum, coeff_coe]
  calc
    _ = ∑ d ∈ p.support ∪ q.support,
        p.coeff d * (d.prod fun _ j ↦ (j.factorial : R)) * q.coeff d :=
      Finset.sum_subset Finset.subset_union_left fun d _ hd ↦ by simp [notMem_support_iff.mp hd]
    _ = ∑ d ∈ q.support ∪ p.support,
        q.coeff d * (d.prod fun _ j ↦ (j.factorial : R)) * p.coeff d := by
      rw [Finset.union_comm q.support]
      exact Finset.sum_congr rfl fun _ _ ↦ by ac_rfl
    _ = _ := (Finset.sum_subset Finset.subset_union_left fun d _ hd ↦ by
      simp [notMem_support_iff.mp hd]).symm

end MvPolynomial

namespace Matrix

open MvPolynomial

/-- The coefficient of `X^α` after substituting the rows of `A` in `X^β`, weighted by `α!`,
is the transposed coefficient weighted by `β!`. The matrix may be rectangular. -/
theorem factorial_mul_coeff_aeval_toMvPolynomial {σ τ R : Type*} [Fintype σ] [Fintype τ]
    [CommRing R] (A : Matrix σ τ R) (α : τ →₀ ℕ) (β : σ →₀ ℕ) :
    (α.prod fun _ j ↦ (j.factorial : R)) * (aeval A.toMvPolynomial (monomial β (1 : R))).coeff α =
      (β.prod fun _ j ↦ (j.factorial : R)) *
        (aeval Aᵀ.toMvPolynomial (monomial α (1 : R))).coeff β := by
  have h := jetPairing_subst_toMvPolynomial (monomial α (1 : R)) A
    (monomial β (1 : R) : MvPolynomial σ R)
  rw [MvPowerSeries.subst_coe_eq_coe_aeval, jetPairing_coe_comm (aeval _ _)] at h
  simpa only [jetPairing_monomial, one_mul, coeff_coe] using h

end Matrix
