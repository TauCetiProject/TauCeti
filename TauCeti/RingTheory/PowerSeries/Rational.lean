/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.CommonXPower
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# Rational power series

A power series `f` is rational if `f * Q = P` for polynomials `P` and `Q ≠ 0`. The constant
coefficient of `Q` may be zero, but `Q` can be replaced by a denominator with nonzero constant
coefficient. Over a field over which `Q` splits, partial fractions then write `f` as a linear
combination of polynomials and of the series `∑ (m + n).choose m cⁿ Xⁿ = (1 - c X)⁻⁽ᵐ⁺¹⁾`.

## Main results

* `PowerSeries.exists_eq_X_pow_mul_and_mul_eq`: over any semiring, a denominator `Q ≠ 0` of a
  rational series is `Xᵏ Q₀` for a denominator `Q₀` with nonzero constant coefficient.
* `PowerSeries.mem_span_coe_union_mk_choose_of_mul_eq`: over any field, a rational series with a
  nonzero denominator that splits is a linear combination of polynomials and of the series
  `∑ (m + n).choose m cⁿ Xⁿ`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Theorem 4.1.1, for the partial fractions over `ℂ`.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press, 2023,
  p. 176, for denominators with zero constant coefficient over a field.
-/

public section

open scoped Polynomial

namespace PowerSeries

/-- Let `f` be a power series over a semiring with `f * Q = P` for polynomials `P` and `Q ≠ 0`. Then
`Q = Xᵏ Q₀` for some `k` and some polynomial `Q₀` with nonzero constant coefficient such that
`f * Q₀` is again a polynomial. -/
theorem exists_eq_X_pow_mul_and_mul_eq {R : Type*} [Semiring R] {f : R⟦X⟧} {P Q : R[X]}
    (hQ : Q ≠ 0) (h : f * (Q : R⟦X⟧) = P) :
    ∃ (k : ℕ) (Q₀ P₀ : R[X]), Q = Polynomial.X ^ k * Q₀ ∧ Q₀.coeff 0 ≠ 0 ∧
      f * (Q₀ : R⟦X⟧) = P₀ := by
  obtain ⟨k, q, hq, i, hi, h0⟩ := TauCeti.Polynomial.exists_common_X_pow_factor Set.univ
    (fun _ : Unit ↦ Q) ⟨(), Set.mem_univ _, hQ⟩
  have hQ₀ : Q = Polynomial.X ^ k * q i := hq i hi
  rw [hQ₀, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, ← mul_assoc, ← X_pow_mul,
    mul_assoc] at h
  obtain ⟨P₀, rfl⟩ : Polynomial.X ^ k ∣ P := Polynomial.X_pow_dvd_iff.2 fun j hj ↦ by
    rw [← Polynomial.coeff_coe, ← h, coeff_X_pow_mul', ite_eq_right hj.not_ge]
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at h
  exact ⟨k, q i, P₀, hQ₀, h0, X_pow_mul_cancel h⟩

/-- **Partial fractions of a rational series.** Let `f` be a power series over a field `K` with
`f * Q = P` for polynomials `P` and `Q ≠ 0`, where `Q` splits over `K`. Then `f` is a `K`-linear
combination of polynomials and of the series `∑ (m + n).choose m cⁿ Xⁿ = (1 - c X)⁻⁽ᵐ⁺¹⁾` with
`m : ℕ` and `c : K`. The constant coefficient of `Q` may be zero. -/
theorem mem_span_coe_union_mk_choose_of_mul_eq {K : Type*} [Field K] {f : K⟦X⟧} {P Q : K[X]}
    (hQ : Q ≠ 0) (hs : Q.Splits) (h : f * (Q : K⟦X⟧) = P) :
    f ∈ Submodule.span K (Set.range ((↑) : K[X] → K⟦X⟧) ∪
      Set.range fun x : ℕ × K ↦ mk fun n ↦ ((x.1 + n).choose x.1 : K) * x.2 ^ n) := by
  classical
  obtain ⟨k, Q₀, P₀, rfl, h0, h₀⟩ := exists_eq_X_pow_mul_and_mul_eq hQ h
  have hQ₀ := right_ne_zero_of_mul hQ
  have hs₀ : Q₀.Splits := hs.of_dvd hQ (dvd_mul_left _ _)
  -- `g β` is the inverse of `X - β` for a root `β` of `Q₀`.
  let g : K → K⟦X⟧ := fun β ↦ C (-β⁻¹) * mk (β⁻¹ ^ ·)
  have hg (β) (hβ : β ∈ Q₀.roots.toFinset) :
      g β * algebraMap K[X] K⟦X⟧ (Polynomial.X - Polynomial.C β) = 1 := by
    have hβ0 : β ≠ 0 := by
      rintro rfl
      exact h0 (Q₀.coeff_zero_eq_eval_zero.trans
        (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 hβ)))
    have hgβ : g β = -invUnitsSub (Units.mk0 β hβ0) := by
      ext n
      simp [g, pow_succ]
    rw [hgβ, algebraMap_polynomial_powerSeries, Polynomial.coe_sub, Polynomial.coe_X,
      Polynomial.coe_C, neg_mul, ← mul_neg, neg_sub]
    exact invUnitsSub_mul_sub (Units.mk0 β hβ0)
  obtain ⟨q, r, hr, hq⟩ := Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
    (P₀ * Polynomial.C Q₀.leadingCoeff⁻¹) (fun β _ ↦ Polynomial.monic_X_sub_C β)
    ((Polynomial.pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _)
    (fun β ↦ Q₀.rootMultiplicity β) hg
  have hprod : (Q₀ : K⟦X⟧) * ∏ β ∈ Q₀.roots.toFinset, g β ^ Q₀.rootMultiplicity β =
      C Q₀.leadingCoeff := by
    have h : (Q₀ : K⟦X⟧) = C Q₀.leadingCoeff * ∏ β ∈ Q₀.roots.toFinset,
        algebraMap K[X] K⟦X⟧ (Polynomial.X - Polynomial.C β) ^ Q₀.rootMultiplicity β := by
      simp_rw [← map_pow, ← map_prod, ← Polynomial.prod_multiset_root_eq_finset_root,
        algebraMap_polynomial_powerSeries, ← Polynomial.coe_C, ← Polynomial.coe_mul,
        ← hs₀.eq_prod_roots]
    rw [h, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun β hβ ↦ by
      rw [← mul_pow, mul_comm, hg β hβ, one_pow], mul_one]
  have hf : f = algebraMap K[X] K⟦X⟧ (P₀ * Polynomial.C Q₀.leadingCoeff⁻¹) *
      ∏ β ∈ Q₀.roots.toFinset, g β ^ Q₀.rootMultiplicity β := by
    have hC : (C Q₀.leadingCoeff * C Q₀.leadingCoeff⁻¹ : K⟦X⟧) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ₀), map_one]
    rw [algebraMap_polynomial_powerSeries, Polynomial.coe_mul, Polynomial.coe_C]
    linear_combination (C Q₀.leadingCoeff⁻¹ * ∏ β ∈ Q₀.roots.toFinset,
      g β ^ Q₀.rootMultiplicity β) * h₀ - f * C Q₀.leadingCoeff⁻¹ * hprod - f * hC
  rw [hf, hq]
  refine add_mem (Submodule.subset_span (.inl ⟨q, (algebraMap_polynomial_powerSeries q).symm⟩)) <|
    sum_mem fun β hβ ↦ sum_mem fun j _ ↦ ?_
  obtain ⟨a, ha⟩ : ∃ a, r β j = Polynomial.C a := ⟨_, Polynomial.eq_C_of_degree_le_zero <|
    Nat.WithBot.lt_one_iff_le_zero.1 <| (hr β hβ j).trans_eq (Polynomial.degree_X_sub_C β)⟩
  have hj : algebraMap K[X] K⟦X⟧ (r β j) * g β ^ (j.val + 1) =
      (a * (-β⁻¹) ^ (j.val + 1)) • mk fun n ↦ ((j.val + n).choose j.val : K) * β⁻¹ ^ n := by
    rw [ha, algebraMap_polynomial_powerSeries, Polynomial.coe_C, ← mk_pow_pow_succ,
      smul_eq_C_mul, mul_pow, map_mul, map_pow, mul_assoc]
  rw [hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨(j.val, β⁻¹), rfl⟩))

end PowerSeries
