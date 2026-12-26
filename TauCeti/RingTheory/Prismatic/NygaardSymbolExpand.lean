/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import TauCeti.RingTheory.Prismatic.NygaardSymbolEquiv

import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Graded Nygaard symbols for polynomial substitution by a power

On `R[Y]`, take the ideal `(Y)` and the endomorphism `Y ↦ Y^p`, fixing coefficients.
The full graded image consists precisely of polynomials in `X^p`, where `X` records
filtration degree. This calculation tests the filtration of Bhatt and Scholze,
Definition 12.1, for a general endomorphism.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal Polynomial

variable {R : Type*} [CommRing R] {p : ℕ}

local notation "J" => span {(X : R[X])}
local notation "σ" => symbol (AlgHom.toRingHom (expand R p)) isRegular_X

/-- The nonzero monomials in the image have exactly the degrees divisible by `p`. -/
theorem monomial_mem_range_symbol_expand_iff (hp : 0 < p) (n : ℕ) (a : R[X] ⧸ J) :
    monomial n a ∈ (σ).range ↔ p ∣ n ∨ a = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [monomial_mk_mem_range_symbol_iff]
  constructor
  · rintro ⟨x, hx⟩
    by_cases hn : p ∣ n
    · exact Or.inl hn
    right
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton, X_dvd_iff]
    rw [span_singleton_pow, mem_span_singleton] at hx
    obtain ⟨z, hz⟩ := hx
    change expand R p x - X ^ n * y = X ^ (n + 1) * z at hz
    have he := congrArg (fun f : R[X] ↦ f.coeff n) hz
    simpa [coeff_sub, coeff_expand hp, hn, coeff_X_pow_mul'] using he
  · rintro (⟨k, rfl⟩ | h)
    · refine ⟨X ^ k * C (y.coeff 0), ?_⟩
      change expand R p _ - _ ∈ _
      rw [map_mul, map_pow, expand_X, expand_C, ← pow_mul, ← mul_sub, span_singleton_pow,
        mem_span_singleton, pow_succ, (isRegular_X.pow _).left.dvd_cancel_left, X_dvd_iff]
      simp
    · rw [Ideal.Quotient.eq_zero_iff_mem] at h
      refine ⟨0, ?_⟩
      rw [map_zero, zero_sub, neg_mem_iff, pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (mem_span_singleton_self X) n) h

/-- The support condition on the polynomial target is both necessary and sufficient. -/
theorem mem_range_symbol_expand_iff (hp : 0 < p) (P : (R[X] ⧸ J)[X]) :
    P ∈ (σ).range ↔ ∀ n ∈ P.support, p ∣ n := by
  rw [mem_range_symbol_iff]
  simp only [monomial_mem_range_symbol_expand_iff hp, mem_support_iff]
  exact forall_congr' fun _ ↦ or_iff_not_imp_right

/-- The image subring is exactly the subring obtained by substituting `X^p`. -/
theorem range_symbol_expand (hp : 0 < p) :
    (σ).range = (expand (R[X] ⧸ J) p).range.toSubring := by
  ext P
  rw [mem_range_symbol_expand_iff hp]
  constructor
  · intro h
    rw [P.as_sum_support]
    refine sum_mem fun n hn ↦ ?_
    obtain ⟨k, hk⟩ := h n hn
    refine ⟨monomial k (P.coeff n), ?_⟩
    change expand _ p _ = _
    rw [expand_monomial, mul_comm k, ← hk]
  · rintro ⟨Q, rfl⟩ n hn
    by_contra h
    apply mem_support_iff.mp hn
    change (expand _ p Q).coeff n = _
    rw [coeff_expand hp, ite_eq_right h]

end TauCeti.Prismatic.Nygaard
