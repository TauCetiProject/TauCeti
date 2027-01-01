/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Valuations at infinity and Laurent polynomials

Let `w` be a valuation of an `R[T;T⁻¹]`-algebra `K` for which the Laurent polynomials of value at
most `1` have no positive exponents, as for the valuation at infinity of `R(T)`. Then:

* if `K` is nontrivial, the positive powers of `T` have value greater than `1`
  (`TauCeti.one_lt_valuation_algebraMap_T`);
* if `K` is nontrivial and every Laurent polynomial with no positive exponents has value at most
  `1`, those with only negative exponents have value less than `1`
  (`TauCeti.valuation_algebraMap_lt_one_of_coeff_eq_zero`).

Moreover a Laurent polynomial of value at most `1` that is fixed by `T ↦ T⁻¹` is a constant, by
`LaurentPolynomial.eq_C_of_invert_eq_self_of_coeff_eq_zero`.

For the second statement it is enough that the constants have value at most `1` and that `T` has
value greater than `1` (`TauCeti.valuation_algebraMap_lt_one_of_one_lt`). For such a valuation a
Laurent polynomial of value at most `1` can have positive exponents, if some nonzero constants have
value less than `1`.
-/

public section

open LaurentPolynomial

namespace TauCeti

variable {R K Γ₀ : Type*} [CommSemiring R] [Ring K] [Algebra R[T;T⁻¹] K]
  [LinearOrderedCommMonoidWithZero Γ₀] {w : Valuation K Γ₀}

/-- If `K` is nontrivial and the Laurent polynomials of value at most `1` have no positive
exponents, then the positive powers of `T` have value greater than `1`. -/
theorem one_lt_valuation_algebraMap_T [Nontrivial K]
    (hw : ∀ p : R[T;T⁻¹], w (algebraMap _ K p) ≤ 1 → ∀ n, 0 < n → p.coeff n = 0) {n : ℤ}
    (hn : 0 < n) : 1 < w (algebraMap R[T;T⁻¹] K (T n)) := by
  have := (algebraMap R[T;T⁻¹] K).domain_nontrivial
  have := (C : R →+* R[T;T⁻¹]).domain_nontrivial
  refine not_le.1 fun h ↦ ?_
  simpa [T_apply] using hw _ h n hn

/-- If the constants have value at most `1` and `T` has value greater than `1`, then the Laurent
polynomials with only negative exponents have value less than `1`. -/
theorem valuation_algebraMap_lt_one_of_one_lt (hC : ∀ r, w (algebraMap R[T;T⁻¹] K (C r)) ≤ 1)
    (hT : 1 < w (algebraMap R[T;T⁻¹] K (T 1))) {p : R[T;T⁻¹]}
    (hp : ∀ n, 0 ≤ n → p.coeff n = 0) : w (algebraMap _ K p) < 1 := by
  have h01 : (0 : Γ₀) < 1 := pos_iff_ne_zero.2 fun h ↦ hT.ne' <| by
    rw [← mul_one (w _), h, mul_zero]
  rw [← AddMonoidAlgebra.sum_coeff_single p, Finsupp.sum, map_sum]
  refine w.map_sum_lt' h01 fun n hn ↦ ?_
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := by
    have h : n < 0 := not_le.1 fun h ↦ Finsupp.mem_support_iff.1 hn (hp n h)
    exact ⟨(-n - 1).toNat, by omega⟩
  rw [single_eq_C_mul_T, map_mul, map_mul]
  refine (mul_le_of_le_one_left' (hC _)).trans_lt (not_le.1 fun h ↦ ?_)
  -- `T⁻ᵏ⁻¹` is inverse to `Tᵏ⁺¹`, which has value greater than `1`.
  have hinv : w (algebraMap R[T;T⁻¹] K (T (-((k + 1 : ℕ) : ℤ)))) *
      w (algebraMap R[T;T⁻¹] K (T 1)) ^ (k + 1) = 1 := by
    rw [← map_pow, ← map_pow]
    exact map_mul_eq_one w (map_mul_eq_one _ <| by
      rw [T_pow, mul_one, ← T_add, neg_add_cancel, T_zero])
  exact ((one_lt_pow₀ hT k.succ_ne_zero).trans_le (le_mul_of_one_le_left' h)).ne' hinv

/-- If `K` is nontrivial and the Laurent polynomials of value at most `1` are those with no positive
exponents, then those with only negative exponents have value less than `1`. -/
theorem valuation_algebraMap_lt_one_of_coeff_eq_zero [Nontrivial K]
    (hw : ∀ p : R[T;T⁻¹], w (algebraMap _ K p) ≤ 1 ↔ ∀ n, 0 < n → p.coeff n = 0) {p : R[T;T⁻¹]}
    (hp : ∀ n, 0 ≤ n → p.coeff n = 0) : w (algebraMap _ K p) < 1 :=
  valuation_algebraMap_lt_one_of_one_lt (fun r ↦ (hw _).2 fun n hn ↦ by simp [hn.ne'])
    (one_lt_valuation_algebraMap_T (fun p ↦ (hw p).1) one_pos) hp

end TauCeti
