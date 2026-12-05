/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.NumberTheory.Padics.LowDegreeNorm
import Mathlib.Analysis.Normed.Algebra.Ultra

/-!
# Taylor bounds for the difference between a scalar and a dilation

For the negative logarithm `g` of a normalized even theta function, the positive-degree
coefficients of `g''` are those of the translated elliptic coordinate. Bounds on these
coefficients give low-degree bounds for `qg(z) - g(πz)`. In the inert case `q = p²` and `π = p`,
the quadratic coefficient cancels exactly. In the ramified case `q = p` and `|π|² = |p|`,
it is controlled separately.

The theta application is from `New.CMLattice.norm_coeff_smul_negLogTheta_sub_rescale_le` in
`New/Derivatives/FormalGroup/FrobeniusCongruence.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

namespace PowerSeries

section Seminormed

variable {K : Type*} [SeminormedCommRing K] [NormMulClass K] [IsUltrametricDist K]

/-- The `n+2` coefficient of a scalar-minus-dilation difference is bounded by `‖π‖` times
the norm of the second derivative's `n` coefficient, provided the product of the two consecutive
denominators has norm at least `‖π‖`. -/
theorem norm_coeff_smul_sub_rescale_add_two_le (g : K⟦X⟧) {c π : K} {n : ℕ}
    (hc : ‖c‖ ≤ ‖π‖ ^ 2) (hden : ‖π‖ ≤ ‖(((n + 1) * (n + 2) : ℕ) : K)‖) :
    ‖coeff (n + 2) (c • g - rescale π g)‖ ≤ ‖π‖ * ‖coeff n (derivative (derivative g))‖ := by
  have hπ : ‖π‖ ≤ 1 := by
    by_cases h : ‖(1 : K)‖ = 0
    · have hzero : ‖π‖ = 0 := by rw [← one_mul π, norm_mul, h, zero_mul]
      simp [hzero]
    · have hmul : ‖(1 : K)‖ * ‖(1 : K)‖ = 1 * ‖(1 : K)‖ := by
        rw [← norm_mul, one_mul, one_mul]
      have : NormOneClass K := ⟨mul_right_cancel₀ h hmul⟩
      exact hden.trans (IsUltrametricDist.norm_natCast_le_one K _)
  have hfactor : ‖c - π ^ (n + 2)‖ ≤ ‖π‖ ^ 2 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc ?_)
    rw [norm_neg]
    exact (norm_pow_le' π (by omega)).trans (pow_le_pow_of_le_one (norm_nonneg _) hπ (by omega))
  have hcoeff : coeff n (derivative (derivative g)) =
      (((n + 1) * (n + 2) : ℕ) : K) * coeff (n + 2) g := by
    simp only [coeff_derivative, Nat.add_assoc, Nat.reduceAdd]
    push_cast
    ring
  rw [map_sub, coeff_smul, coeff_rescale, smul_eq_mul, ← sub_mul, norm_mul, hcoeff, norm_mul]
  calc
    _ ≤ ‖π‖ ^ 2 * ‖coeff (n + 2) g‖ := mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
    _ ≤ _ := by
      rw [pow_two, mul_assoc]
      gcongr

end Seminormed

section Padic

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- In the inert-prime dilation `z ↦ pz`, coefficients of `p²g(z) - g(pz)` below degree `p²`
are bounded by `‖p‖` if `g` starts in degree two and the relevant positive-degree coefficients
of `g''` are integral. No bound on the quadratic coefficient of `g` is needed. -/
theorem norm_coeff_prime_sq_smul_sub_rescale_le (g : K⟦X⟧) (hg : X ^ 2 ∣ g)
    (hD : ∀ k, 0 < k → k + 2 < p ^ 2 → ‖coeff k (derivative (derivative g))‖ ≤ 1)
    {n : ℕ} (hn : n < p ^ 2) :
    ‖coeff n ((p : K) ^ 2 • g - rescale (p : K) g)‖ ≤ ‖(p : K)‖ := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  by_cases hn₂ : n < 2
  · simp [coeff_rescale, X_pow_dvd_iff.mp hg n hn₂]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [coeff_rescale]
  refine (g.norm_coeff_smul_sub_rescale_add_two_le (norm_pow _ _).le ?_).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hD k hk hn))
  exact TauCeti.norm_natCast_prime_le_norm_natCast_mul_succ_of_lt_sq (K := K) (Nat.succ_pos k) hn

/-- In the ramified-prime case `‖π‖² = ‖p‖`, coefficients of `pg(z) - g(πz)` below degree `p`
are bounded by `‖π‖`. The degree-two term uses the separate bound on the quadratic coefficient;
for larger degrees the denominators are prime to `p`. -/
theorem norm_coeff_prime_smul_sub_rescale_le (g : K⟦X⟧) (hg : X ^ 2 ∣ g) {π : K}
    (hπ : ‖π‖ ^ 2 = ‖(p : K)‖) (h₂ : 2 < p → ‖π‖ * ‖coeff 2 g‖ ≤ 1)
    (hD : ∀ k, 0 < k → k + 2 < p → ‖coeff k (derivative (derivative g))‖ ≤ 1)
    {n : ℕ} (hn : n < p) :
    ‖coeff n ((p : K) • g - rescale π g)‖ ≤ ‖π‖ := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hp : p.Prime := Fact.out
  have hπ₁ : ‖π‖ ≤ 1 := by
    have hb := IsUltrametricDist.norm_natCast_le_one K p
    nlinarith [norm_nonneg π]
  by_cases hn₂ : n < 2
  · simp [coeff_rescale, X_pow_dvd_iff.mp hg n hn₂]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · have hb : ‖(p : K) - π ^ 2‖ ≤ ‖π‖ ^ 2 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hπ.ge ?_)
      rw [norm_neg, norm_pow]
    simp only [zero_add, map_sub, coeff_smul, coeff_rescale, smul_eq_mul, ← sub_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (by
      simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left (h₂ hn) (norm_nonneg π))
  refine (g.norm_coeff_smul_sub_rescale_add_two_le hπ.ge ?_).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hD k hk hn))
  rw [TauCeti.norm_natCast_eq_norm_padic (p := p), Nat.cast_mul, norm_mul,
    Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_of_lt_prime (by omega) (by omega) hp),
    Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_of_lt_prime (by omega) hn hp), mul_one]
  exact hπ₁

end Padic

end PowerSeries
