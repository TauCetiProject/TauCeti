/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.GaussNorm

/-!
# Shifting the distinguished degree of a power series

Using the coefficient shift `PowerSeries.coeff_X_pow_mul` and the Gauss-norm criterion
`TauCeti.PowerSeries.gaussNorm_eq_of_forall_le`,
`TauCeti.PowerSeries.IsDistinguished.X_pow_mul_iff` identifies the distinguished degree
after multiplication by a power of `X`.
-/

public section

namespace TauCeti.PowerSeries

open _root_.PowerSeries

variable {R : Type*} [SeminormedRing R] {c : ℝ} {s : ℕ} {f : PowerSeries R}

/-- At a positive radius `c`, multiplying by `X ^ k` shifts the `IsDistinguished` degree
from `s` to `s + k`. -/
@[simp]
theorem IsDistinguished.X_pow_mul_iff (hc : 0 < c) (k : ℕ) :
    IsDistinguished c (s + k) (X ^ k * f) ↔ IsDistinguished c s f := by
  have hk : 0 < c ^ k := pow_pos hc k
  have hweight (n : ℕ) :
      ‖(X ^ k * f).coeff (n + k)‖ * c ^ (n + k) = (‖f.coeff n‖ * c ^ n) * c ^ k := by
    rw [coeff_X_pow_mul, pow_add, mul_assoc]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hle (n : ℕ) : ‖f.coeff n‖ * c ^ n ≤ ‖f.coeff s‖ * c ^ s := by
      simpa only [← hf.norm_coeff_mul_pow_eq, hweight, mul_le_mul_iff_of_pos_right hk]
        using PowerSeries.le_gaussNorm norm c _ hf.hasGaussNorm (n + k)
    refine ⟨(gaussNorm_eq_of_forall_le hle).symm, fun n hn ↦ ?_⟩
    rw [gaussNorm_eq_of_forall_le hle]
    simpa only [← hf.norm_coeff_mul_pow_eq, hweight, mul_lt_mul_iff_of_pos_right hk]
      using hf.norm_coeff_mul_pow_lt (n + k) (by gcongr)
  · have hle (n : ℕ) :
        ‖(X ^ k * f).coeff n‖ * c ^ n ≤ ‖(X ^ k * f).coeff (s + k)‖ * c ^ (s + k) := by
      by_cases hn : k ≤ n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, (Nat.sub_add_cancel hn).symm⟩
        simpa only [hweight, mul_le_mul_iff_of_pos_right hk, hf.norm_coeff_mul_pow_eq]
          using PowerSeries.le_gaussNorm norm c _ hf.hasGaussNorm m
      · rw [coeff_X_pow_mul', ite_eq_right hn, norm_zero, zero_mul]
        positivity
    refine ⟨(gaussNorm_eq_of_forall_le hle).symm, fun n hn ↦ ?_⟩
    have hkn : k ≤ n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, (Nat.sub_add_cancel hkn).symm⟩
    rw [gaussNorm_eq_of_forall_le hle]
    simpa only [hweight, mul_lt_mul_iff_of_pos_right hk, hf.norm_coeff_mul_pow_eq]
      using hf.norm_coeff_mul_pow_lt m (by omega)

end TauCeti.PowerSeries
