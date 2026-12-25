/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.GaussNorm

/-!
# Shifting the first and last dominant degrees of a power series

For a power series over a seminormed ring, consider the first and last degrees at which
the weighted coefficient norm attains a positive Gauss norm. At a positive radius `c`,
multiplication by `X ^ k` increases each of these degrees by `k` whenever it exists.
The criteria `TauCeti.PowerSeries.IsLowestDominant.X_pow_mul_iff` and
`TauCeti.PowerSeries.IsDistinguished.X_pow_mul_iff` apply even when several degrees tie.

By the coefficient shift `PowerSeries.coeff_X_pow_mul`, each weighted coefficient norm
acquires a factor of `c ^ k` in its new degree (`PowerSeries.apply_coeff_X_pow_mul_mul_pow`).
At any nonnegative radius, `PowerSeries.gaussNorm_X_pow_mul` gives the same factor
for the Gauss norm, without a boundedness assumption.

## References

* For active indices of power series over valued fields, see M. Lazard,
  *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
-/

public section

namespace TauCeti.PowerSeries

open _root_.PowerSeries

variable {R : Type*} [SeminormedRing R] {c : ℝ} {s : ℕ} {f : PowerSeries R}

/-- At a positive radius `c`, multiplying by `X ^ k` shifts the `IsDistinguished` degree
from `s` to `s + k`. -/
@[simp↓]
theorem IsDistinguished.X_pow_mul_iff (hc : 0 < c) (k : ℕ) :
    IsDistinguished c (s + k) (X ^ k * f) ↔ IsDistinguished c s f := by
  have hk := pow_pos hc k
  have hweight := f.apply_coeff_X_pow_mul_mul_pow norm c k
  have hG := f.gaussNorm_X_pow_mul (v := norm) norm_zero.le (norm_nonneg _) hc.le k
  refine ⟨fun hf ↦ ⟨?_, fun n hn ↦ ?_⟩, fun hf ↦ ⟨?_, fun n hn ↦ ?_⟩⟩
  · simpa only [hG, hweight, mul_left_inj' hk.ne'] using hf.norm_coeff_mul_pow_eq
  · simpa only [hG, hweight, mul_lt_mul_iff_of_pos_right hk]
      using hf.norm_coeff_mul_pow_lt (n + k) (Nat.add_lt_add_right hn k)
  · rw [hG, hweight, hf.norm_coeff_mul_pow_eq]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : k ≤ n)
    rw [hG, hweight]
    exact mul_lt_mul_of_pos_right (hf.norm_coeff_mul_pow_lt m (Nat.lt_of_add_lt_add_right hn)) hk

/-- At a positive radius `c`, multiplication by `X ^ k` shifts the lowest dominant degree
from `s` to `s + k`. -/
@[simp↓]
theorem IsLowestDominant.X_pow_mul_iff (hc : 0 < c) (k : ℕ) :
    IsLowestDominant c (s + k) (X ^ k * f) ↔ IsLowestDominant c s f := by
  have hk := pow_pos hc k
  have hweight := f.apply_coeff_X_pow_mul_mul_pow norm c k
  have hG := f.gaussNorm_X_pow_mul (v := norm) norm_zero.le (norm_nonneg _) hc.le k
  constructor
  · intro hf
    refine ⟨?_, ?_, fun n hn ↦ ?_⟩
    · simpa only [hG, mul_pos_iff_of_pos_right hk] using hf.gaussNorm_pos
    · simpa only [hG, hweight, mul_left_inj' hk.ne']
        using hf.norm_coeff_mul_pow_eq
    · simpa only [hG, hweight, mul_lt_mul_iff_of_pos_right hk]
        using hf.norm_coeff_mul_pow_lt (n + k) (Nat.add_lt_add_right hn k)
  · intro hf
    have hpos := (mul_pos hf.gaussNorm_pos hk).trans_eq hG.symm
    refine ⟨hpos, ?_, fun n hn ↦ ?_⟩
    · rw [hG, hweight, hf.norm_coeff_mul_pow_eq]
    · rcases lt_or_ge n k with hnk | hnk
      · simpa only [X_pow_dvd_iff.mp (dvd_mul_right _ f) n hnk, norm_zero, zero_mul] using hpos
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hnk
        rw [hG, hweight]
        exact mul_lt_mul_of_pos_right
          (hf.norm_coeff_mul_pow_lt m (Nat.lt_of_add_lt_add_right hn)) hk

end TauCeti.PowerSeries
