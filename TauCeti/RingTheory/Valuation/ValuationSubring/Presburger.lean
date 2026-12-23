/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Algebra.Order.Group.Presburger
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Valuation subrings whose value group is a `ℤ`-group

Let `A` be a valuation subring of a field `K`, and `ϖ ≠ 0` an element with the largest value of
`A` below `1`, for instance a generator of a principal maximal ideal. Then `|ϖ⁻¹|` is the least
element greater than `1` of the value group, and the value group of `A` is a `ℤ`-group exactly
when, for every `n > 0`, every nonzero `r ∈ K` has `|r ϖ ^ k| = |t ^ n|` for some `k < n` and
some `t ∈ K`: every value is `|ϖ| ^ (-k)` times an `n`-th power.

This turns the `ℤ`-group condition on the value group into a statement about elements of `K`, which
can be compared along an extension of valued fields.

## Main results

* `ValuationSubring.isLeast_mk0_valuation_inv`: `|ϖ⁻¹|` is the least element greater than `1` of
  the value group.
* `ValuationSubring.isPresburgerGroup_valueGroup_units_iff`: the value group is a `ℤ`-group if
  and only if every value is `|ϖ| ^ (-k)` times an `n`-th power, with `k < n`.
-/

public section

namespace ValuationSubring

variable {K : Type*} [Field K] {A : ValuationSubring K} {ϖ : K}

/-- If `ϖ ≠ 0` has the largest value of `A` below `1`, then `|ϖ⁻¹|` is the least element greater
than `1` of the value group of `A`. -/
theorem isLeast_mk0_valuation_inv (hϖ0 : ϖ ≠ 0) (hϖ1 : A.valuation ϖ < 1)
    (hgap : ∀ a : K, A.valuation a < 1 → A.valuation a ≤ A.valuation ϖ) :
    IsLeast {γ : A.ValueGroupˣ | 1 < γ}
      (Units.mk0 (A.valuation ϖ⁻¹) (by simpa using hϖ0)) := by
  have hϖ0' : 0 < A.valuation ϖ := (Valuation.pos_iff _).mpr hϖ0
  refine ⟨?_, fun γ hγ ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, ← Units.val_lt_val, Units.val_one, Units.val_mk0, map_inv₀]
    exact one_lt_inv₀ hϖ0' |>.mpr hϖ1
  · obtain ⟨a, ha0, rfl⟩ := exists_mk0_valuation_eq γ
    rw [Set.mem_ofPred_eq, ← Units.val_lt_val, Units.val_one, Units.val_mk0] at hγ
    rw [← Units.val_le_val, Units.val_mk0, Units.val_mk0, map_inv₀]
    have h := hgap a⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hγ)
    rw [map_inv₀] at h
    exact (inv_le_comm₀ (zero_lt_one.trans hγ) hϖ0').mp h

/-- **The `ℤ`-group condition in terms of elements.** Let `ϖ ≠ 0` have the largest value of `A`
below `1`. Then the value group of `A` is a `ℤ`-group if and only if, for every `n > 0`, every
nonzero `r ∈ K` has `|r ϖ ^ k| = |t ^ n|` for some `k < n` and some `t ∈ K`. -/
theorem isPresburgerGroup_valueGroup_units_iff (hϖ0 : ϖ ≠ 0) (hϖ1 : A.valuation ϖ < 1)
    (hgap : ∀ a : K, A.valuation a < 1 → A.valuation a ≤ A.valuation ϖ) :
    TauCeti.IsPresburgerGroup A.ValueGroupˣ ↔ ∀ n : ℕ, 0 < n → ∀ r : K, r ≠ 0 →
      ∃ k < n, ∃ t : K, A.valuation (r * ϖ ^ k) = A.valuation (t ^ n) := by
  have hϖ0' : A.valuation ϖ ≠ 0 := (Valuation.ne_zero_iff _).mpr hϖ0
  rw [TauCeti.isPresburgerGroup_iff_of_isLeast (isLeast_mk0_valuation_inv hϖ0 hϖ1 hgap)]
  refine forall₂_congr fun n _ ↦ ⟨fun h r hr ↦ ?_, fun h γ ↦ ?_⟩
  · obtain ⟨k, hk, δ, hδ⟩ := h (Units.mk0 (A.valuation r) (by simpa using hr))
    obtain ⟨t, ht0, rfl⟩ := exists_mk0_valuation_eq δ
    refine ⟨k, hk, t, ?_⟩
    have hv := congrArg Units.val hδ
    simp only [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val, map_inv₀] at hv
    rw [map_mul, map_pow, map_pow, hv, inv_pow, mul_comm _ (A.valuation t ^ n), mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hϖ0'), mul_one]
  · obtain ⟨r, hr, rfl⟩ := exists_mk0_valuation_eq γ
    obtain ⟨k, hk, t, ht⟩ := h r hr
    have ht0 : A.valuation t ≠ 0 := fun h0 ↦ by
      rw [map_pow, h0, zero_pow (Nat.pos_iff_ne_zero.mp ‹0 < n›), map_mul,
        mul_eq_zero, map_pow] at ht
      exact ht.elim ((Valuation.ne_zero_iff _).mpr hr) (pow_ne_zero _ hϖ0')
    refine ⟨k, hk, Units.mk0 (A.valuation t) ht0, Units.ext ?_⟩
    simp only [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val, map_inv₀]
    rw [← map_pow, ← ht, map_mul, map_pow, inv_pow, mul_comm, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hϖ0'), mul_one]

end ValuationSubring
