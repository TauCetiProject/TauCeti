/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Ring.Semireal.Basic
import TauCeti.Algebra.Ring.IsFormallyReal

/-!
# Valuations with formally real residue field

If the residue field of a valuation is formally real, then a sum of squares of integral elements is
in the maximal ideal only if each of the elements is. If the residue field has characteristic zero,
then no nonzero integer is in the maximal ideal.

## Main results

* `Valuation.valuationSubring.residue_eq_zero_iff_valuation_lt_one`: the maximal ideal in terms of
  the valuation.
* `Valuation.lt_one_of_sum_mul_self_lt_one`: the statement on sums of squares.
* `Valuation.eq_zero_of_intCast_lt_one`: the statement on integers.
-/

public section

namespace Valuation

variable {K Γ₀ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- An element of the valuation subring vanishes in the residue field if and only if its value is
less than `1`. For `v.integer` this is `Valuation.integer.residue_eq_zero_iff_valuation_lt_one`. -/
theorem valuationSubring.residue_eq_zero_iff_valuation_lt_one (x : v.valuationSubring) :
    IsLocalRing.residue _ x = 0 ↔ v (x : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]

/-- Over a valued field with formally real residue field, a sum of squares of integral elements is
in the maximal ideal only if each of the elements is. -/
theorem lt_one_of_sum_mul_self_lt_one
    [IsFormallyReal (IsLocalRing.ResidueField v.valuationSubring)] {s : Finset ι} {f : ι → K}
    (hf : ∀ i ∈ s, v (f i) ≤ 1) (h : v (∑ i ∈ s, f i * f i) < 1) {i : ι} (hi : i ∈ s) :
    v (f i) < 1 := by
  classical
  let g (j : s) : v.valuationSubring := ⟨f j, (v.mem_valuationSubring_iff _).2 (hf j j.property)⟩
  have hsum : IsLocalRing.residue _ (∑ j, g j * g j) = 0 := by
    rw [valuationSubring.residue_eq_zero_iff_valuation_lt_one]
    convert h using 2
    simp [g, Finset.sum_attach s fun j ↦ f j * f j]
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨i, hi⟩)] at hsum
  simp only [map_mul] at hsum
  exact (valuationSubring.residue_eq_zero_iff_valuation_lt_one v (g ⟨i, hi⟩)).1
    (IsFormallyReal.eq_zero_of_mul_self_add (.sum_mul_self _ _) hsum)

/-- If the residue field has characteristic zero, then no nonzero integer is in the maximal
ideal. -/
theorem eq_zero_of_intCast_lt_one [CharZero (IsLocalRing.ResidueField v.valuationSubring)] {n : ℤ}
    (h : v (n : K) < 1) : n = 0 := by
  have h0 := (valuationSubring.residue_eq_zero_iff_valuation_lt_one v (n : v.valuationSubring)).2
    (by simpa using h)
  rwa [map_intCast, Int.cast_eq_zero] at h0

end Valuation
