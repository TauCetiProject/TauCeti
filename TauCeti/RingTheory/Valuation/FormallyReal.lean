/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.BigOperators.Field
import TauCeti.RingTheory.Ideal.RealRadical

/-!
# Valuations with formally real residue field

If the residue field of a valuation is formally real, then a sum of squares has value less than `1`
only if each of the elements squared does.

The residue field is that of `v.valuationSubring`.

## Main result

* `Valuation.lt_one_of_sum_mul_self_lt_one`: this statement.
-/

public section

namespace Valuation

variable {K Γ₀ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- The case of integral elements of `Valuation.lt_one_of_sum_mul_self_lt_one`. -/
private theorem lt_one_of_sum_mul_self_lt_one_of_le_one
    [IsFormallyReal (IsLocalRing.ResidueField v.valuationSubring)] {s : Finset ι} {f : ι → K}
    (hf : ∀ i ∈ s, v (f i) ≤ 1) (h : v (∑ i ∈ s, f i * f i) < 1) {i : ι} (hi : i ∈ s) :
    v (f i) < 1 := by
  classical
  let g (j : s) : v.valuationSubring := ⟨f j, (v.mem_valuationSubring_iff _).2 (hf j j.property)⟩
  have hval : v ((∑ j, g j * g j : v.valuationSubring) : K) < 1 := by
    convert h using 2
    simp [g, Finset.sum_attach s fun j ↦ f j * f j]
  have hreal : (IsLocalRing.maximalIdeal v.valuationSubring).IsReal :=
    (Ideal.isReal_iff_isFormallyReal_quotient _).2 ‹_›
  refine v.mem_maximalIdeal_iff.1 <| hreal.mem_of_sq_add_mem (a := g ⟨i, hi⟩)
    (.sum_mul_self (Finset.univ.erase ⟨i, hi⟩) g) ?_
  rw [sq, Finset.add_sum_erase _ (fun j ↦ g j * g j) (Finset.mem_univ _)]
  exact v.mem_maximalIdeal_iff.2 hval

/-- Over a valued field with formally real residue field, a sum of squares has value less than `1`
only if each of the elements squared does. The elements are not assumed to be integral. -/
theorem lt_one_of_sum_mul_self_lt_one
    [IsFormallyReal (IsLocalRing.ResidueField v.valuationSubring)] {s : Finset ι} {f : ι → K}
    (h : v (∑ i ∈ s, f i * f i) < 1) {i : ι} (hi : i ∈ s) : v (f i) < 1 := by
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun j ↦ v (f j)) ⟨i, hi⟩
  refine (hmax i hi).trans_lt (not_le.1 fun h1 ↦ ?_)
  -- Now the largest value `v (f m)` is at least `1`. Divide all elements by `f m`.
  have hm0 : f m ≠ 0 := fun h0 ↦ by simp [h0] at h1
  have hle (j : ι) (hj : j ∈ s) : v (f j / f m) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hmax j hj) zero_le
  have hsum : v (∑ j ∈ s, f j / f m * (f j / f m)) < 1 := by
    simp only [div_mul_div_comm, ← Finset.sum_div]
    rw [map_div₀, map_mul]
    exact (div_le_of_le_mul₀ zero_le zero_le
      (le_mul_of_one_le_right' (one_le_mul h1 h1))).trans_lt h
  have hlt := v.lt_one_of_sum_mul_self_lt_one_of_le_one hle hsum hm
  rw [div_self hm0, map_one] at hlt
  exact hlt.false

end Valuation
