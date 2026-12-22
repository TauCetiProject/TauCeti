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
import TauCeti.RingTheory.Valuation.Integers

/-!
# Valuations with formally real residue field

If the residue field of a valuation is formally real, then a sum of squares of integral elements is
in the maximal ideal only if each of the elements is. If the residue field has characteristic zero,
then no nonzero integer is in the maximal ideal.

The residue field is that of `v.valuationSubring`. This ring and `v.integer` are the same by
definition, so the proofs apply `Valuation.integer.residue_eq_zero_iff_valuation_lt_one` to its
elements.

## Main results

* `Valuation.lt_one_of_sum_mul_self_lt_one`: the statement on sums of squares.
* `Valuation.eq_zero_of_intCast_lt_one`: the statement on integers.
-/

public section

namespace Valuation

variable {K Γ₀ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- Over a valued field with formally real residue field, a sum of squares of integral elements is
in the maximal ideal only if each of the elements is. -/
theorem lt_one_of_sum_mul_self_lt_one
    [IsFormallyReal (IsLocalRing.ResidueField v.valuationSubring)] {s : Finset ι} {f : ι → K}
    (hf : ∀ i ∈ s, v (f i) ≤ 1) (h : v (∑ i ∈ s, f i * f i) < 1) {i : ι} (hi : i ∈ s) :
    v (f i) < 1 := by
  classical
  let g (j : s) : v.valuationSubring := ⟨f j, (v.mem_valuationSubring_iff _).2 (hf j j.property)⟩
  have hval : v ((∑ j, g j * g j : v.valuationSubring) : K) < 1 := by
    convert h using 2
    simp [g, Finset.sum_attach s fun j ↦ f j * f j]
  have hsum : IsLocalRing.residue v.valuationSubring (∑ j, g j * g j) = 0 :=
    (integer.residue_eq_zero_iff_valuation_lt_one v).2 hval
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨i, hi⟩)] at hsum
  simp only [map_mul] at hsum
  exact (integer.residue_eq_zero_iff_valuation_lt_one v (a := g ⟨i, hi⟩)).1
    (IsFormallyReal.eq_zero_of_mul_self_add (.sum_mul_self _ _) hsum)

/-- If the residue field has characteristic zero, then no nonzero integer is in the maximal
ideal. -/
theorem eq_zero_of_intCast_lt_one [CharZero (IsLocalRing.ResidueField v.valuationSubring)] {n : ℤ}
    (h : v (n : K) < 1) : n = 0 := by
  have hval : v ((n : v.valuationSubring) : K) < 1 := by simpa using h
  have h0 : IsLocalRing.residue v.valuationSubring n = 0 :=
    (integer.residue_eq_zero_iff_valuation_lt_one v).2 hval
  rwa [map_intCast, Int.cast_eq_zero] at h0

end Valuation
