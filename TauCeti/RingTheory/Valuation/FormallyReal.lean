/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Ideal.RealRadical

/-!
# Valuations with formally real residue field

If the residue field of a valuation is formally real, then a sum of squares of integral elements is
in the maximal ideal only if each of the elements is.

The residue field is that of `v.valuationSubring`.

## Main result

* `Valuation.lt_one_of_sum_mul_self_lt_one`: this statement.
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
  have hreal : (IsLocalRing.maximalIdeal v.valuationSubring).IsReal :=
    (Ideal.isReal_iff_isFormallyReal_quotient _).2 ‹_›
  refine v.mem_maximalIdeal_iff.1 <| hreal.mem_of_sq_add_mem (a := g ⟨i, hi⟩)
    (.sum_mul_self (Finset.univ.erase ⟨i, hi⟩) g) ?_
  rw [sq, Finset.add_sum_erase _ (fun j ↦ g j * g j) (Finset.mem_univ _)]
  exact v.mem_maximalIdeal_iff.2 hval

end Valuation
