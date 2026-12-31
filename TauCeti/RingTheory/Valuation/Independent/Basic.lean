/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Independent valuation subrings

Two valuation subrings `A` and `B` of a field `K` are *independent* when no valuation subring other
than `K` itself contains both. In the order on `ValuationSubring K` this is Mathlib's
`Codisjoint A B`, so no new predicate is introduced here. Two valuations are independent when their
valuation subrings are.

## Main results

* `ValuationSubring.codisjoint_iff_forall_exists_mul_eq`: `A` and `B` are independent exactly when
  every element of `K` is a product `a * b` with `a ∈ A` and `b ∈ B`.
* `ValuationSubring.codisjoint_of_not_le`: a valuation subring of rank at most one is independent
  of every valuation subring that it does not contain.
* `Valuation.exists_map_le_and_le_map_of_codisjoint`: for independent valuations there are elements
  that are small for one and large for the other.

## References

* A. J. Engler, A. Prestel, *Valued Fields*, Springer, 2005, Section 2.3.
-/

public section

namespace ValuationSubring

variable {K : Type*} [Field K] {A B : ValuationSubring K}

/-- Two valuation subrings of `K` are independent exactly when every element of `K` is a product
of an element of the first and an element of the second. -/
theorem codisjoint_iff_forall_exists_mul_eq :
    Codisjoint A B ↔ ∀ x : K, ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  simp_rw [codisjoint_iff, SetLike.ext_iff, mem_sup_iff, mem_top, iff_true]

/-- A valuation subring `A` of rank at most one is independent of every valuation subring that it
does not contain. In particular distinct valuation subrings of rank one are independent. -/
theorem codisjoint_of_not_le [Ring.KrullDimLE 1 A] (h : ¬B ≤ A) : Codisjoint A B := by
  rcases eq_self_or_eq_top_of_le (le_sup_left : A ≤ A ⊔ B) with h' | h'
  · exact absurd (h'.symm ▸ le_sup_right) h
  · exact codisjoint_iff.mpr h'

end ValuationSubring

namespace Valuation

variable {K Γ₀ Γ₁ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₁]

/-- For independent valuations `v` and `w` there is an element whose value is at most a prescribed
nonzero value for `v`, and at least a prescribed value for `w`. -/
theorem exists_map_le_and_le_map_of_codisjoint {v : Valuation K Γ₀} {w : Valuation K Γ₁}
    (h : Codisjoint v.valuationSubring w.valuationSubring) {b : K} (hb : b ≠ 0) (c : K) :
    ∃ y, v y ≤ v b ∧ w c ≤ w y := by
  obtain ⟨s, hs, t, ht, hst⟩ :=
    ValuationSubring.codisjoint_iff_forall_exists_mul_eq.mp h (c / b)
  rw [mem_valuationSubring_iff] at hs ht
  have hc : c = b * s * t := by rw [mul_assoc, hst, mul_div_cancel₀ _ hb]
  refine ⟨b * s, ?_, ?_⟩
  · simpa using mul_le_mul_right hs (v b)
  · rw [hc, map_mul]
    exact mul_le_of_le_one_right' ht

end Valuation
