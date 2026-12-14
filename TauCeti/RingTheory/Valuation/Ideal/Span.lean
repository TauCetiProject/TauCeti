/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Elements of a span in a ring with total divisibility

In a commutative semiring in which any two elements are comparable for divisibility
(`PreValuationRing`, for instance a valuation ring), the ideal spanned by a nonempty set `s`
consists of the multiples of members of `s`: each of its elements is divisible by some member
of `s`.

## Main results

* `Ideal.exists_mem_dvd_of_mem_span`: over a commutative semiring with total divisibility, each
  element of the ideal spanned by a nonempty set `s` is divisible by a member of `s`.
-/

public section

namespace Ideal

/-- Over a commutative semiring with total divisibility, for instance a valuation ring, every
element of the ideal spanned by a nonempty set `s` is divisible by some member of `s`. -/
theorem exists_mem_dvd_of_mem_span {R : Type*} [CommSemiring R] [PreValuationRing R]
    {s : Set R} (hs : s.Nonempty) {x : R} (hx : x ∈ span s) : ∃ y ∈ s, y ∣ x := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨y, hy, dvd_rfl⟩
  | zero =>
    obtain ⟨y, hy⟩ := hs
    exact ⟨y, hy, dvd_zero y⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy, hya⟩ := ha
    obtain ⟨w, hw, hwb⟩ := hb
    rcases ValuationRing.dvd_total y w with h | h
    · exact ⟨y, hy, dvd_add hya (h.trans hwb)⟩
    · exact ⟨w, hw, dvd_add (h.trans hya) hwb⟩
  | smul r a _ ha =>
    obtain ⟨y, hy, hya⟩ := ha
    exact ⟨y, hy, hya.mul_left r⟩

end Ideal
