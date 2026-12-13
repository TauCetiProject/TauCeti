/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# A finite family in a semigroup with total divisibility has a member dividing all others

In a semigroup with total divisibility, for instance a valuation ring or the `p`-adic integers,
any two elements are comparable for divisibility. Consequently a finite nonempty family of elements
has a member that divides every member of the family: the divisibility preorder restricted to the
family is total, and a finite nonempty totally preordered set has a least element.

This is what picks, in a vector with entries in a discrete valuation ring, a coordinate of
minimal valuation, which then divides all the other coordinates.

## Main results

* `TauCeti.PreValuationRing.exists_mem_forall_dvd`: a finite nonempty family in a semigroup
  with total divisibility has a member dividing every member.
* `TauCeti.PreValuationRing.exists_forall_dvd`: the same for a family indexed by a finite nonempty
  type.
* `TauCeti.ValuationRing.exists_ne_zero_forall_isInteger_div`: over the fraction field of a
  valuation ring, a nonzero finite family `x` has a nonzero member `x j` such that every quotient
  `x i / x j` is integral.
-/

public section

namespace TauCeti

namespace PreValuationRing

variable {R : Type*} [Semigroup R] [PreValuationRing R] {ι : Type*}

/-- In a semigroup with total divisibility, a finite nonempty family has a member dividing every
member of the family. -/
theorem exists_mem_forall_dvd {s : Finset ι} (hs : s.Nonempty) (f : ι → R) :
    ∃ i ∈ s, ∀ j ∈ s, f i ∣ f j := by
  -- Totality makes divisibility reflexive, although `R` need not have a unit.
  have hrefl (x : R) : x ∣ x := (ValuationRing.dvd_total x x).elim id id
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hrefl (f a)
  | cons a s _ _ ih =>
    obtain ⟨i, hi, hfi⟩ := ih
    simp only [Finset.exists_mem_cons, Finset.forall_mem_cons]
    rcases ValuationRing.dvd_total (f a) (f i) with h | h
    · exact .inl ⟨hrefl (f a), fun j hj ↦ h.trans (hfi j hj)⟩
    · exact .inr ⟨i, hi, h, hfi⟩

/-- In a semigroup with total divisibility, a family indexed by a finite nonempty type has a
member dividing every member of the family. -/
theorem exists_forall_dvd [Finite ι] [Nonempty ι] (f : ι → R) : ∃ i, ∀ j, f i ∣ f j := by
  cases nonempty_fintype ι
  obtain ⟨i, -, h⟩ := exists_mem_forall_dvd Finset.univ_nonempty f
  exact ⟨i, fun j ↦ h j (Finset.mem_univ j)⟩

end PreValuationRing

namespace ValuationRing

variable {R K : Type*} [CommRing R] [IsDomain R] [_root_.ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Finite ι]

/-- Over the fraction field of a valuation ring, a nonzero finite family `x` has a nonzero member
`x j` such that every quotient `x i / x j` is integral. -/
theorem exists_ne_zero_forall_isInteger_div {x : ι → K} (hx : x ≠ 0) :
    ∃ j, x j ≠ 0 ∧ ∀ i, IsLocalization.IsInteger R (x i / x j) := by
  let v := _root_.ValuationRing.valuation R K
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨k⟩
  -- A member of largest value divides every member.
  obtain ⟨j, hj⟩ := Finite.exists_max fun i ↦ v (x i)
  have hj0 : x j ≠ 0 := by
    rintro h0
    have hkj := hj k
    rw [h0, map_zero] at hkj
    exact hk (v.zero_iff.mp (le_antisymm hkj zero_le))
  refine ⟨j, hj0, fun i ↦ (_root_.ValuationRing.mem_integer_iff R K _).mp ?_⟩
  rw [Valuation.mem_integer_iff, map_div₀]
  exact div_le_one_of_le₀ (hj i) zero_le

end ValuationRing

end TauCeti
