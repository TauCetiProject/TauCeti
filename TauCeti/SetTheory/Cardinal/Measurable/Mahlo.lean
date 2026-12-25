/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Cardinal.Measurable.Normal
import TauCeti.SetTheory.Cardinal.Cofinality.Club
import TauCeti.SetTheory.Cardinal.Inaccessible

/-!
# Mahlo cardinals

An inaccessible cardinal `κ` is Mahlo when the regular cardinals below it form a stationary set.
The inaccessible cardinals below a Mahlo cardinal `κ` then also form a stationary set, since the
cardinals below `κ` closed under exponentiation `x ↦ 2 ^ x` contain a closed unbounded set; in
particular there are `κ` of them. A measurable cardinal is Mahlo, because the regular cardinals
below it belong to every normal ultrafilter on it.

As elsewhere in this directory, a subset of `κ` is a set in the well-order `κ.ord.ToType`, and an
element `a` of it is a cardinal when the ordinal `a.toOrd` is `c.ord` for a cardinal `c`.

## Main definitions

* `Cardinal.IsMahlo`: Mahlo cardinals.

## Main results

* `Cardinal.IsMahlo.isStationary_setOf_isInaccessible`: the inaccessible cardinals below a Mahlo
  cardinal are stationary.
* `Cardinal.IsMahlo.mk_setOf_isInaccessible`: there are `κ` inaccessible cardinals below a Mahlo
  cardinal `κ`.
* `Cardinal.IsMeasurable.isMahlo`: measurable cardinals are Mahlo.

## References

* T. Jech, *Set Theory*, Chapters 8 and 10.
* A. Kanamori, *The Higher Infinite*, §§1 and 5.
-/

public section

open Cardinal Set

universe u

namespace Cardinal

variable {κ : Cardinal.{u}}

/-- A Mahlo cardinal is an inaccessible cardinal below which the regular cardinals form a
stationary set. -/
@[mk_iff]
structure IsMahlo (κ : Cardinal.{u}) : Prop where
  /-- A Mahlo cardinal is inaccessible. -/
  isInaccessible : κ.IsInaccessible
  /-- The regular cardinals below a Mahlo cardinal form a stationary set. -/
  isStationary_setOf_isRegular : IsStationary
    {a : κ.ord.ToType | ∃ c : Cardinal.{u}, c.IsRegular ∧ (a.toOrd : Ordinal) = c.ord}

/-- The inaccessible cardinals below a Mahlo cardinal form a stationary set. -/
theorem IsMahlo.isStationary_setOf_isInaccessible (h : κ.IsMahlo) : IsStationary
    {a : κ.ord.ToType | ∃ c : Cardinal.{u}, c.IsInaccessible ∧ (a.toOrd : Ordinal) = c.ord} := by
  have hκ := h.isInaccessible
  have := hκ.isRegular.isRegularCardinalOrder_toType
  have := noMaxOrder hκ.aleph0_lt.le
  have hcof : Order.cof κ.ord.ToType ≠ ℵ₀ := by simpa using hκ.aleph0_lt.ne'
  obtain ⟨f, hf⟩ := hκ.isStrongLimit.exists_forall_isInaccessible hκ.aleph0_lt
  refine (h.isStationary_setOf_isRegular.inter_isClub hcof
    (IsClub.diag hcof fun b ↦ isClub_Ioi (f b))).mono ?_
  rintro a ⟨⟨c, hc, hac⟩, ha⟩
  exact ⟨c, hf a ha c hc hac, hac⟩

/-- There are `κ` inaccessible cardinals below a Mahlo cardinal `κ`. -/
theorem IsMahlo.mk_setOf_isInaccessible (h : κ.IsMahlo) :
    #{a : κ.ord.ToType | ∃ c : Cardinal.{u}, c.IsInaccessible ∧ (a.toOrd : Ordinal) = c.ord} =
      κ := by
  refine ((mk_set_le _).trans_eq (by simp)).antisymm ?_
  simpa [h.isInaccessible.isRegular.cof_ord] using
    Order.cof_le h.isStationary_setOf_isInaccessible.isCofinal

/-- **A measurable cardinal is Mahlo.** -/
theorem IsMeasurable.isMahlo (h : κ.IsMeasurable) : κ.IsMahlo := by
  obtain ⟨U, hU⟩ := h.exists_isNormal
  exact ⟨h.isInaccessible, hU.isStationary_of_mem hU.eventually_isRegular⟩

end Cardinal
