/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import TauCeti.SetTheory.ZFC.Cofinality

/-!
# Cardinal notions relative to a class

A class of sets can regard an ordinal as a cardinal even when the universe has an injection
into a smaller ordinal, if the graph of that injection does not belong to the class. Likewise
regularity and the strong limit property are read relative to the functions in the class.

These notions are inherited by subclasses. In the universe of sets, the relative cardinals are
the initial ordinals, and the relative regular and inaccessible ordinals are the initial ordinals
of regular and inaccessible cardinals, respectively. The relative strong limit condition in the
universe is `2 ^ b.card < a.card` for every `b < a`, which also holds at `a = 0`.

## Main declarations

* `ZFClass.IsCardinalIn`, `ZFClass.IsRegularIn`, `ZFClass.IsStrongLimitIn`,
  `ZFClass.IsInaccessibleIn`: the relative predicates.
* `ZFClass.isCardinalIn_univ_iff`, `ZFClass.isRegularIn_univ_iff`,
  `ZFClass.isStrongLimitIn_univ_iff`, `ZFClass.isInaccessibleIn_univ_iff`: their readings in the
  universe of sets.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12
  (models of set theory).
-/

public section

universe u

open Cardinal Ordinal

namespace ZFClass

variable {C D : ZFClass.{u}} {a : Ordinal.{u}}

/-- An ordinal is a cardinal relative to a class when the class contains no injection from
that ordinal into a smaller ordinal, coded as a graph. -/
@[mk_iff]
structure IsCardinalIn (C : ZFClass.{u}) (a : Ordinal.{u}) : Prop where
  /-- No injection belonging to the class reduces the ordinal to a smaller one. -/
  not_isInjFunc : ∀ b < a, ∀ f ∈ C, ¬ ZFSet.IsInjFunc a.toZFSet b.toZFSet f

/-- An ordinal is regular relative to a class when it is infinite, is a cardinal relative to
the class, and every function in the class into it from a smaller ordinal has bounded range. -/
@[mk_iff]
structure IsRegularIn (C : ZFClass.{u}) (a : Ordinal.{u}) : Prop where
  /-- The ordinal is infinite. -/
  omega0_le : ω ≤ a
  /-- The ordinal is a cardinal relative to the class. -/
  isCardinalIn : IsCardinalIn C a
  /-- Every such graph has an upper bound strictly below the ordinal. -/
  range_bounded : ∀ b < a, ∀ f ∈ C, ZFSet.IsFunc b.toZFSet a.toZFSet f →
    ∃ c < a, ∀ x ∈ b.toZFSet, ∀ y ∈ a.toZFSet, ZFSet.pair x y ∈ f → y ⊆ c.toZFSet

/-- An ordinal has the strong limit property relative to a class when the class contains no
injection from it into the power set of a smaller ordinal. This predicate allows the ordinal
zero. -/
@[mk_iff]
structure IsStrongLimitIn (C : ZFClass.{u}) (a : Ordinal.{u}) : Prop where
  /-- No graph in the class injects the ordinal into the subsets of a smaller ordinal. -/
  not_isInjFunc : ∀ b < a, ∀ f ∈ C, ¬ ZFSet.IsInjFunc a.toZFSet (ZFSet.powerset b.toZFSet) f

/-- An ordinal is inaccessible relative to a class when it is strictly above omega, regular
relative to the class, and has the relative strong limit property. -/
@[mk_iff]
structure IsInaccessibleIn (C : ZFClass.{u}) (a : Ordinal.{u}) : Prop where
  /-- The ordinal is strictly above omega. -/
  omega0_lt : ω < a
  /-- The ordinal is regular relative to the class. -/
  isRegularIn : IsRegularIn C a
  /-- The ordinal has the strong limit property relative to the class. -/
  isStrongLimitIn : IsStrongLimitIn C a

/-- Being a cardinal relative to a class passes to every subclass. -/
theorem IsCardinalIn.mono (h : IsCardinalIn D a) (hCD : C ⊆ D) : IsCardinalIn C a :=
  ⟨fun b hb f hf ↦ h.not_isInjFunc b hb f (hCD hf)⟩

/-- Relative regularity passes to every subclass. -/
theorem IsRegularIn.mono (h : IsRegularIn D a) (hCD : C ⊆ D) : IsRegularIn C a :=
  ⟨h.omega0_le, h.isCardinalIn.mono hCD, fun b hb f hf ↦ h.range_bounded b hb f (hCD hf)⟩

/-- The relative strong limit property passes to every subclass. -/
theorem IsStrongLimitIn.mono (h : IsStrongLimitIn D a) (hCD : C ⊆ D) : IsStrongLimitIn C a :=
  ⟨fun b hb f hf ↦ h.not_isInjFunc b hb f (hCD hf)⟩

/-- Relative inaccessibility passes to every subclass. -/
theorem IsInaccessibleIn.mono (h : IsInaccessibleIn D a) (hCD : C ⊆ D) :
    IsInaccessibleIn C a :=
  ⟨h.omega0_lt, h.isRegularIn.mono hCD, h.isStrongLimitIn.mono hCD⟩

/-- In the universe of sets, the relative cardinals are exactly the initial ordinals. -/
@[simp]
theorem isCardinalIn_univ_iff : IsCardinalIn Set.univ a ↔ a = a.card.ord := by
  constructor
  · intro h
    by_contra hne
    have hb : a.card.ord < a := lt_of_le_of_ne (ord_card_le a) fun he ↦ hne he.symm
    obtain ⟨f, hf⟩ := ZFSet.exists_isInjFunc_iff_card_le.2
      (by simp : ZFSet.card a.toZFSet ≤ ZFSet.card a.card.ord.toZFSet)
    exact h.not_isInjFunc _ hb f (Set.mem_univ _) hf
  · intro he
    refine ⟨fun b hb f _ hf ↦ ?_⟩
    have hlt : b.card < a.card := lt_ord.1 (hb.trans_eq he)
    exact hlt.not_ge (by simpa only [card_toZFSet] using hf.card_le)

/-- Every initial ordinal is a cardinal relative to every class. -/
theorem isCardinalIn_ord (C : ZFClass.{u}) (c : Cardinal.{u}) : IsCardinalIn C c.ord :=
  (isCardinalIn_univ_iff.2 (by rw [card_ord])).mono (Set.subset_univ C)

/-- In the universe of sets, relative regularity means being the initial ordinal of a regular
cardinal. -/
@[simp]
theorem isRegularIn_univ_iff : IsRegularIn Set.univ a ↔ a.card.IsRegular ∧ a = a.card.ord := by
  constructor
  · intro h
    have he := isCardinalIn_univ_iff.1 h.isCardinalIn
    have hω : ℵ₀ ≤ a.card := by rw [← ord_le, ord_aleph0]; exact h.omega0_le
    refine ⟨⟨hω, ?_⟩, he⟩
    by_contra! hlt
    have hlt' : a.cof < a.card := by rwa [← he] at hlt
    have hb : a.cof.ord < a := (ord_lt_ord.2 hlt').trans_le (ord_card_le a)
    obtain ⟨f, hf⟩ := ZFSet.exists_isCofinalFunc_cof a
    obtain ⟨c, hc, hbound⟩ := h.range_bounded _ hb f (Set.mem_univ _) hf.isFunc
    have ha : Order.IsSuccLimit a := by rw [he]; exact isSuccLimit_ord hω
    obtain ⟨x, hx, y, hy, hcy, hxy⟩ :=
      hf.cofinal (c + 1).toZFSet (toZFSet_mem_toZFSet_iff.2 (ha.add_one_lt hc))
    exact (not_le_of_gt (lt_add_one c))
      (toZFSet_subset_toZFSet_iff.1 (hcy.trans (hbound x hx y hy hxy)))
  · rintro ⟨hc, he⟩
    refine ⟨by rw [he, ← ord_aleph0]; exact ord_le_ord.2 hc.aleph0_le,
      isCardinalIn_univ_iff.2 he, fun b hb f _ hf ↦ ?_⟩
    by_contra! hbound
    have hcof : ZFSet.IsCofinalFunc b.toZFSet a.toZFSet f := by
      refine ⟨hf, fun z hz ↦ ?_⟩
      obtain ⟨d, hd, rfl⟩ := mem_toZFSet_iff.1 hz
      obtain ⟨x, hx, y, hy, hxy, hnot⟩ := hbound d hd
      exact ⟨x, hx, y, hy, ((ZFSet.isOrdinal_toZFSet a).mem hy).subset_total
        (ZFSet.isOrdinal_toZFSet d) |>.resolve_left hnot, hxy⟩
    have hlt : b.card < a.card := lt_ord.1 (hb.trans_eq he)
    have hle := hcof.cof_le_card
    rw [he, hc.cof_ord, card_toZFSet] at hle
    exact hlt.not_ge hle

/-- A regular cardinal of the universe is regular relative to every class. -/
theorem isRegularIn_ord (C : ZFClass.{u}) {c : Cardinal.{u}} (hc : c.IsRegular) :
    IsRegularIn C c.ord :=
  (isRegularIn_univ_iff.2 (by simp [hc])).mono (Set.subset_univ C)

/-- In the universe of sets the relative strong limit condition is the cardinal inequality
against the power of every smaller ordinal's cardinality. -/
@[simp]
theorem isStrongLimitIn_univ_iff :
    IsStrongLimitIn Set.univ a ↔ ∀ b < a, 2 ^ b.card < a.card := by
  constructor
  · intro h b hb
    by_contra! hle
    obtain ⟨f, hf⟩ := ZFSet.exists_isInjFunc_iff_card_le.2
      (by simpa only [ZFSet.card_powerset, card_toZFSet] using hle :
        ZFSet.card a.toZFSet ≤ ZFSet.card (ZFSet.powerset b.toZFSet))
    exact h.not_isInjFunc b hb f (Set.mem_univ _) hf
  · intro h
    refine ⟨fun b hb f _ hf ↦ (h b hb).not_ge ?_⟩
    simpa only [ZFSet.card_powerset, card_toZFSet] using hf.card_le

/-- The initial ordinal of a strong pre-limit cardinal has the relative strong limit property in
every class. -/
theorem isStrongLimitIn_ord (C : ZFClass.{u}) {c : Cardinal.{u}} (hc : c.IsStrongPrelimit) :
    IsStrongLimitIn C c.ord := by
  refine (isStrongLimitIn_univ_iff.2 fun b hb ↦ ?_).mono (Set.subset_univ C)
  simpa only [card_ord] using hc (lt_ord.1 hb)

/-- In the universe of sets the relative inaccessible ordinals are precisely the initial
ordinals of inaccessible cardinals. -/
@[simp]
theorem isInaccessibleIn_univ_iff :
    IsInaccessibleIn Set.univ a ↔ a.card.IsInaccessible ∧ a = a.card.ord := by
  constructor
  · intro h
    obtain ⟨hr, he⟩ := isRegularIn_univ_iff.1 h.isRegularIn
    have hω : ℵ₀ < a.card := by
      rw [← ord_lt_ord, ord_aleph0, ← he]
      exact h.omega0_lt
    refine ⟨isInaccessible_def.2 ⟨hω, hr, ⟨(aleph0_pos.trans hω).ne', fun c hc ↦ ?_⟩⟩, he⟩
    have hb : c.ord < a := (ord_lt_ord.2 hc).trans_eq he.symm
    simpa only [card_ord] using isStrongLimitIn_univ_iff.1 h.isStrongLimitIn c.ord hb
  · rintro ⟨hc, he⟩
    refine ⟨by rw [he, ← ord_aleph0]; exact ord_lt_ord.2 hc.aleph0_lt,
      isRegularIn_univ_iff.2 ⟨hc.isRegular, he⟩, ?_⟩
    rw [he]
    exact isStrongLimitIn_ord Set.univ hc.isStrongLimit.isStrongPrelimit

/-- An inaccessible cardinal of the universe is inaccessible relative to every class. -/
theorem isInaccessibleIn_ord (C : ZFClass.{u}) {c : Cardinal.{u}} (hc : c.IsInaccessible) :
    IsInaccessibleIn C c.ord :=
  (isInaccessibleIn_univ_iff.2 (by simp [hc])).mono (Set.subset_univ C)

end ZFClass
