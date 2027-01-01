/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Class
public import Mathlib.SetTheory.ZFC.Ordinal
import TauCeti.SetTheory.ZFC.Basic

/-!
# Transitive classes of sets

A class of sets, in Mathlib's sense `ZFClass = Set ZFSet`, is *transitive* when every member of a
member of the class is a member of the class. This extends Mathlib's `ZFSet.IsTransitive` from
sets to arbitrary classes: a set `x` is transitive exactly when the class `(x : Set ZFSet)` of its
members is (`ZFClass.isTransitive_coe`). Transitive classes, with the membership they inherit, are
the structures in which formulas of set theory are compared with their reading in the universe:
quantifiers bounded by an element of a transitive class range over the same sets in the class and
in the universe.

The universe, the empty class and the class of all ordinals are transitive, and transitivity is
preserved by arbitrary unions and intersections. A nonempty transitive class contains the empty
set, since a member of the class that is minimal for membership has no members.

## Main declarations

* `ZFClass.IsTransitive`: a class containing every member of each of its members.
* `ZFClass.isTransitive_iff_coe_subset`: `C` is transitive exactly when it includes the class of
  members of each of its members.
* `ZFClass.isTransitive_coe`: a set is transitive exactly when the class of its members is.
* `ZFClass.isTransitive_univ`, `ZFClass.isTransitive_empty`, `ZFClass.isTransitive_setOf_isOrdinal`:
  the universe, the empty class and the class of ordinals are transitive.
* `ZFClass.IsTransitive.union`, `ZFClass.IsTransitive.inter`, `ZFClass.isTransitive_iUnion`,
  `ZFClass.isTransitive_iInter`, `ZFClass.isTransitive_sUnion`, `ZFClass.isTransitive_sInter`:
  unions and intersections of transitive classes are transitive.
* `ZFClass.IsTransitive.empty_mem`: a nonempty transitive class contains the empty set.
* `ZFClass.IsTransitive.isLowerSet_ordinals`: the ordinals in a transitive class form a lower set.
* `ZFClass.IsTransitive.toZFSet_mem_of_lt_rank`: a transitive class containing a von Neumann
  ordinal contains all smaller von Neumann ordinals.
* `ZFClass.IsTransitive.mem_of_pair_mem_left`, `ZFClass.IsTransitive.mem_of_pair_mem_right`:
  entries of an ordered pair in a transitive class belong to it.
* `ZFClass.IsTransitive.exists_mem_class_iff`, `ZFClass.IsTransitive.exists_pair_right_iff`:
  bounded existential quantifiers over elements of a member or second entries of pairs in a member
  of a transitive class agree with unbounded quantifiers in the universe.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12
  (transitive models).
-/

public section

universe u

namespace ZFClass

variable {C D : ZFClass.{u}} {x y : ZFSet.{u}}

/-- A class of sets is *transitive* when every member of a member of the class is a member of the
class. For the class of members of a set this is `ZFSet.IsTransitive` (`ZFClass.isTransitive_coe`).
-/
def IsTransitive (C : ZFClass.{u}) : Prop :=
  ∀ x ∈ C, ∀ y ∈ x, y ∈ C

/-- A member of a member of a transitive class is a member of the class. -/
theorem IsTransitive.mem_trans (hC : C.IsTransitive) (hy : y ∈ x) (hx : x ∈ C) : y ∈ C :=
  hC x hx y hy

/-- A class is transitive exactly when it includes the class of members of each of its members. -/
theorem isTransitive_iff_coe_subset : C.IsTransitive ↔ ∀ x ∈ C, (x : Set ZFSet.{u}) ⊆ C :=
  Iff.rfl

/-- The class of members of a member of a transitive class is included in the class. -/
theorem IsTransitive.coe_subset (hC : C.IsTransitive) (hx : x ∈ C) : (x : Set ZFSet.{u}) ⊆ C :=
  hC x hx

/-- A set is transitive exactly when the class of its members is transitive. -/
@[simp]
theorem isTransitive_coe : IsTransitive (x : Set ZFSet.{u}) ↔ x.IsTransitive :=
  ⟨fun h _ hy _ hz ↦ h _ hy _ hz, fun h _ hy _ hz ↦ h.mem_trans hz hy⟩

/-- The universe of sets is a transitive class. -/
@[simp]
theorem isTransitive_univ : IsTransitive (Set.univ : ZFClass.{u}) :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- The empty class is transitive. -/
@[simp]
theorem isTransitive_empty : IsTransitive (∅ : ZFClass.{u}) :=
  fun _ hx ↦ hx.elim

/-- The class of all ordinals is transitive: the members of an ordinal are ordinals. By the
Burali-Forti paradox `ZFSet.isOrdinal_notCMem_univ`, it is not the class of members of a set. -/
theorem isTransitive_setOf_isOrdinal : IsTransitive {x : ZFSet.{u} | x.IsOrdinal} :=
  fun _ hx _ hy ↦ ZFSet.IsOrdinal.mem hx hy

/-- The union of two transitive classes is transitive. -/
protected theorem IsTransitive.union (hC : C.IsTransitive) (hD : D.IsTransitive) :
    (C ∪ D).IsTransitive := by
  rintro x (hx | hx) y hy
  exacts [Or.inl (hC.mem_trans hy hx), Or.inr (hD.mem_trans hy hx)]

/-- The intersection of two transitive classes is transitive. -/
protected theorem IsTransitive.inter (hC : C.IsTransitive) (hD : D.IsTransitive) :
    (C ∩ D).IsTransitive :=
  fun _ hx _ hy ↦ ⟨hC.mem_trans hy hx.1, hD.mem_trans hy hx.2⟩

/-- The union of a family of transitive classes is transitive. -/
theorem isTransitive_iUnion {ι : Sort*} {C : ι → ZFClass.{u}} (hC : ∀ i, (C i).IsTransitive) :
    IsTransitive (⋃ i, C i) := by
  intro x hx y hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨i, (hC i).mem_trans hy hi⟩

/-- The intersection of a family of transitive classes is transitive. -/
theorem isTransitive_iInter {ι : Sort*} {C : ι → ZFClass.{u}} (hC : ∀ i, (C i).IsTransitive) :
    IsTransitive (⋂ i, C i) :=
  fun _ hx _ hy ↦ Set.mem_iInter.2 fun i ↦ (hC i).mem_trans hy (Set.mem_iInter.1 hx i)

/-- The union of a collection of transitive classes is transitive. -/
theorem isTransitive_sUnion {S : Set ZFClass.{u}} (hS : ∀ C ∈ S, IsTransitive C) :
    IsTransitive (⋃₀ S) := by
  rw [Set.sUnion_eq_biUnion]
  exact isTransitive_iUnion fun C ↦ isTransitive_iUnion fun hC ↦ hS C hC

/-- The intersection of a collection of transitive classes is transitive. -/
theorem isTransitive_sInter {S : Set ZFClass.{u}} (hS : ∀ C ∈ S, IsTransitive C) :
    IsTransitive (⋂₀ S) := by
  rw [Set.sInter_eq_biInter]
  exact isTransitive_iInter fun C ↦ isTransitive_iInter fun hC ↦ hS C hC

/-- A nonempty transitive class contains the empty set: a member of the class that is minimal for
membership has no members in the class, hence no members at all. -/
theorem IsTransitive.empty_mem (hC : C.IsTransitive) (hne : C.Nonempty) : ∅ ∈ C := by
  obtain ⟨x, hx, hmin⟩ := ZFSet.mem_wf.has_min C hne
  rwa [← (ZFSet.eq_empty x).2 fun y hy ↦ hmin y (hC.mem_trans hy hx) hy]

/-- The ordinals belonging to a transitive class form a lower set. -/
theorem IsTransitive.isLowerSet_ordinals (hC : C.IsTransitive) :
    IsLowerSet {a : Ordinal.{u} | a.toZFSet ∈ C} := by
  intro a b hab hb
  obtain rfl | hab := hab.eq_or_lt
  · exact hb
  · exact hC.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.2 hab) hb

/-- If `x` is a von Neumann ordinal belonging to a transitive class `C` and `γ < x.rank`, then
`γ.toZFSet ∈ C`. -/
theorem IsTransitive.toZFSet_mem_of_lt_rank (hC : C.IsTransitive) {x : ZFSet.{u}}
    (hxC : x ∈ C) (hx : x.IsOrdinal) {γ : Ordinal.{u}} (hγ : γ < x.rank) :
    γ.toZFSet ∈ C :=
  hC.isLowerSet_ordinals hγ.le (show x.rank.toZFSet ∈ C by rwa [hx.toZFSet_rank_eq])

/-- The first entry of an ordered pair belonging to a transitive class belongs to it. -/
theorem IsTransitive.mem_of_pair_mem_left (hC : C.IsTransitive) (h : ZFSet.pair x y ∈ C) :
    x ∈ C :=
  hC.mem_trans (ZFSet.mem_singleton.2 rfl) (hC.mem_trans (ZFSet.singleton_mem_pair x y) h)

/-- The second entry of an ordered pair belonging to a transitive class belongs to it. -/
theorem IsTransitive.mem_of_pair_mem_right (hC : C.IsTransitive) (h : ZFSet.pair x y ∈ C) :
    y ∈ C :=
  hC.mem_trans (ZFSet.mem_pair.2 (.inr rfl)) (hC.mem_trans (ZFSet.pair_mem_pair x y) h)

/-- In a transitive class `C`, quantifying existentially over members of `x ∈ C` within `C` is
equivalent to quantifying over all members of `x` in the universe. -/
theorem IsTransitive.exists_mem_class_iff (hC : C.IsTransitive) (hx : x ∈ C)
    {p : ZFSet.{u} → Prop} : (∃ a ∈ C, a ∈ x ∧ p a) ↔ ∃ a ∈ x, p a :=
  ⟨fun ⟨a, _, ha, hp⟩ ↦ ⟨a, ha, hp⟩, fun ⟨a, ha, hp⟩ ↦ ⟨a, hC.mem_trans ha hx, ha, hp⟩⟩

/-- In a transitive class `C`, quantifying existentially over second entries of pairs with first
entry `a` in `f ∈ C` within `C` is equivalent to quantifying over all such second entries in the
universe. -/
theorem IsTransitive.exists_pair_right_iff (hC : C.IsTransitive) {f : ZFSet.{u}} (hf : f ∈ C)
    {a : ZFSet.{u}} {p : ZFSet.{u} → Prop} :
    (∃ b ∈ C, ZFSet.pair a b ∈ f ∧ p b) ↔ ∃ b, ZFSet.pair a b ∈ f ∧ p b :=
  ⟨fun ⟨b, _, hb, hp⟩ ↦ ⟨b, hb, hp⟩,
    fun ⟨b, hb, hp⟩ ↦ ⟨b, hC.mem_of_pair_mem_right (hC.mem_trans hb hf), hb, hp⟩⟩

end ZFClass
