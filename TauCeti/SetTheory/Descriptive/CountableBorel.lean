/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Setoid.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Countable Borel equivalence relations

An equivalence relation `E` on a measurable space `X` is a **countable Borel equivalence relation**
when its graph `{p : X × X | E p.1 p.2}` is measurable and each of its classes is countable. It is
**aperiodic** when each of its classes is infinite. The usual setting is a standard Borel space
`X`; the facts below need only that the diagonal of `X` is measurable, or nothing.

The basic examples are the orbit relations of countable groups acting by measurable maps. The graph
of such a relation is the countable union, over the group elements `g`, of the graphs of
`x ↦ g • x`.

## Main definitions

* `Setoid.IsCBER E`: `E` is a countable Borel equivalence relation.
* `Setoid.IsAperiodic E`: every class of `E` is infinite.

## Main results

* `MulAction.measurableSet_setOf_orbitRel`, `MulAction.countable_setOf_orbitRel`,
  `MulAction.isCBER_orbitRel`: the orbit relation of a countable group acting by measurable maps
  is a countable Borel equivalence relation.
* `Setoid.isCBER_bot`, `Setoid.isCBER_top_iff`: equality is a countable Borel equivalence relation,
  and the universal relation is one exactly when the space is countable.
* `Setoid.isAperiodic_top_iff`: the universal relation on a nonempty type is aperiodic exactly when
  the type is infinite.

## References

* A. S. Kechris, *The Theory of Countable Borel Equivalence Relations*, Cambridge Tracts in
  Mathematics 234, Cambridge University Press, 2024.
-/

public section

open Set

namespace Setoid

variable {X : Type*} {E : Setoid X}

/-- `E` is a **countable Borel equivalence relation**: its graph is measurable and each of its
classes is countable. -/
structure IsCBER [MeasurableSpace X] (E : Setoid X) : Prop where
  /-- The graph of `E` is measurable. -/
  measurableSet_setOf : MeasurableSet {p : X × X | E p.1 p.2}
  /-- Every class of `E` is countable. -/
  countable_setOf (x : X) : {y | E x y}.Countable

/-- `E` is **aperiodic** when each of its classes is infinite. -/
def IsAperiodic (E : Setoid X) : Prop :=
  ∀ x, {y | E x y}.Infinite

/-- `E` is aperiodic exactly when each of its classes is infinite. -/
theorem isAperiodic_iff : E.IsAperiodic ↔ ∀ x, {y | E x y}.Infinite :=
  Iff.rfl

/-- Equality on a nonempty type is not aperiodic. -/
@[simp]
theorem not_isAperiodic_bot [Nonempty X] : ¬ (⊥ : Setoid X).IsAperiodic := fun h =>
  h (Classical.arbitrary X) (by simp)

/-- The universal relation on a nonempty type is aperiodic exactly when the type is infinite. -/
@[simp]
theorem isAperiodic_top_iff [Nonempty X] : (⊤ : Setoid X).IsAperiodic ↔ Infinite X := by
  simp [isAperiodic_iff, top_def, infinite_univ_iff]

variable [MeasurableSpace X]

/-- A countable Borel equivalence relation is one with measurable graph and countable classes. -/
theorem isCBER_iff :
    E.IsCBER ↔ MeasurableSet {p : X × X | E p.1 p.2} ∧ ∀ x, {y | E x y}.Countable :=
  ⟨fun ⟨hm, hc⟩ => ⟨hm, hc⟩, fun ⟨hm, hc⟩ => ⟨hm, hc⟩⟩

/-- Every class of a countable Borel equivalence relation is measurable. -/
theorem IsCBER.measurableSet_setOf_right (h : E.IsCBER) (x : X) : MeasurableSet {y | E x y} :=
  measurable_prodMk_left h.measurableSet_setOf

/-- Equality is a countable Borel equivalence relation, on a space with measurable diagonal. -/
@[simp]
theorem isCBER_bot [MeasurableEq X] : (⊥ : Setoid X).IsCBER where
  measurableSet_setOf := measurableSet_eq_fun measurable_fst measurable_snd
  countable_setOf x := by simp

/-- The universal relation is a countable Borel equivalence relation exactly when the space is
countable. -/
@[simp]
theorem isCBER_top_iff : (⊤ : Setoid X).IsCBER ↔ Countable X := by
  simp only [isCBER_iff, top_def, Pi.top_apply, Prop.top_eq_true, ofPred_true, MeasurableSet.univ,
    countable_univ_iff, true_and]
  refine ⟨fun h => ?_, fun h _ => h⟩
  cases isEmpty_or_nonempty X with
  | inl _ => infer_instance
  | inr hX => exact hX.elim h

end Setoid

namespace MulAction

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]

/-- The classes of the orbit relation of a countable group are countable. -/
@[to_additive /-- The classes of the orbit relation of a countable additive group are countable. -/]
theorem countable_setOf_orbitRel (x : X) : {y | orbitRel G X x y}.Countable := by
  refine (countable_range fun g : G => g • x).mono fun y hy => ?_
  exact mem_orbit_symm.1 (orbitRel_apply.1 hy)

variable [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

/-- The orbit relation of a countable group acting by measurable maps has measurable graph. -/
@[to_additive /-- The orbit relation of a countable additive group acting by measurable maps has
measurable graph. -/]
theorem measurableSet_setOf_orbitRel :
    MeasurableSet {p : X × X | orbitRel G X p.1 p.2} := by
  simp only [orbitRel_apply, mem_orbit_iff, ofPred_exists]
  exact .iUnion fun g => measurableSet_eq_fun (measurable_snd.const_smul g) measurable_fst

/-- **The orbit relation of a countable group acting by measurable maps is a countable Borel
equivalence relation.** -/
@[to_additive /-- **The orbit relation of a countable additive group acting by measurable maps is a
countable Borel equivalence relation.** -/]
theorem isCBER_orbitRel : (orbitRel G X).IsCBER :=
  ⟨measurableSet_setOf_orbitRel, countable_setOf_orbitRel⟩

end MulAction
