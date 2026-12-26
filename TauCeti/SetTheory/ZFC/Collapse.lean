/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.SetTheory.ZFC.Rank

/-!
# The Mostowski collapse of a set along membership

For a set `A`, the *Mostowski collapse* of `A` along membership is the function defined by
`∈`-recursion by

`mostowskiCollapse A x = {mostowskiCollapse A z | z ∈ x ∩ A}`

(`ZFSet.mostowskiCollapse`, `ZFSet.mem_mostowskiCollapse`). Its restriction to `A` is the
transitive collapse of the structure `(A, ∈)`, and its value at `A` itself is the image of `A`.

The collapse never raises rank (`ZFSet.rank_mostowskiCollapse_le`) and sends ordinals to ordinals
(`ZFSet.IsOrdinal.mostowskiCollapse`). When `A` is a set of ordinals, membership is a well-order
on `A`, and the collapse is the order isomorphism of `A` onto an ordinal: it is injective on `A`
and reflects membership there (`ZFSet.mostowskiCollapse_inj`,
`ZFSet.mostowskiCollapse_mem_mostowskiCollapse_iff`), and the image `mostowskiCollapse A A` is an
ordinal (`ZFSet.isOrdinal_mostowskiCollapse_self`), the order type of `A`. Inverting it enumerates
`A` increasingly by that ordinal.

Since the collapse is defined by a recursion whose clause is bounded in rank, a transitive model of
ZF containing a set of ordinals contains its collapse; this computes order types inside the model,
in `TauCeti.ModelTheory.SetTheory.Collapse`.

## Main declarations

* `ZFSet.mostowskiCollapse`: the Mostowski collapse of a set along membership.
* `ZFSet.mem_mostowskiCollapse`: its defining equation.
* `ZFSet.rank_mostowskiCollapse_le`: it does not raise rank.
* `ZFSet.IsOrdinal.mostowskiCollapse`, `ZFSet.isOrdinal_mostowskiCollapse_self`: its values at
  ordinals, and at a set of ordinals, are ordinals.
* `ZFSet.mostowskiCollapse_mem_mostowskiCollapse_iff`, `ZFSet.mostowskiCollapse_inj`: on a set of
  ordinals, it preserves and reflects membership, and is injective.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Theorem 6.15 (the
  Mostowski collapse of a well-founded extensional relation) and Theorem 2.12 (every well-ordered
  set is isomorphic to a unique ordinal).
-/

public section

universe u

namespace ZFSet

variable {A x y z a b : ZFSet.{u}}

/-- The **Mostowski collapse** of a set `A` along membership, evaluated at a set `x`: the set of
its values at the members of `x` belonging to `A`, so that
`mostowskiCollapse A x = {mostowskiCollapse A z | z ∈ x ∩ A}`. On the elements of `A` it is the
transitive collapse of `(A, ∈)`, and `mostowskiCollapse A A` is the image of `A`; when `A` is a
set of ordinals, this image is the order type of `A`. -/
noncomputable def mostowskiCollapse (A x : ZFSet.{u}) : ZFSet.{u} :=
  range fun z : ↥(x ∩ A) ↦ mostowskiCollapse A z
termination_by x
decreasing_by exact (mem_inter.1 z.property).1

/-- **The defining equation of the Mostowski collapse.** The elements of
`mostowskiCollapse A x` are the values `mostowskiCollapse A z` at the members `z` of `x` that
belong to `A`. -/
@[simp]
theorem mem_mostowskiCollapse :
    y ∈ mostowskiCollapse A x ↔ ∃ z ∈ x, z ∈ A ∧ mostowskiCollapse A z = y := by
  rw [mostowskiCollapse, mem_range]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, (mem_inter.1 z.property).1, (mem_inter.1 z.property).2, hz⟩,
    fun ⟨z, hzx, hzA, hz⟩ ↦ ⟨⟨z, mem_inter.2 ⟨hzx, hzA⟩⟩, hz⟩⟩

/-- The Mostowski collapse of `A` sends a member of `x` belonging to `A` to a member of its value
at `x`. -/
theorem mostowskiCollapse_mem_mostowskiCollapse (hzx : z ∈ x) (hzA : z ∈ A) :
    mostowskiCollapse A z ∈ mostowskiCollapse A x :=
  mem_mostowskiCollapse.2 ⟨z, hzx, hzA, rfl⟩

/-- **The Mostowski collapse does not raise rank.** -/
theorem rank_mostowskiCollapse_le (A x : ZFSet.{u}) : rank (mostowskiCollapse A x) ≤ rank x := by
  induction x using inductionOn with
  | h x ih =>
    refine rank_le_iff.2 fun y hy ↦ ?_
    obtain ⟨z, hzx, -, rfl⟩ := mem_mostowskiCollapse.1 hy
    exact (ih z hzx).trans_lt (rank_lt_of_mem hzx)

/-- **The Mostowski collapse of an ordinal is an ordinal.** For every set `A`, the value of the
Mostowski collapse of `A` at an ordinal is an ordinal. -/
theorem IsOrdinal.mostowskiCollapse (A : ZFSet.{u}) (hx : x.IsOrdinal) :
    (mostowskiCollapse A x).IsOrdinal := by
  induction x using inductionOn with
  | h x ih =>
    refine isOrdinal_iff_forall_mem_isOrdinal.2 ⟨fun y hy t ht ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨z, hzx, -, rfl⟩ := mem_mostowskiCollapse.1 hy
      obtain ⟨w, hwz, hwA, rfl⟩ := mem_mostowskiCollapse.1 ht
      exact mostowskiCollapse_mem_mostowskiCollapse (hx.mem_trans hwz hzx) hwA
    · obtain ⟨z, hzx, -, rfl⟩ := mem_mostowskiCollapse.1 hy
      exact ih z hzx (hx.mem hzx)

/-- **The order type of a set of ordinals is an ordinal.** If every element of `A` is an ordinal,
then the image `mostowskiCollapse A A` of `A` under its Mostowski collapse is an ordinal. -/
theorem isOrdinal_mostowskiCollapse_self (hA : ∀ a ∈ A, a.IsOrdinal) :
    (mostowskiCollapse A A).IsOrdinal := by
  refine isOrdinal_iff_forall_mem_isOrdinal.2 ⟨fun y hy t ht ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨a, -, -, rfl⟩ := mem_mostowskiCollapse.1 hy
    obtain ⟨w, -, hwA, rfl⟩ := mem_mostowskiCollapse.1 ht
    exact mostowskiCollapse_mem_mostowskiCollapse hwA hwA
  · obtain ⟨a, haA, -, rfl⟩ := mem_mostowskiCollapse.1 hy
    exact (hA a haA).mostowskiCollapse A

/-- **The Mostowski collapse of a set of ordinals reflects membership.** If every element of `A` is
an ordinal, then for `a, b ∈ A`, the value of the collapse at `a` is a member of its value at `b`
exactly when `a ∈ b`. -/
theorem mostowskiCollapse_mem_mostowskiCollapse_iff (hA : ∀ a ∈ A, a.IsOrdinal) (ha : a ∈ A)
    (hb : b ∈ A) : mostowskiCollapse A a ∈ mostowskiCollapse A b ↔ a ∈ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ mostowskiCollapse_mem_mostowskiCollapse h ha⟩
  rcases (hA a ha).mem_trichotomous (hA b hb) with hab | rfl | hba
  · exact hab
  · exact (mem_irrefl _ h).elim
  · exact (mem_asymm h (mostowskiCollapse_mem_mostowskiCollapse hba hb)).elim

/-- **The Mostowski collapse of a set of ordinals is injective on it.** If every element of `A` is
an ordinal, then for `a, b ∈ A`, the values of the collapse at `a` and at `b` are equal exactly
when `a = b`. -/
theorem mostowskiCollapse_inj (hA : ∀ a ∈ A, a.IsOrdinal) (ha : a ∈ A) (hb : b ∈ A) :
    mostowskiCollapse A a = mostowskiCollapse A b ↔ a = b := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  rcases (hA a ha).mem_trichotomous (hA b hb) with hab | rfl | hba
  · have h' := mostowskiCollapse_mem_mostowskiCollapse (A := A) hab ha
    rw [h] at h'
    exact (mem_irrefl _ h').elim
  · rfl
  · have h' := mostowskiCollapse_mem_mostowskiCollapse (A := A) hba hb
    rw [← h] at h'
    exact (mem_irrefl _ h').elim

end ZFSet
