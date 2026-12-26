/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.MulOpposite
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.GroupTheory.OreLocalization.OreSet
import Mathlib.Algebra.Regular.Opposite
import Mathlib.RingTheory.OreLocalization.OreSet

/-!
# Ore sets of normal elements, and transport of Ore sets

An element `s` of a monoid `R` can be moved from the left to the right of every element if
`s * R ⊆ R * s`, and from the right to the left if `R * s ⊆ s * R`. A submonoid of regular elements
with the first property is a left Ore set (`nonempty_oreSet_of_normal`), and one with the second
is a right Ore set (`nonempty_oreSet_op_of_normal`). In both cases the Ore condition holds with the
denominator unchanged.

A monoid isomorphism `e : R ≃* R'` carries left Ore sets of `R` to left Ore sets of `R'`
(`nonempty_oreSet_map`). This transfers the left Ore condition from a model of a ring, such as an
Ore extension, to an isomorphic subring.
-/

public section

namespace OreLocalization

variable {R : Type*} [Monoid R] {S : Submonoid R}

/-- A submonoid of right regular elements `s` with `s * R ⊆ R * s` is a left Ore set. -/
theorem nonempty_oreSet_of_normal (hreg : ∀ s ∈ S, IsRightRegular s)
    (hS : ∀ s ∈ S, ∀ r, ∃ r', s * r = r' * s) : Nonempty (OreSet S) :=
  nonempty_oreSet_iff.mpr ⟨fun _ _ s h ↦ ⟨1, by rw [hreg s s.property h]⟩, fun r s ↦
    (hS s s.property r).imp fun _ h ↦ ⟨s, h⟩⟩

/-- A submonoid of left regular elements `s` with `R * s ⊆ s * R` is a right Ore set, that is, a
left Ore set in the opposite monoid. -/
theorem nonempty_oreSet_op_of_normal (hreg : ∀ s ∈ S, IsLeftRegular s)
    (hS : ∀ s ∈ S, ∀ r, ∃ r', r * s = s * r') : Nonempty (OreSet S.op) :=
  nonempty_oreSet_of_normal (fun s hs ↦ isLeftRegular_unop.mp (hreg s.unop hs)) fun s hs r ↦
    (hS s.unop hs r.unop).elim fun r' h ↦ ⟨.op r', MulOpposite.unop_injective h⟩

/-- **Transport of left Ore sets.** The image of a left Ore set under a monoid isomorphism is a
left Ore set. -/
theorem nonempty_oreSet_map {R' : Type*} [Monoid R'] (e : R ≃* R') (S : Submonoid R) [OreSet S] :
    Nonempty (OreSet (S.map e)) := by
  refine nonempty_oreSet_iff.2 ⟨fun r₁ r₂ s h ↦ ?_, fun r s ↦ ?_⟩
  · obtain ⟨t, ht, hts⟩ := Submonoid.mem_map.1 s.property
    obtain ⟨u, hu⟩ := ore_right_cancel (e.symm r₁) (e.symm r₂) ⟨t, ht⟩ <| by
      simpa [← hts] using congrArg e.symm h
    exact ⟨⟨e u, Submonoid.mem_map_of_mem e u.property⟩, by simpa using congrArg e hu⟩
  · obtain ⟨t, ht, hts⟩ := Submonoid.mem_map.1 s.property
    refine ⟨e (oreNum (e.symm r) ⟨t, ht⟩),
      ⟨e (oreDenom (e.symm r) ⟨t, ht⟩), Submonoid.mem_map_of_mem e (oreDenom _ _).property⟩, ?_⟩
    simpa [← hts] using congrArg e (ore_eq (e.symm r) ⟨t, ht⟩)

end OreLocalization
