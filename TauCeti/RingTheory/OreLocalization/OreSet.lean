/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.MulOpposite
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.GroupTheory.OreLocalization.OreSet
import Mathlib.Algebra.Regular.Opposite
import Mathlib.RingTheory.OreLocalization.OreSet

/-!
# Ore sets of normal elements

An element `s` of a monoid `R` can be moved from the left to the right of every element if
`s * R ⊆ R * s`, and from the right to the left if `R * s ⊆ s * R`. A submonoid of regular elements
with the first property is a left Ore set (`nonempty_oreSet_of_normal`), and one with the second
is a right Ore set (`nonempty_oreSet_op_of_normal`). In both cases the Ore condition holds with the
denominator unchanged.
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

end OreLocalization
