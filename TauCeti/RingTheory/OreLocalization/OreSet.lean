/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.MulOpposite
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.GroupTheory.OreLocalization.OreSet
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Regular.Opposite
import Mathlib.RingTheory.OreLocalization.OreSet

/-!
# Criteria for Ore sets

An element `s` of a monoid `R` can be moved from the left to the right of every element if
`s * R ⊆ R * s`, and from the right to the left if `R * s ⊆ s * R`. A submonoid of regular elements
with the first property is a left Ore set (`nonempty_oreSet_of_normal`), and one with the second
is a right Ore set (`nonempty_oreSet_op_of_normal`). In both cases the Ore condition holds with the
denominator unchanged.

Let `f : R → N` be an injective multiplicative map to a monoid that sends the elements of a
submonoid `S` to units. If every element of `N` is a left fraction `(f s)⁻¹ * f r` with `s ∈ S`,
then `S` is a left Ore set (`nonempty_oreSet_of_injective`).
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

/-- **A submonoid of denominators is a left Ore set.** Let `f : R → N` be an injective
multiplicative map that sends the elements of `S` to units. If every element of `N` has a left
multiple by some `f s` with `s ∈ S` in the range of `f`, then `S` is a left Ore set. -/
theorem nonempty_oreSet_of_injective {N F : Type*} [Monoid N] [FunLike F R N]
    [MulHomClass F R N] (f : F) (hinj : Function.Injective f) (hf : ∀ s : S, IsUnit (f s))
    (hN : ∀ t, ∃ s : S, f s * t ∈ Set.range f) : Nonempty (OreSet S) := by
  refine nonempty_oreSet_iff.mpr ⟨fun r₁ r₂ s h ↦ ⟨1, congrArg _ <| hinj <|
    (hf s).mul_right_cancel (by rw [← map_mul, h, map_mul])⟩, fun r s ↦ ?_⟩
  obtain ⟨u, hu⟩ := hf s
  obtain ⟨s', r', hr'⟩ := hN (f r * ↑u⁻¹)
  exact ⟨r', s', hinj (by rw [map_mul, map_mul, hr', ← hu, mul_assoc, Units.inv_mul_cancel_right])⟩

end OreLocalization
