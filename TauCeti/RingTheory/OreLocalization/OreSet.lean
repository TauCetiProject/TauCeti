/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.MulOpposite
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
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

open scoped nonZeroDivisors

/-- The left Ore condition for two elements of `A` follows from the left Ore condition in a ring
`A'` with an injective ring homomorphism to `A` whose range contains both elements. -/
theorem exists_mul_eq_mul_of_mem_range {A A' : Type*} [Ring A] [NoZeroDivisors A]
    [Nontrivial A] [Ring A'] [OreSet A'⁰] {φ : A' →+* A} (hφ : Function.Injective φ)
    {f : A} {s : A⁰} (hf : f ∈ Set.range φ) (hs : s.val ∈ Set.range φ) :
    ∃ (r : A) (t : A⁰), t * f = r * s := by
  have : NoZeroDivisors A' := hφ.noZeroDivisors φ (map_zero φ) (map_mul φ)
  have : Nontrivial A' := φ.domain_nontrivial
  obtain ⟨f', rfl⟩ := hf
  obtain ⟨s', hs'⟩ := hs
  have hs'0 : s' ≠ 0 := fun h ↦ nonZeroDivisors.coe_ne_zero s (by rw [← hs', h, map_zero])
  obtain ⟨r, t, hrt⟩ := oreCondition f' ⟨s', mem_nonZeroDivisors_of_ne_zero hs'0⟩
  exact ⟨φ r, ⟨φ t, mem_nonZeroDivisors_of_ne_zero
    ((map_ne_zero_iff φ hφ).mpr (nonZeroDivisors.coe_ne_zero t))⟩, by
      rw [← hs', ← map_mul, ← map_mul]; exact congrArg φ hrt⟩

end OreLocalization
