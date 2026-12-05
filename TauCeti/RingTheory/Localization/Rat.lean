/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Rational algebra structures from invertible integers

`TauCeti.nonempty_algebra_of_isUnit_natCast_succ` gives a `ℚ`-algebra structure on a commutative
ring in which every positive integer is a unit, using `IsLocalization.lift`.
-/

public section

/-- A commutative ring in which every positive integer is a unit admits a `ℚ`-algebra structure. -/
theorem TauCeti.nonempty_algebra_of_isUnit_natCast_succ {R : Type*} [CommRing R]
    (h : ∀ n : ℕ, IsUnit ((n : R) + 1)) : Nonempty (Algebra ℚ R) := by
  have hden (z : Submonoid.pos ℤ) : IsUnit (Int.castRingHom R z) := by
    have hz : 0 < (z : ℤ) := z.prop
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (z : ℤ) = (n : ℤ) + 1 :=
      ⟨((z : ℤ) - 1).toNat, by lia⟩
    simpa only [hn, map_add, map_natCast, map_one] using h n
  exact ⟨(IsLocalization.lift (S := ℚ) hden).toAlgebra⟩
