/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Data.Nat.Cast.Prime
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Rational algebra structures from invertible integers

`TauCeti.nonempty_algebra_of_isUnit_natCast_succ` gives a `ℚ`-algebra structure on a commutative
ring in which every positive integer is a unit, using `IsLocalization.lift`.
`TauCeti.nonempty_algebra_rat_of_mem_jacobson` applies this to algebras in which a natural
number `n` is invertible, over a ring whose Jacobson radical contains `n`.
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

/-- Let `R` be a commutative ring with a natural number `n` in its Jacobson radical, for example
`n = p` for a derived `p`-complete ring. Every commutative `R`-algebra in which `n` is invertible
admits a `ℚ`-algebra structure, because the integers prime to `n` are units of `R`. -/
theorem TauCeti.nonempty_algebra_rat_of_mem_jacobson {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] {n : ℕ} (hR : (n : R) ∈ Ring.jacobson R) (hK : IsUnit (n : K)) :
    Nonempty (Algebra ℚ K) := by
  refine nonempty_algebra_of_isUnit_natCast_succ fun m ↦ ?_
  rw [← Nat.cast_add_one]
  refine isUnit_natCast_of_forall_prime_dvd m.succ_ne_zero fun l hl _ ↦ ?_
  by_cases hln : l ∣ n
  · exact hK.natCast_of_dvd hln
  · simpa using (Ring.isUnit_natCast_of_coprime_of_mem_jacobson hR
      (hl.coprime_iff_not_dvd.2 hln).symm).map (algebraMap R K)
