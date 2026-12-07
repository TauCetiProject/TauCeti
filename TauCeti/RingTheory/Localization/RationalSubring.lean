/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Localization.Defs
public import TauCeti.RingTheory.Ideal.ScalarTorsion
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Rational elements of commutative rings

The rational subring of `R` is the image of the integers localized at the integers that become
units in `R`. In a torsion-free ring, `x` is rational exactly when some nonzero integer multiple
of `x` is an integer. Consequently one can recover rationality of a factor of a product by
cancelling a nonzero rational element, even in a ring with zero divisors.

This cancellation is used to deduce rationality of higher semiadditive cardinalities from
rationality of categorical dimensions in the torsion-free quotient of a coefficient ring.

## References

* S. Carmeli, T. Schlank, L. Yanovski, *Ambidexterity in Chromatic Homotopy Theory*,
  Definitions 4.1.8 and 4.1.14 and the proof of Theorem 4.3.10.
-/

public section

namespace TauCeti

/-- The image in `R` of the localization of `ℤ` at the integers that are units in `R`. -/
noncomputable def rationalSubring (R : Type*) [CommRing R] : Subring R :=
  let S := (IsUnit.submonoid R).comap (Int.castRingHom R).toMonoidHom
  (IsLocalization.lift (S := Localization S) (g := Int.castRingHom R)
    (fun b : S ↦ b.property)).range

variable {R : Type*} [CommRing R] {x y : R}

/-- A rational element can be written with an integer numerator and an invertible integer
denominator. -/
theorem mem_rationalSubring_iff :
    x ∈ rationalSubring R ↔ ∃ a b : ℤ, IsUnit (b : R) ∧ (b : R) * x = a := by
  let S := (IsUnit.submonoid R).comap (Int.castRingHom R).toMonoidHom
  have hS (b : S) : IsUnit (Int.castRingHom R b) := b.property
  refine (IsLocalization.mem_range_lift_iff (S := Localization S) hS).trans ?_
  constructor
  · rintro ⟨b, a, h⟩
    exact ⟨a, b, b.property, h.symm⟩
  · rintro ⟨a, b, hb, h⟩
    exact ⟨⟨b, hb⟩, a, h.symm⟩

/-- Ring homomorphisms preserve rational elements. -/
theorem _root_.RingHom.map_mem_rationalSubring {S : Type*} [CommRing S] (f : R →+* S)
    (hx : x ∈ rationalSubring R) : f x ∈ rationalSubring S := by
  obtain ⟨a, b, hb, h⟩ := mem_rationalSubring_iff.mp hx
  exact mem_rationalSubring_iff.mpr
    ⟨a, b, by simpa using hb.map f, by simpa using congrArg f h⟩

/-- In an additively torsion-free ring it suffices for a denominator to be nonzero in `ℤ`.
After cancelling the gcd with the numerator, the reduced denominator is a unit in `R`. -/
theorem mem_rationalSubring_iff_exists_int_mul [Module.IsTorsionFree ℤ R] :
    x ∈ rationalSubring R ↔ ∃ a b : ℤ, b ≠ 0 ∧ (b : R) * x = a := by
  rw [mem_rationalSubring_iff]
  constructor
  · rintro ⟨a, b, hb, h⟩
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact ⟨0, 1, one_ne_zero, Subsingleton.elim _ _⟩
    · exact ⟨a, b, fun e ↦ hb.ne_zero (by simp [e]), h⟩
  · rintro ⟨a, b, hb, h⟩
    obtain ⟨g, m, n, hg, hmn, rfl, rfl⟩ :=
      Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right a hb)
    have hred : (n : R) * x = m := by
      apply smul_right_injective (M := R) (Nat.cast_ne_zero.mpr hg.ne' : (g : ℤ) ≠ 0)
      simpa only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_left_comm, mul_comm,
        mul_assoc] using h
    have hc := (Int.isCoprime_iff_gcd_eq_one.mpr hmn).symm.map (Int.castRingHom R)
    exact ⟨m, n, hc.isUnit_of_dvd ⟨x, hred.symm⟩, hred⟩

/-- Multiplication by a nonzero rational element of a torsion-free commutative ring reflects
rationality. -/
@[simp]
theorem mul_mem_rationalSubring_iff [Module.IsTorsionFree ℤ R]
    (hx : x ∈ rationalSubring R) (hx₀ : x ≠ 0) :
    x * y ∈ rationalSubring R ↔ y ∈ rationalSubring R := by
  refine ⟨fun h ↦ ?_, (rationalSubring R).mul_mem hx⟩
  obtain ⟨a, b, hb, hbx⟩ := mem_rationalSubring_iff.mp hx
  obtain ⟨c, d, hd, hxy⟩ := mem_rationalSubring_iff_exists_int_mul.mp h
  have ha : a ≠ 0 := fun e ↦ hx₀ (hb.mul_right_eq_zero.mp (by simpa [e] using hbx))
  refine mem_rationalSubring_iff_exists_int_mul.mpr ⟨b * c, d * a, mul_ne_zero hd ha, ?_⟩
  rw [Int.cast_mul, Int.cast_mul, ← hbx, ← hxy]
  ring

/-- An element becomes rational modulo additive torsion precisely when some nonzero integer
multiple of it is already an integer in the original ring. -/
theorem mk_mem_rationalSubring_iff_exists_int_mul :
    Ideal.Quotient.mk (scalarTorsionIdeal ℤ R) x ∈ rationalSubring _ ↔
      ∃ a b : ℤ, b ≠ 0 ∧ (b : R) * x = a := by
  rw [mem_rationalSubring_iff_exists_int_mul]
  constructor
  · rintro ⟨a, b, hb, h⟩
    have he : Ideal.Quotient.mk (scalarTorsionIdeal ℤ R) ((b : R) * x) =
        Ideal.Quotient.mk _ (a : R) := by simpa using h
    obtain ⟨c, hc⟩ := mem_scalarTorsionIdeal.mp (Ideal.Quotient.eq.mp he)
    refine ⟨(c : ℤ) * a, (c : ℤ) * b, mul_ne_zero (nonZeroDivisors.ne_zero c.property) hb, ?_⟩
    simpa only [Submonoid.smul_def, zsmul_eq_mul, mul_sub, sub_eq_zero, Int.cast_mul, mul_assoc]
      using hc
  · rintro ⟨a, b, hb, h⟩
    exact ⟨a, b, hb, by simpa using congrArg (Ideal.Quotient.mk (scalarTorsionIdeal ℤ R)) h⟩

end TauCeti
