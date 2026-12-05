/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ClassGroup.Basic

/-!
# Square ideal classes

A square in the class group of a Dedekind domain can be represented by the square of an
integral ideal. A fractional ideal in that class differs from this square by a nonzero
principal factor.
-/

public section

open scoped nonZeroDivisors

namespace ClassGroup

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The class of an invertible fractional ideal is a square exactly when the ideal is a
principal multiple of the square of a nonzero integral ideal. -/
theorem isSquare_mk_iff {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (I : (FractionalIdeal R⁰ K)ˣ) :
    IsSquare (ClassGroup.mk K I) ↔ ∃ (x : Kˣ) (J : (Ideal R)⁰),
      (I : FractionalIdeal R⁰ K) =
        FractionalIdeal.spanSingleton R⁰ (x : K) * (J : FractionalIdeal R⁰ K) ^ 2 := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective C
    have hJ : ClassGroup.mk K I = ClassGroup.mk K (FractionalIdeal.mk0 K J ^ 2) := by
      rwa [map_pow, ClassGroup.mk_mk0, pow_two]
    have h : ClassGroup.mk K (I / FractionalIdeal.mk0 K J ^ 2) = 1 := by
      rw [map_div, hJ, div_self']
    obtain ⟨x, hx⟩ := ClassGroup.mk_eq_one_iff_exists.mp h
    have hx' := eq_div_iff_mul_eq'.mp hx
    exact ⟨x, J, by simpa only [Units.val_mul, Units.val_pow_eq_pow_val, coe_toPrincipalIdeal,
      FractionalIdeal.coe_mk0] using congrArg Units.val hx'.symm⟩
  · rintro ⟨x, J, h⟩
    have hI : I = toPrincipalIdeal R K x * FractionalIdeal.mk0 K J ^ 2 := by
      apply Units.ext
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, coe_toPrincipalIdeal,
        FractionalIdeal.coe_mk0] using h
    refine ⟨ClassGroup.mk0 J, ?_⟩
    rw [hI, map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul, map_pow, ClassGroup.mk_mk0, pow_two]

end ClassGroup
