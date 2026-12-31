/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.RingTheory.DeltaRing.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Frobenius lifts and units

`TauCeti.DeltaRing.IsFrobeniusLift.isUnit_map_iff` tests units after mapping into a ring
with `p` in its Jacobson radical.
-/

public section

namespace TauCeti.DeltaRing

namespace IsFrobeniusLift

variable {p : ℕ} {A B : Type*} [CommRing A] [Ring B] {φ : A →+* A}

/-- In a target with `p` in the Jacobson radical, the image of `φ x` is a unit exactly
when the image of `x` is. No Frobenius lift on the target is needed. -/
theorem isUnit_map_iff (hφ : IsFrobeniusLift p φ) (f : A →+* B)
    (hJ : (p : B) ∈ Ring.jacobson B) (x : A) : IsUnit (f (φ x)) ↔ IsUnit (f x) := by
  by_cases hp : p = 0
  · have h : (1 : A) = 0 := by simpa [hp] using hφ.dvd_sub_pow 0
    have := subsingleton_of_zero_eq_one h.symm
    rw [Subsingleton.elim (φ x) x]
  obtain ⟨y, hy⟩ := (isFrobeniusLift_iff_exists φ).mp hφ x
  rw [hy, map_add, map_pow, map_mul, map_natCast,
    Ring.isUnit_add_iff_of_mem_jacobson (Ideal.mul_mem_right _ _ hJ), isUnit_pow_iff hp]

end IsFrobeniusLift

end TauCeti.DeltaRing
