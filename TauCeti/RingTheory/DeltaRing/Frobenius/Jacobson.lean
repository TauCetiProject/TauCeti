/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.Algebra.Group.Submonoid.Iterate
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.Ideal.Quotient.Submonoid
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Frobenius lifts, units and denominators

`TauCeti.DeltaRing.IsFrobeniusLift.isUnit_map_iff` tests units after mapping into a ring
with `p` in its Jacobson radical.
`TauCeti.DeltaRing.IsFrobeniusLift.addIdeal_iterateClosure_eq` shows that adjoining Frobenius
iterates before adding an ideal containing `p` gives the same denominators.
-/

public section

namespace TauCeti.DeltaRing.IsFrobeniusLift

variable {p : ℕ} {A B : Type*} [CommRing A] [Ring B] {I : Ideal A} {φ : A →+* A}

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

/-- Frobenius saturation does not affect the denominators after localization along
`V(I)` for any ideal containing `p`. This holds for an ordinary Frobenius lift. -/
theorem addIdeal_iterateClosure_eq (hφ : IsFrobeniusLift p φ) (S : Submonoid A)
    (hp : (p : A) ∈ I) : (S.iterateClosure φ).addIdeal I = S.addIdeal I := by
  have h : S.iterateClosure φ ≤ S.addIdeal I := by
    refine (S.iterateClosure_le_iff φ).mpr fun n x hx ↦
      Submonoid.mem_addIdeal.mpr ⟨x ^ p ^ n, S.pow_mem hx _, ?_⟩
    exact I.mem_of_dvd (dvd_pow_apply_sub_pow_pow hφ.dvd_sub_pow n x) hp
  exact le_antisymm ((Submonoid.addIdeal_mono h).trans (S.addIdeal_addIdeal I).le)
    (Submonoid.addIdeal_mono (S.le_iterateClosure φ))

end TauCeti.DeltaRing.IsFrobeniusLift
