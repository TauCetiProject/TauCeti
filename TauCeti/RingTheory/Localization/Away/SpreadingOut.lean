/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Spreading out from a principal localization

Let `S = A[1/r]` be a principal localization of a commutative semiring `A`. A property that holds
over every `S`-algebra in which a nonzero `s : S` is a unit then holds over every `A`-algebra in
which a suitable nonzero `a : A` is a unit, because such an algebra is an algebra over `S`.

## Main results

* `IsLocalization.Away.exists_ne_zero_forall_exists_algebra_isUnit`: a nonzero element of a
  localization of `A` away from `r` becomes a unit in every `A`-algebra in which a suitable nonzero
  element of `A` is a unit.
-/

public section

/-- **Spreading out from a principal localization.** Let `S` be a localization of a commutative
semiring `A` away from `r`, and let `s` be a nonzero element of `S`. There is a nonzero element `a`
of `A` such that every commutative `A`-algebra `B` in which `a` is a unit is an algebra over `S`,
compatibly with the structure over `A`, and `s` is a unit in `B`. -/
theorem IsLocalization.Away.exists_ne_zero_forall_exists_algebra_isUnit {A S : Type*}
    [CommSemiring A] [CommSemiring S] [Algebra A S] (r : A) [IsLocalization.Away r S] {s : S}
    (hs : s ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ (B : Type*) [CommSemiring B] [Algebra A B], IsUnit (algebraMap A B a) →
      ∃ _ : Algebra S B, IsScalarTower A S B ∧ IsUnit (algebraMap S B s) := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r s
  have hr : IsUnit (algebraMap A S r) := IsLocalization.Away.algebraMap_isUnit r
  refine ⟨r * a, fun h ↦ hs ?_, fun B _ _ hB ↦ ?_⟩
  · have h' : algebraMap A S r * (s * algebraMap A S r ^ n) = 0 := by
      rw [ha, ← map_mul, h, map_zero]
    exact (hr.pow n).mul_left_eq_zero.mp (hr.mul_right_eq_zero.mp h')
  rw [map_mul, IsUnit.mul_iff] at hB
  let _ : Algebra S B := (IsLocalization.Away.lift r hB.1).toAlgebra
  have : IsScalarTower A S B :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq r hB.1 x).symm
  refine ⟨inferInstance, inferInstance, isUnit_of_mul_isUnit_left (y := algebraMap S B
    (algebraMap A S r ^ n)) ?_⟩
  rw [← map_mul, ha, ← IsScalarTower.algebraMap_apply]
  exact hB.2

end
