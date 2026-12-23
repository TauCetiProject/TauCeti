/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup

/-!
# The Picard group and the skeleton of the category of modules

For a commutative ring `R`, the group `CommRing.Pic R` is defined by the skeleton of the category
of `R`-semimodules. This file identifies it with the units of the skeleton of `ModuleCat R`, so that
monoidal functors to `ModuleCat R` give homomorphisms to the Picard group.

## Main definitions

* `CommRing.Pic.unitsSkeletonMulEquiv`: the units of the skeleton of `ModuleCat R` are the Picard
  group of `R`.

## Main results

* `CommRing.Pic.unitsSkeletonMulEquiv_apply` and
  `CommRing.Pic.val_unitsSkeletonMulEquiv_symm_apply`: the equivalence and its inverse on classes.
-/

public section

open CategoryTheory

universe u

namespace CommRing.Pic

variable (R : Type u) [CommRing R]

/-- The units of the monoid of isomorphism classes of `R`-modules form the Picard group of `R`. -/
noncomputable def unitsSkeletonMulEquiv : (Skeleton (ModuleCat.{u} R))ˣ ≃* CommRing.Pic R :=
  (Units.mapEquiv (Skeleton.mulEquiv ModuleCat.equivalenceSemimoduleCat)).trans
    (equivShrink (Skeleton (SemimoduleCat.{u} R))ˣ).symm.mulEquiv.symm

/-- `unitsSkeletonMulEquiv` sends a unit to the class of a module that represents it. -/
@[simp]
theorem unitsSkeletonMulEquiv_apply (M : (Skeleton (ModuleCat.{u} R))ˣ) :
    unitsSkeletonMulEquiv R M = CommRing.Pic.mk R M.val.out := by
  -- The unit of the skeleton of semimodules that the definition assigns to `M`.
  have h : ((equivShrink (Skeleton (SemimoduleCat.{u} R))ˣ).symm
      (unitsSkeletonMulEquiv R M)).val =
      toSkeleton (ModuleCat.equivalenceSemimoduleCat.functor.obj M.val.out) :=
    congrArg Units.val ((equivShrink (Skeleton (SemimoduleCat.{u} R))ˣ).symm_apply_apply
      (Units.mapEquiv (Skeleton.mulEquiv ModuleCat.equivalenceSemimoduleCat) M))
  refine (CommRing.Pic.mk_eq_iff.mpr ?_).symm
  exact ⟨(Quotient.mk_eq_iff_out.mp h.symm).some.toLinearEquivₛ⟩

/-- The inverse of `unitsSkeletonMulEquiv` sends an element of the Picard group to the class of its
module. -/
@[simp]
theorem val_unitsSkeletonMulEquiv_symm_apply (P : CommRing.Pic R) :
    ((unitsSkeletonMulEquiv R).symm P).val = toSkeleton (ModuleCat.of R P) := by
  set M := (unitsSkeletonMulEquiv R).symm P with hM
  have h : CommRing.Pic.mk R M.val.out = P := by
    rw [← unitsSkeletonMulEquiv_apply, hM, MulEquiv.apply_symm_apply]
  obtain ⟨e⟩ := CommRing.Pic.mk_eq_iff.mp h
  exact (Quotient.out_eq _).symm.trans (Quotient.sound ⟨e.toModuleIso⟩)

end CommRing.Pic
