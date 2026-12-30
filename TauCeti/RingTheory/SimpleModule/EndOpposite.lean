/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Endomorphisms of a simple torsion-free module

A nonzero vector identifies the regular left module with a simple torsion-free module
over a ring with cancellation away from zero. Right multiplication then identifies the
endomorphism algebra with the opposite scalar algebra.
This applies in particular to simple left Hamilton modules.
-/

noncomputable section

public section

open MulOpposite

namespace IsSimpleModule

variable (R D : Type*) {V : Type*} [CommSemiring R] [Ring D] [IsCancelMulZero D]
    [Algebra R D] [AddCommGroup V] [Module D V] [Module R V] [IsScalarTower R D V]
    [Module.IsTorsionFree D V] [IsSimpleModule D V] {v : V}

/-- A nonzero vector in a simple torsion-free module over a ring with cancellation away from
zero gives coordinates by scalar multiplication. -/
def smulEquiv (hv : v ≠ 0) : D ≃ₗ[D] V :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton D V v)
    ⟨smul_left_injective D hv, toSpanSingleton_surjective D hv⟩

variable {D} in
/-- The coordinate map sends a scalar to its multiple of the generator. -/
@[simp] theorem smulEquiv_apply (hv : v ≠ 0) (a : D) : smulEquiv D hv a = a • v :=
  LinearMap.toSpanSingleton_apply _ _ _ _

/-- The generator has coordinate one. -/
@[simp] theorem smulEquiv_symm_self (hv : v ≠ 0) : (smulEquiv D hv).symm v = 1 := by
  rw [LinearEquiv.symm_apply_eq, smulEquiv_apply, one_smul]

/-- Multiplying the generator by the coordinate recovers the vector. -/
@[simp] theorem smulEquiv_symm_apply_smul (hv : v ≠ 0) (x : V) :
    (smulEquiv D hv).symm x • v = x := by
  simpa only [smulEquiv_apply] using (smulEquiv D hv).apply_symm_apply x

/-- In coordinates given by a nonzero vector, the endomorphisms of a simple
torsion-free left module are right multiplications. -/
def endAlgEquivOpposite (hv : v ≠ 0) :
    Module.End D V ≃ₐ[R] Dᵐᵒᵖ :=
  ((smulEquiv D hv).symm.conjAlgEquiv R).trans (AlgEquiv.moduleEndSelf R).symm

variable {D} in
/-- Right multiplication by `a` sends the chosen generator to `a • v`. -/
@[simp] theorem endAlgEquivOpposite_symm_apply (hv : v ≠ 0) (a : D) :
    (endAlgEquivOpposite R D hv).symm (op a) v = a • v := by
  simp [endAlgEquivOpposite]

variable {D} in
/-- The coefficient of an endomorphism is determined by its value on the generator. -/
@[simp] theorem endAlgEquivOpposite_apply_smul (hv : v ≠ 0) (f : Module.End D V) :
    (endAlgEquivOpposite R D hv f).unop • v = f v := by
  obtain ⟨a, rfl⟩ := (endAlgEquivOpposite R D hv).symm.surjective f
  simpa using (endAlgEquivOpposite_symm_apply R hv a.unop).symm

end IsSimpleModule
