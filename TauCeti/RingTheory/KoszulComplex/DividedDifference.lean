/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.DividedOperators
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Divided differences of algebra endomorphisms

An endomorphism congruent to the identity modulo a regular scalar gives
a divided difference satisfying the twisted Leibniz rule. In any target
annihilated by the scalar this gives an ordinary derivation.
-/

public noncomputable section

namespace TauCeti

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {a : R} (ha : IsSMulRegular A a) (σ : A →ₐ[R] A)
  (hσ : ∀ x, ∃ y, a • y = σ x - x)

/-- The divided difference of an algebra endomorphism congruent to the identity. -/
def endDividedDifference : Module.End R A :=
  dividedEnd ha (σ.toLinearMap - 1) hσ

@[simp]
theorem smul_endDividedDifference (x : A) : a • endDividedDifference ha σ hσ x = σ x - x :=
  smul_dividedEnd_apply ha (σ.toLinearMap - 1) hσ x

@[simp]
theorem endDividedDifference_one : endDividedDifference ha σ hσ 1 = 0 := by
  apply ha
  change a • endDividedDifference ha σ hσ 1 = a • (0 : A)
  rw [smul_endDividedDifference, map_one, sub_self, smul_zero]

theorem endDividedDifference_mul (x y : A) :
    endDividedDifference ha σ hσ (x * y) =
      σ x * endDividedDifference ha σ hσ y + endDividedDifference ha σ hσ x * y := by
  apply ha
  beta_reduce
  rw [smul_endDividedDifference, map_mul, smul_add, ← mul_smul_comm, ← smul_mul_assoc,
    smul_endDividedDifference, smul_endDividedDifference, mul_sub, sub_mul, sub_add_sub_cancel]

theorem endDividedDifference_commute (τ : A →ₐ[R] A) (hτ : ∀ x, ∃ y, a • y = τ x - x)
    (h : Function.Commute σ τ) :
    Commute (endDividedDifference ha σ hσ) (endDividedDifference ha τ hτ) := by
  have e : Commute (σ.toLinearMap : Module.End R A) τ.toLinearMap :=
    LinearMap.ext fun x ↦ h x
  exact dividedEnd_commute ha _ hσ _ hτ ((e.sub_right (Commute.one_right _)).sub_left
    (Commute.one_left _))

variable {M : Type*} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  (f : A →ₗ[A] M) (hf : ∀ x, f (a • x) = 0)

/-- A divided difference specializes to a relative derivation after reduction. -/
def endDividedDifferenceDerivation : Derivation R A M :=
  Derivation.mk' (f.restrictScalars R ∘ₗ endDividedDifference ha σ hσ) (by
    intro x y
    change f (endDividedDifference ha σ hσ (x * y)) =
      x • f (endDividedDifference ha σ hσ y) + y • f (endDividedDifference ha σ hσ x)
    rw [endDividedDifference_mul, map_add, mul_comm _ y, ← smul_eq_mul, ← smul_eq_mul,
      map_smul, map_smul]
    congr 1
    rw [← map_smul f, ← map_smul f, ← sub_eq_zero, ← map_sub, ← sub_smul,
      ← smul_endDividedDifference ha σ hσ, smul_assoc, hf])

theorem endDividedDifferenceDerivation_apply (x : A) :
    endDividedDifferenceDerivation ha σ hσ f hf x = f (endDividedDifference ha σ hσ x) := by
  rfl

end TauCeti
