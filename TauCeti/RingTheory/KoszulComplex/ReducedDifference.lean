/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.DividedDifference
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Derivations on reduction from divided differences

Reduce a divided difference modulo the scalar used for division.
The induced operator is a derivation of the quotient, and commuting
endomorphisms give commuting derivations.
-/

public noncomputable section

namespace TauCeti

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {a : R} (ha : IsSMulRegular A a) (σ : A →ₐ[R] A)
  (hσ : ∀ x, ∃ y, a • y = σ x - x)

local notation "I" => Ideal.span {algebraMap R A a}
local notation "π" => Ideal.Quotient.mk (I)

private theorem mk_smul_zero (x : A) : π (a • x) = 0 := by
  rw [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

private def reducedLinear : Module.End R (A ⧸ I) :=
  ((I).restrictScalars R).liftQ
    ((Ideal.Quotient.mkₐ R (I)).toLinearMap ∘ₗ endDividedDifference ha σ hσ) (by
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (show x ∈ I from hx)
      change π (endDividedDifference ha σ hσ (algebraMap R A a * y)) = 0
      rw [← Algebra.smul_def, map_smul]
      exact mk_smul_zero _)

/-- The ordinary derivation of the quotient obtained from a divided difference. -/
def reducedDifference : Derivation R (A ⧸ I) (A ⧸ I) :=
  Derivation.mk' (reducedLinear ha σ hσ) (by
    intro x y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, smul_eq_mul, smul_eq_mul]
    change π (endDividedDifference ha σ hσ (x * y)) =
      π x * π (endDividedDifference ha σ hσ y) + π y * π (endDividedDifference ha σ hσ x)
    have he : π (σ x) = π x := by
      rw [← sub_eq_zero, ← map_sub, ← smul_endDividedDifference ha σ hσ, mk_smul_zero]
    rw [endDividedDifference_mul, map_add, map_mul, map_mul, he, mul_comm _ (π y)])

@[simp]
theorem reducedDifference_mk (x : A) :
    reducedDifference ha σ hσ (π x) = π (endDividedDifference ha σ hσ x) := by
  rfl

theorem reducedDifference_commute (τ : A →ₐ[R] A) (hτ : ∀ x, ∃ y, a • y = τ x - x)
    (h : Function.Commute σ τ) :
    Function.Commute (reducedDifference ha σ hσ) (reducedDifference ha τ hτ) := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [reducedDifference_mk]
  exact congrArg (π) (DFunLike.congr_fun (endDividedDifference_commute ha σ hσ τ hτ h).eq x)

end TauCeti
