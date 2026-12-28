/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

/-!
# Evaluation at one on the associated graded ring of power series

For the `(X)`-adic filtration of `R⟦X⟧`, evaluating the initial form of a series in degree
`n` at one just extracts its coefficient of `X ^ n`. This defines a ring homomorphism
`PowerSeries.associatedGradedEvalOne` on the direct sum of the graded pieces. For a formal
curve, composing the induced map on associated graded rings with this evaluation gives
a point of the tangent cone.
-/

public section

noncomputable section

namespace PowerSeries

open Ideal AssociatedGraded

variable {R : Type*} [CommRing R]

/-- Coefficient extraction on the quotient `(X)^n / (X)^(n+1)`. -/
private def gradedPieceCoeff (n : ℕ) :
    (Ideal.span {(X : R⟦X⟧)}).GradedPiece n →+ R :=
  let I := Ideal.span {(X : R⟦X⟧)}
  let J := Submodule.comap (I ^ n).subtype (I ^ (n + 1))
  QuotientAddGroup.lift J.toAddSubgroup
    ((coeff (R := R) n).toAddMonoidHom.comp (I ^ n).subtype.toAddMonoidHom) fun f hf ↦ by
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.subtype_apply,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf
      exact AddMonoidHom.mem_ker.mpr (X_pow_dvd_iff.mp hf n (Nat.lt_succ_self n))

private theorem gradedPieceCoeff_mk {n : ℕ} (f : ↥(Ideal.span {(X : R⟦X⟧)} ^ n)) :
    gradedPieceCoeff n (Submodule.Quotient.mk f) = coeff n (f : R⟦X⟧) :=
  rfl

/-- Evaluation at one on the associated graded ring of the `(X)`-adic filtration.
The class of `X` in degree one maps to one. -/
def associatedGradedEvalOne (R : Type*) [CommRing R] :
    (Ideal.span {(X : R⟦X⟧)}).AssociatedGraded →+* R :=
  DirectSum.toSemiring gradedPieceCoeff
    (by rw [gradedGOne_one, ← gradedAlgebraMap₀_one, gradedAlgebraMap₀_apply,
      gradedPieceCoeff_mk]; simp)
    (fun {i j} x y ↦ by
      induction x using Submodule.Quotient.induction_on with | _ x =>
      induction y using Submodule.Quotient.induction_on with | _ y =>
      rw [gradedGMul_mul, gradedMul_mk, gradedPieceCoeff_mk, gradedPieceCoeff_mk,
        gradedPieceCoeff_mk]
      obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      dsimp only
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx hy
      obtain ⟨f, hf⟩ := hx
      obtain ⟨g, hg⟩ := hy
      rw [hf, hg, mul_mul_mul_comm, ← pow_add]
      simp [coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply])

/-- Evaluation of a homogeneous class extracts the coefficient in its degree. -/
@[simp]
theorem associatedGradedEvalOne_mk {n : ℕ} (f : ↥(Ideal.span {(X : R⟦X⟧)} ^ n)) :
    associatedGradedEvalOne R (Ideal.AssociatedGraded.mk _ n f) = coeff n (f : R⟦X⟧) := by
  rw [associatedGradedEvalOne, mk_apply, DirectSum.toSemiring_of, gradedPieceCoeff_mk]

/-- Evaluation on degree zero is the constant coefficient. -/
@[simp]
theorem associatedGradedEvalOne_algebraMap (f : R⟦X⟧) :
    associatedGradedEvalOne R (algebraMap R⟦X⟧ _ f) = constantCoeff f := by
  rw [← mk_zero ⟨f, Ideal.mem_pow_zero _ _⟩, associatedGradedEvalOne_mk,
    coeff_zero_eq_constantCoeff_apply]

end PowerSeries
