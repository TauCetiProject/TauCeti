/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.DifferentialOperator.PrincipalParts.Basic
public import TauCeti.RingTheory.Kaehler.Polynomial.Diagonal
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Polynomial.Truncated.Basic

/-!
# Principal parts of a polynomial algebra

Principal parts of `R[X]` identify with the truncated Taylor polynomial quotient, and the
universal jet maps a polynomial `f` to the class of `f(X + T)`, where `T` is the outer variable.
Its coefficients through order `m` are the Hasse derivatives of `f`.

Adapted from Tau Ceti PR #43231 by mo271, revision e185939.
-/

public section

noncomputable section

open Finset Polynomial
open scoped TensorProduct

namespace TauCeti
namespace PrincipalParts

variable (R : Type*) [CommRing R]

/-- Over any commutative ring `R`, `PrincipalParts R R[X] R[X] m` is `R[X]`-linearly isomorphic to
the truncated Taylor polynomial quotient `R[X][X] ⧸ Ideal.span {X ^ (m + 1)}`. -/
def polynomialSelfEquiv (m : ℕ) :
    PrincipalParts R R[X] R[X] m ≃ₗ[R[X]] R[X][X] ⧸ Ideal.span {(X : R[X][X]) ^ (m + 1)} :=
  selfEquiv R R[X] m ≪≫ₗ (polynomialPrincipalPartsAlgEquiv R m).toLinearEquiv

@[simp]
theorem polynomialSelfEquiv_mkQ (m : ℕ) (z : R[X] ⊗[R] R[X]) :
    polynomialSelfEquiv R m (mkQ R R[X] R[X] m z) =
      Ideal.Quotient.mk _ (polynomialTensorTaylorEquiv R z) := by
  simp [polynomialSelfEquiv]

@[simp]
theorem polynomialSelfEquiv_symm_mk (m : ℕ) (p : R[X][X]) :
    (polynomialSelfEquiv R m).symm (Ideal.Quotient.mk _ p) =
      mkQ R R[X] R[X] m ((polynomialTensorTaylorEquiv R).symm p) := by
  apply (polynomialSelfEquiv R m).injective
  simp

@[simp]
theorem polynomialSelfEquiv_jet_X_sub_X_smul_jet_one (m : ℕ) :
    polynomialSelfEquiv R m (jet R R[X] R[X] m X - (X : R[X]) • jet R R[X] R[X] m 1) =
      Ideal.Quotient.mk (Ideal.span {(X : R[X][X]) ^ (m + 1)}) (X : R[X][X]) := by
  rw [jet_apply, ← mkQ_tmul, ← map_sub, polynomialSelfEquiv_mkQ,
    polynomialTensorTaylorEquiv_one_tmul_X_sub_X_tmul_one]

/-- The jet of a polynomial is the class of its Taylor translate in the outer variable. -/
@[simp]
theorem polynomialSelfEquiv_jet_eq_taylor (m : ℕ) (f : R[X]) :
    polynomialSelfEquiv R m (jet R R[X] R[X] m f) =
      Ideal.Quotient.mk _ (taylor (X : R[X]) (f.map C)) := by
  rw [jet_apply, polynomialSelfEquiv_mkQ, polynomialTensorTaylorEquiv_tmul, one_smul]

/-- Under `polynomialSelfEquiv R m`, the universal `m`-jet of `f : R[X]` is the truncated
Hasse-Taylor expansion `∑ k ∈ range (m + 1), hasseDeriv k f • mk (X ^ k)`. -/
theorem polynomialSelfEquiv_jet (m : ℕ) (f : R[X]) :
    polynomialSelfEquiv R m (jet R R[X] R[X] m f) =
      ∑ k ∈ Finset.range (m + 1),
        hasseDeriv k f • Ideal.Quotient.mk (Ideal.span {(X : R[X][X]) ^ (m + 1)}) (X ^ k) := by
  rw [polynomialSelfEquiv_jet_eq_taylor]
  have hsum :
      (∑ k ∈ Finset.range (m + 1),
        hasseDeriv k f • Ideal.Quotient.mk (Ideal.span {(X : R[X][X]) ^ (m + 1)}) (X ^ k)) =
      Ideal.Quotient.mk _ (∑ k ∈ Finset.range (m + 1), C (hasseDeriv k f) * X ^ k) := by
    simp only [map_sum, ← smul_eq_C_mul, Ideal.Quotient.mk_smul]
  rw [hsum]
  -- `AdjoinRoot (X ^ (m + 1))` is by definition the quotient by `Ideal.span {X ^ (m + 1)}`.
  refine AdjoinRoot.mk_X_pow_eq_mk_iff.mpr fun d hd ↦ ?_
  simp [hd, taylor_coeff, hasseDeriv_map, eval_map, coeff_X_pow]

/-- Under `polynomialSelfEquiv R m`, the universal `m`-jet of a constant polynomial `C r` is
`C (C r)` in the truncated Taylor quotient. -/
theorem polynomialSelfEquiv_jet_C (m : ℕ) (r : R) :
    polynomialSelfEquiv R m (jet R R[X] R[X] m (C r)) =
      Ideal.Quotient.mk (Ideal.span {(X : R[X][X]) ^ (m + 1)}) (C (C r)) := by
  rw [polynomialSelfEquiv_jet_eq_taylor, Polynomial.map_C, taylor_C]

/-- Under `polynomialSelfEquiv R m`, the universal `m`-jet of `1` is `1`. -/
theorem polynomialSelfEquiv_jet_one (m : ℕ) :
    polynomialSelfEquiv R m (jet R R[X] R[X] m 1) = 1 := by
  simp

/-- Under `polynomialSelfEquiv R m`, the universal `m`-jet of `X` is `X + C X` in the truncated
Taylor quotient. -/
theorem polynomialSelfEquiv_jet_X (m : ℕ) :
    polynomialSelfEquiv R m (jet R R[X] R[X] m X) =
      Ideal.Quotient.mk (Ideal.span {(X : R[X][X]) ^ (m + 1)}) (X + C X) := by
  rw [polynomialSelfEquiv_jet_eq_taylor, Polynomial.map_X, taylor_X]

end PrincipalParts

end TauCeti
