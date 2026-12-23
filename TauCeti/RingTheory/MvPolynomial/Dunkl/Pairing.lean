/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Dunkl.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.Algebra.MvPolynomial.AevalOfCommute

/-!
# The polynomial Dunkl pairing

The commuting type-A Dunkl operators give the polynomial calculus `TauCeti.dunklEval`.
Evaluating its action at the origin gives the bilinear form `TauCeti.dunklPairing`
on all polynomials, including nonsymmetric ones. Coordinate multiplication and Dunkl
differentiation are adjoint in both directions. In particular the form is symmetric
over any commutative ring, without restrictions on the multiplicity.

For the pairing see M. Rösler, *Dunkl operators: theory and applications*,
arXiv:math/0210366v1, §2.3. We use `MvPolynomial.aevalOfCommute` to evaluate in
the noncommutative endomorphism algebra.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial

variable {R σ τ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
  [Fintype τ] [DecidableEq τ]

/-- Polynomial functional calculus `p ↦ p(D)` for the type-A Dunkl operators. -/
def dunklEval (k : R) : MvPolynomial σ R →ₐ[R] Module.End R (MvPolynomial σ R) :=
  aevalOfCommute (dunkl k) (commute_dunkl k)

@[simp]
theorem dunklEval_X (k : R) (i : σ) : dunklEval k (X i) = dunkl k i := by
  simp [dunklEval]

/-- Renaming intertwines the polynomial calculi for equivalent variable types. -/
theorem rename_dunklEval (k : R) (e : σ ≃ τ) (p q : MvPolynomial σ R) :
    rename e (dunklEval k p q) = dunklEval k (rename e p) (rename e q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r => simp [Module.algebraMap_end_apply]
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp, rename_dunkl]

/-- The Dunkl pairing `[p,q]ₖ = (p(D)q)(0)`. -/
def dunklPairing (k : R) : LinearMap.BilinForm R (MvPolynomial σ R) :=
  (dunklEval k (σ := σ)).toLinearMap.compr₂ (aeval (0 : σ → R)).toLinearMap

theorem dunklPairing_apply (k : R) (p q : MvPolynomial σ R) :
    dunklPairing k p q = constantCoeff (dunklEval k p q) := by
  simp [dunklPairing, LinearMap.compr₂_apply]

@[simp]
theorem dunklPairing_C_left (k r : R) (q : MvPolynomial σ R) :
    dunklPairing k (C r) q = r * constantCoeff q := by
  simp [dunklPairing_apply, Module.algebraMap_end_apply, constantCoeff_smul]

/-- Multiplication in the first slot acts by Dunkl operators in the second. -/
theorem dunklPairing_mul_left (k : R) (p r q : MvPolynomial σ R) :
    dunklPairing k (p * r) q = dunklPairing k p (dunklEval k r q) := by
  simp [dunklPairing_apply]

@[simp]
theorem dunklPairing_C_right (k r : R) (p : MvPolynomial σ R) :
    dunklPairing k p (C r) = constantCoeff p * r := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p i _ => simp [dunklPairing_mul_left]

/-- The pairing is invariant under simultaneous reindexing. -/
@[simp]
theorem dunklPairing_rename (k : R) (e : σ ≃ τ) (p q : MvPolynomial σ R) :
    dunklPairing k (rename e p) (rename e q) = dunklPairing k p q := by
  rw [dunklPairing_apply, ← rename_dunklEval, constantCoeff_rename, dunklPairing_apply]

/-- Renaming by an equivalence is adjoint to renaming by its inverse. -/
theorem dunklPairing_rename_left (k : R) (e : σ ≃ τ) (p : MvPolynomial σ R)
    (q : MvPolynomial τ R) :
    dunklPairing k (rename e p) q = dunklPairing k p (rename e.symm q) := by
  simpa only [rename_rename, e.self_comp_symm, rename_id_apply] using
    dunklPairing_rename k e p (rename e.symm q)

/-- Coordinate multiplication in the second slot is adjoint to Dunkl differentiation
in the first slot. -/
theorem dunklPairing_X_mul_right (k : R) (i : σ) (p q : MvPolynomial σ R) :
    dunklPairing k p (X i * q) = dunklPairing k (dunkl k i p) q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p j hp =>
    rw [dunklPairing_mul_left, dunklEval_X, mul_comm p]
    by_cases h : i = j
    · subst j
      simp only [dunkl_X_self_mul, map_add, map_smul, map_sum, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.sum_apply, hp, dunklPairing_rename_left, Equiv.symm_swap]
      rw [mul_comm (X i), dunklPairing_mul_left, dunklEval_X]
    · rw [dunkl_X_mul_of_ne k h, dunkl_X_mul_of_ne k (Ne.symm h), mul_comm (X j)]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hp,
        dunklPairing_mul_left, dunklEval_X, dunklPairing_rename_left, Equiv.symm_swap,
        Equiv.swap_comm j i]

/-- Symmetry of the polynomial Dunkl pairing for arbitrary multiplicity. -/
theorem isSymm_dunklPairing (k : R) :
    (dunklPairing (σ := σ) k).IsSymm := by
  constructor
  intro p q
  induction p using MvPolynomial.induction_on generalizing q with
  | C r => simp [mul_comm]
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp =>
    rw [dunklPairing_mul_left, dunklEval_X, mul_comm p, dunklPairing_X_mul_right, hp]

/-- Multiplication by any polynomial in the second slot is adjoint to its Dunkl operator
in the first slot. -/
theorem dunklPairing_mul_right (k : R) (p q r : MvPolynomial σ R) :
    dunklPairing k p (q * r) = dunklPairing k (dunklEval k r p) q := by
  rw [(isSymm_dunklPairing k).eq, dunklPairing_mul_left, (isSymm_dunklPairing k).eq]

end TauCeti
