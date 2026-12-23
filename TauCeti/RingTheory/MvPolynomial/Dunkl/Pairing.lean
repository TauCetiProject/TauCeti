/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Dunkl.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The polynomial Dunkl pairing

The commuting type-A Dunkl operators give the polynomial calculus `TauCeti.dunklEval`.
Evaluating its action at the origin gives the bilinear form `TauCeti.dunklPairing`
on all polynomials, including nonsymmetric ones. Coordinate multiplication and Dunkl
differentiation are adjoint in both directions. In particular the form is symmetric
over any commutative ring, without restrictions on the multiplicity.

`TauCeti.eq_dunklPairing_iff` characterizes the pairing by its value at one and
coordinate adjointness.

C. F. Dunkl, *Integral Kernels with Reflection Group Invariance* (1991), Definition 3.4
and Theorem 3.5, introduces the pairing and proves symmetry on homogeneous polynomials
of the same degree. For the pairing on all polynomials see M. Rösler,
*Dunkl operators: theory and applications*, arXiv:math/0210366v1, §2.3.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial

variable {R σ τ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
  [Fintype τ] [DecidableEq τ]

/-- The Dunkl pairing `[p,q]ₖ = (p(D)q)(0)`. -/
def dunklPairing (k : R) : LinearMap.BilinForm R (MvPolynomial σ R) :=
  (dunklEval k (σ := σ)).toLinearMap.compr₂ (aeval (0 : σ → R)).toLinearMap

/-- The pairing extracts the constant coefficient of `p(D)q`. -/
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
  simp [dunklPairing_apply]

@[simp]
theorem dunklPairing_one_left (k : R) (q : MvPolynomial σ R) :
    dunklPairing k 1 q = constantCoeff q := by
  simpa using dunklPairing_C_left k 1 q

@[simp]
theorem dunklPairing_one_right (k : R) (p : MvPolynomial σ R) :
    dunklPairing k p 1 = constantCoeff p := by
  simp [dunklPairing_apply]

/-- Normalization at one and coordinate adjointness characterize the Dunkl pairing. -/
theorem eq_dunklPairing_iff (k : R) (B : LinearMap.BilinForm R (MvPolynomial σ R)) :
    B = dunklPairing k ↔ (∀ q, B 1 q = constantCoeff q) ∧
      ∀ p i q, B (p * X i) q = B p (dunkl k i q) := by
  constructor
  · rintro rfl
    exact ⟨dunklPairing_one_left k, fun p i q ↦ by simp [dunklPairing_mul_left]⟩
  rintro ⟨h1, hX⟩
  apply LinearMap.ext₂
  intro p q
  induction p using MvPolynomial.induction_on generalizing q with
  | C r =>
    rw [← mul_one (C r), ← smul_eq_C_mul, LinearMap.map_smul₂, h1]
    simp
  | add p r hp hr => simp only [LinearMap.map_add₂, hp, hr]
  | mul_X p i hp => rw [hX, hp, dunklPairing_mul_left, dunklEval_X]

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
private theorem dunklPairing_X_mul_right (k : R) (i : σ) (p q : MvPolynomial σ R) :
    dunklPairing k p (X i * q) = dunklPairing k (dunkl k i p) q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p j hp =>
    have transfer : dunklPairing k p (X i * dunkl k j q) =
        dunklPairing k (X j * dunkl k i p) q := by
      calc
        _ = dunklPairing k (dunkl k i p) (dunkl k j q) := hp _
        _ = dunklPairing k (dunkl k i p * X j) q := by
          rw [dunklPairing_mul_left, dunklEval_X]
        _ = _ := by rw [mul_comm (X j)]
    rw [dunklPairing_mul_left, dunklEval_X, mul_comm p]
    by_cases h : i = j
    · subst j
      simp only [dunkl_X_self_mul, LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_sum₂]
      simp only [map_add, map_smul, map_sum, transfer, dunklPairing_rename_left, Equiv.symm_swap]
    · rw [dunkl_X_mul_of_ne k h, dunkl_X_mul_of_ne k (Ne.symm h)]
      simp only [LinearMap.map_sub₂, LinearMap.map_smul₂]
      simp only [map_sub, map_smul, transfer, dunklPairing_rename_left, Equiv.symm_swap,
        Equiv.swap_comm j i]

/-- Symmetry of the polynomial Dunkl pairing for arbitrary multiplicity. -/
theorem isSymm_dunklPairing (k : R) :
    (dunklPairing (σ := σ) k).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_iff_flip, eq_dunklPairing_iff]
  constructor
  · intro q
    simp
  · intro p i q
    rw [LinearMap.BilinForm.flip_apply, mul_comm p, dunklPairing_X_mul_right,
      LinearMap.BilinForm.flip_apply]

/-- Multiplication by any polynomial in the second slot is adjoint to its Dunkl operator
in the first slot. -/
theorem dunklPairing_mul_right (k : R) (p q r : MvPolynomial σ R) :
    dunklPairing k p (q * r) = dunklPairing k (dunklEval k r p) q := by
  rw [(isSymm_dunklPairing k).eq, dunklPairing_mul_left, (isSymm_dunklPairing k).eq]

end TauCeti
