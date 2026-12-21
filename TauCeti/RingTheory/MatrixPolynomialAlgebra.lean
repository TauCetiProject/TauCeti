/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import TauCeti.Algebra.Polynomial.OfFn
public import TauCeti.RingTheory.Polynomial.MulRightAction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Algebra homomorphisms and actions of polynomial matrices

`AlgHom.polyToMatrix` extends a matrix-valued algebra homomorphism coefficientwise,
retaining compatibility with scalars over the polynomial ring.
`TauCeti.matrixPolynomialMulRightAction` lifts the polynomial action by right multiplication
to vectors, using the equivalence between matrices of endomorphisms and vector endomorphisms.
Together these constructions transport polynomial matrix relations to algebra elements.

`TauCeti.rationalFrame` evaluates the scalar and matrix polynomials of a quotient separately
before scaling the matrix value by the inverse of the scalar value.

## Provenance

The coefficientwise extension and matrix action over `Λ[X]` follow
`New.Selmer.exists_ribet_polynomial` (file `src/New/Congruences/FirstOrder/RibetMethod.lean`) in
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial Matrix

/-- Evaluating a finite polynomial of coefficient matrices after converting it to a
matrix of polynomials gives the corresponding sum of scalar multiples. -/
@[simp] theorem TauCeti.matPolyEquiv_symm_ofFn_map_eval {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [DecidableEq R] {m : ℕ} (C : Fin m → Matrix ι ι R) (z : R) :
    (matPolyEquiv.symm (Polynomial.ofFn m C)).map (Polynomial.eval z) =
      ∑ k : Fin m, z ^ (k : ℕ) • C k := by
  rw [matPolyEquiv_symm_map_eval, Polynomial.eval_ofFn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_pow]
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal]

namespace TauCeti

variable {F T ι : Type*} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι] {d m : ℕ}
  (p_c : Fin d → T → F) (P_c : Fin m → T → Matrix ι ι F)

/-- Evaluate the scalar polynomial `p` and matrix polynomial `P` separately at the spectral
parameter `z`, then scale `P(z)` by the totalized inverse of `p(z)`. Where `p(z) ≠ 0`,
this agrees with evaluating the rational-function quotient. -/
noncomputable def rationalFrame (z : F) (t : T) : Matrix ι ι F :=
  ((Polynomial.ofFn d (fun k ↦ p_c k t)).eval z)⁻¹ •
    (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k t))).map (Polynomial.eval z)

@[simp]
theorem rationalFrame_apply (z : F) (t : T) :
    rationalFrame p_c P_c z t =
      ((Polynomial.ofFn d (fun k ↦ p_c k t)).eval z)⁻¹ •
        (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k t))).map (Polynomial.eval z) :=
  (rfl)

/-- The evaluated frame as a function of the coefficient parameter. -/
theorem rationalFrame_eq_inv_smul_sum (z : F) :
    rationalFrame p_c P_c z = fun t ↦
      (∑ k : Fin d, p_c k t * z ^ (k : ℕ))⁻¹ • ∑ k : Fin m, z ^ (k : ℕ) • P_c k t := by
  funext t
  rw [rationalFrame_apply, Polynomial.eval_ofFn, matPolyEquiv_symm_ofFn_map_eval]

/-- The evaluated matrix is a unit wherever the scalar denominator and determinant
of the matrix numerator are nonzero. -/
theorem isUnit_rationalFrame {s : T} {z : F}
    (hp_ne : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z ≠ 0)
    (hP_det : ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map
      (Polynomial.eval z)).det ≠ 0) : IsUnit (rationalFrame p_c P_c z s) := by
  rw [rationalFrame_apply, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp_ne)) hP_det

end TauCeti

namespace AlgHom

variable {R L Λ σ : Type*} [CommSemiring R] [CommSemiring L] [Algebra R L]
  [Semiring Λ] [Algebra R Λ] [Fintype σ] [DecidableEq σ]

attribute [local instance] Polynomial.algebra

/-- The coefficientwise extension `Λ[X] →ₐ[R[X]] Matrix σ σ L[X]` of `ρ : Λ →ₐ[R] Matrix σ σ L`. -/
noncomputable def polyToMatrix (ρ : Λ →ₐ[R] Matrix σ σ L) :
    Λ[X] →ₐ[R[X]] Matrix σ σ L[X] where
  toRingHom := ρ.toRingHom.polyToMatrix
  commutes' q := by
    ext s t k
    simp only [algebraMap_matrix_apply]
    split_ifs <;>
      simp [RingHom.polyToMatrix, matPolyEquiv_symm_apply_coeff, algebraMap_matrix_apply, *]

/-- The underlying ring homomorphism of the extension is Mathlib's `RingHom.polyToMatrix`. -/
theorem toRingHom_polyToMatrix (ρ : Λ →ₐ[R] Matrix σ σ L) :
    (polyToMatrix ρ).toRingHom = ρ.toRingHom.polyToMatrix := (rfl)

/-- Coefficients of the extension are obtained by applying the original matrix homomorphism. -/
@[simp] theorem coeff_polyToMatrix_apply (ρ : Λ →ₐ[R] Matrix σ σ L) (p : Λ[X]) (s t : σ)
    (k : ℕ) : (polyToMatrix ρ p s t).coeff k = ρ (p.coeff k) s t := by
  simp [polyToMatrix, RingHom.polyToMatrix, matPolyEquiv_symm_apply_coeff]

/-- A constant polynomial is sent to the image of its coefficient, with constant entries. -/
@[simp] theorem polyToMatrix_C (ρ : Λ →ₐ[R] Matrix σ σ L) (w : Λ) :
    polyToMatrix ρ (C w) = (ρ w).map C := by
  ext s t k
  simp [coeff_C, apply_ite (ρ · s t)]

/-- The variable is sent to the diagonal matrix with entries `X`. -/
@[simp] theorem polyToMatrix_X (ρ : Λ →ₐ[R] Matrix σ σ L) :
    polyToMatrix ρ X = diagonal fun _ ↦ X := by
  have h := (polyToMatrix ρ).commutes X
  rw [Polynomial.algebraMap_def, coe_mapRingHom, map_X] at h
  rw [h, algebraMap_eq_diagonal]
  congr 1
  ext
  simp [Polynomial.algebraMap_def]

end AlgHom

namespace TauCeti

variable {R Λ N : Type*} [CommSemiring R] [Semiring Λ] [Algebra R Λ]
  [Fintype N] [DecidableEq N]

variable (R) in
/-- Matrices over `Λ[X]` act on vectors through `polynomialMulRightAction R ρ₀`.
Multiplication and addition are preserved by this ring homomorphism. -/
noncomputable def matrixPolynomialMulRightAction (ρ₀ : Λ) :
    Matrix N N Λ[X] →+* Module.End R (N → Λ) :=
  (endVecRingEquivMatrixEnd N R Λ).symm.toRingHom.comp
    (polynomialMulRightAction R ρ₀).mapMatrix

/-- The vector action is the row sum of the entrywise polynomial actions. -/
@[simp] theorem matrixPolynomialMulRightAction_apply (ρ₀ : Λ) (M : Matrix N N Λ[X]) (v : N → Λ)
    (i : N) : matrixPolynomialMulRightAction R ρ₀ M v i =
      ∑ j, polynomialMulRightAction R ρ₀ (M i j) (v j) := (rfl)

attribute [local instance] Polynomial.algebra in
/-- The scalar matrix of `F : R[X]` acts by right multiplication by `aeval ρ₀ F`. -/
@[simp] theorem matrixPolynomialMulRightAction_algebraMap (ρ₀ : Λ) (F : R[X]) (v : N → Λ) :
    matrixPolynomialMulRightAction R ρ₀ (algebraMap R[X] (Matrix N N Λ[X]) F) v =
      fun i ↦ v i * aeval ρ₀ F := by
  ext i
  rw [matrixPolynomialMulRightAction_apply, Finset.sum_eq_single i
    (fun j _ hj ↦ by simp [algebraMap_matrix_apply, Ne.symm hj]) (by simp)]
  simp [algebraMap_matrix_apply, polynomialMulRightAction_map_algebraMap]

end TauCeti
