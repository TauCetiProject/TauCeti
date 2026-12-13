/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Cofactor forms of monomials at points

For `q` points `p s ∈ A ^ σ` and `q + 1` exponents `μ l`, the cofactor form
`TauCeti.cofactorForm p μ` is the `(q + 1) × (q + 1)` determinant whose first row is the monomials
`μ l` and whose other rows are their values at the points, expanded along the first row. Its value
at a point `x` is the determinant of the values of the monomials at `x` and the `p s`.

## Main declarations

* `TauCeti.cofactorForm`, with its first-row expansion `TauCeti.cofactorForm_def`.
* `TauCeti.isHomogeneous_cofactorForm` and `TauCeti.cofactorForm_mem_restrictSupport`: degree and
  support.
* `TauCeti.map_cofactorForm`: the image along a ring map is the cofactor form at the image points.
* `TauCeti.eval_cofactorForm`: the value at `x` is the determinant at the points `x, p 0, …`.
* `TauCeti.coeff_cofactorForm`: for distinct `μ l`, the coefficient of `μ l` is the signed minor.

## References

* Ported from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), file
  `src/Lib/Shimura/ThetaModuli/FlatClosure.lean` (`cofactorForm`, with its evaluation and
  coefficient steps from `IsCutOut.map_cofactorForm_mem` and
  `IsCutOut.ncard_diff_leadingExponents_le`).
-/

public section

noncomputable section

open MvPolynomial Matrix

namespace TauCeti

variable {σ A : Type*} [CommRing A]

/-- The determinant whose first row is the `q + 1` monomials `μ l` and whose other rows are their
values at the `q` points `p s`, expanded along the first row. -/
def cofactorForm {q : ℕ} (p : Fin q → σ → A) (μ : Fin (q + 1) → σ →₀ ℕ) : MvPolynomial σ A :=
  ∑ l : Fin (q + 1),
    ((of fun s b : Fin q ↦ eval (p s) (monomial (μ (l.succAbove b)) 1)).det * (-1) ^ l.val) •
      monomial (μ l) 1

/-- The defining first-row expansion of `TauCeti.cofactorForm`. -/
theorem cofactorForm_def {q : ℕ} (p : Fin q → σ → A) (μ : Fin (q + 1) → σ →₀ ℕ) :
    cofactorForm p μ = ∑ l : Fin (q + 1),
      ((of fun s b : Fin q ↦ eval (p s) (monomial (μ (l.succAbove b)) 1)).det * (-1) ^ l.val) •
        monomial (μ l) 1 :=
  (rfl)

/-- The cofactor form of monomials of degree `d` is a form of degree `d`. -/
theorem isHomogeneous_cofactorForm {q d : ℕ} (p : Fin q → σ → A) {μ : Fin (q + 1) → σ →₀ ℕ}
    (hμ : ∀ l, (μ l).degree = d) : (cofactorForm p μ).IsHomogeneous d := by
  rw [cofactorForm_def]
  exact Submodule.sum_smul_mem (homogeneousSubmodule σ A d) _ fun l _ ↦
    isHomogeneous_monomial 1 (hμ l)

/-- The cofactor form of monomials in a set `S` is supported on `S`. -/
theorem cofactorForm_mem_restrictSupport {q : ℕ} (p : Fin q → σ → A) {μ : Fin (q + 1) → σ →₀ ℕ}
    {S : Set (σ →₀ ℕ)} (hμ : ∀ l, μ l ∈ S) : cofactorForm p μ ∈ restrictSupport A S := by
  rw [cofactorForm_def]
  exact Submodule.sum_smul_mem _ _ fun l _ ↦ (monomial_mem_restrictSupport A).mpr (.inl (hμ l))

/-- The image of a cofactor form along a ring map `ρ` is the cofactor form at the images of the
points. -/
@[simp]
theorem map_cofactorForm {B : Type*} [CommRing B] (ρ : A →+* B) {q : ℕ} (p : Fin q → σ → A)
    (μ : Fin (q + 1) → σ →₀ ℕ) : (cofactorForm p μ).map ρ = cofactorForm (fun s ↦ ρ ∘ p s) μ := by
  simp [cofactorForm_def, smul_eq_C_mul, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map,
    map_eval, Function.comp_def]

/-- The value of a cofactor form at a point `x` is the determinant of the values of the monomials
`μ l` at the `q + 1` points `x, p 0, …, p (q - 1)`. -/
@[simp]
theorem eval_cofactorForm {q : ℕ} (p : Fin q → σ → A) (μ : Fin (q + 1) → σ →₀ ℕ) (x : σ → A) :
    eval x (cofactorForm p μ) =
      (of fun s l : Fin (q + 1) ↦ eval (vecCons x p s) (monomial (μ l) 1)).det := by
  -- Expand the determinant along its first row, the row of the point `x`.
  rw [det_succ_row_zero, cofactorForm_def]
  simp only [map_sum, smul_eval]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  -- Row `0` is at `vecCons x p 0 = x` and the minor is at the points `vecCons x p s.succ = p s`.
  have h_row : of (fun s l ↦ eval (vecCons x p s) (monomial (μ l) 1)) 0 l =
      eval x (monomial (μ l) 1) := by
    simp
  have h_minor : (of fun s l ↦ eval (vecCons x p s) (monomial (μ l) 1)).submatrix Fin.succ
      l.succAbove = of fun s b ↦ eval (p s) (monomial (μ (l.succAbove b)) 1) := by
    ext s b
    simp
  rw [h_row, h_minor, mul_rotate]

/-- For distinct monomials `μ l`, the coefficient of `μ l` in the cofactor form is the signed minor
of the other monomials at the points. -/
theorem coeff_cofactorForm {q : ℕ} (p : Fin q → σ → A) {μ : Fin (q + 1) → σ →₀ ℕ}
    (hμ : Function.Injective μ) (l : Fin (q + 1)) :
    (cofactorForm p μ).coeff (μ l) =
      (of fun s b : Fin q ↦ eval (p s) (monomial (μ (l.succAbove b)) 1)).det * (-1) ^ l.val := by
  classical
  simp [cofactorForm_def, coeff_monomial, hμ.eq_iff]

end TauCeti
