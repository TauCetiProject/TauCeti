/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.PointedSection
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.AlgebraTower
import TauCeti.Algebra.QuadraticAlgebra.AdjoinRoot

/-!
# Polynomial coordinates of a pointed node

Write `u, v` for the two coordinates on the quadratic chart of Knudsen,
*A closer look at the stacks of stable pointed curves*, §3, Key Example
(arXiv:1106.1588v2). Division in the first variable writes each element uniquely
as `p(v) + u q(v)`. The second variable has unrestricted degree.

* `rootBasis` and `monomialBasis` give the ordered bases over the polynomial
  ring and over the original coefficient ring, including over the zero ring.
* `polynomialCoords` records the two polynomials. Multiplication by the section
  coordinates and the numerator of the dual generator can thus be computed
  before evaluating the second polynomial at the marked point.
-/

public noncomputable section

namespace TauCeti.PointedNodeRing

open Polynomial Module
open BinaryQuadraticForm (nodeForm eval_nodeForm)

variable {A : Type*} [CommRing A] (γ δ s t : A)

local notation "R" => PointedNodeRing γ δ s t
local notation "u" => coordX γ δ s t
local notation "v" => coordY γ δ s t
local notation "ι" => algebraMap A R
local notation "φ" => AdjoinRoot.of (pointedNodePolynomial γ δ s t)

private theorem exists_rootBasis :
    ∃ B : Basis (Fin 2) A[X] R, ∀ i, B i = u ^ i.val := by
  unfold PointedNodeRing
  rw [← root_eq_coordX, pointedNodePolynomial_def]
  refine ⟨QuadraticAlgebra.adjoinRootBasis _ _, Fin.forall_fin_two.2 ?_⟩
  simp

/-- The basis over the inner polynomial ring, ordered as one followed by the root. -/
def rootBasis : Basis (Fin 2) A[X] R :=
  (exists_rootBasis γ δ s t).choose

@[simp]
theorem rootBasis_apply (i : Fin 2) : rootBasis γ δ s t i = u ^ i.val :=
  (exists_rootBasis γ δ s t).choose_spec i

/-- The untruncated monomials in the second coordinate, with or without a factor of the root. -/
def monomialBasis : Basis (ℕ × Fin 2) A R :=
  (basisMonomials A).smulTower (rootBasis γ δ s t)

theorem monomialBasis_def :
    monomialBasis γ δ s t = (basisMonomials A).smulTower (rootBasis γ δ s t) :=
  (rfl)

@[simp]
theorem monomialBasis_apply (i : ℕ × Fin 2) :
    monomialBasis γ δ s t i = v ^ i.1 * u ^ i.2.val := by
  simp only [monomialBasis_def, Basis.smulTower_apply, coe_basisMonomials, rootBasis_apply,
    monomial_one_right_eq_X_pow, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_pow,
    of_X_eq_coordY]

theorem monomialBasis_repr (r : R) (n : ℕ) (i : Fin 2) :
    (monomialBasis γ δ s t).repr r (n, i) =
      (basisMonomials A).repr ((rootBasis γ δ s t).repr r i) n := by
  rw [monomialBasis_def, Basis.smulTower_repr_mk]

/-- Ordered polynomial coefficients of the constant and linear terms in the root. -/
def polynomialCoords : R ≃ₗ[A[X]] A[X] × A[X] :=
  (rootBasis γ δ s t).equivFun.trans (LinearEquiv.finTwoArrow A[X] A[X])

local notation "E" => polynomialCoords γ δ s t

theorem polynomialCoords_apply (r : R) :
    E r = ((rootBasis γ δ s t).repr r 0, (rootBasis γ δ s t).repr r 1) := by
  simp [polynomialCoords, Basis.equivFun_apply]

/-- Inverse in the native quotient. Keep this explicit so simplification first cancels
compositions of the equivalence and its inverse. -/
theorem polynomialCoords_symm_apply (z : A[X] × A[X]) :
    (E).symm z = φ z.1 + u * φ z.2 := by
  rw [polynomialCoords, LinearEquiv.symm_trans_apply, Basis.equivFun_symm_apply, Fin.sum_univ_two]
  simp [Algebra.smul_def, AdjoinRoot.algebraMap_eq, mul_comm]

/-- Reconstruction in the native quotient. -/
@[simp]
theorem of_add_coordX_mul_of_polynomialCoords (r : R) :
    φ (E r).1 + u * φ (E r).2 = r := by
  rw [← polynomialCoords_symm_apply, LinearEquiv.symm_apply_apply]

/-- Monic normal form, with no bound on the degrees of the two polynomials. -/
theorem existsUnique_polynomialCoords (r : R) :
    ∃! z : A[X] × A[X], r = φ z.1 + u * φ z.2 := by
  simpa only [polynomialCoords_symm_apply, eq_comm] using (E).symm.bijective.existsUnique r

@[simp]
theorem polynomialCoords_of_add_coordX_mul_of (p q : A[X]) :
    E (φ p + u * φ q) = (p, q) := by
  simpa only [polynomialCoords_symm_apply] using (E).apply_symm_apply (p, q)

@[simp]
theorem polynomialCoords_of (p : A[X]) : E (φ p) = (p, 0) := by
  simpa using polynomialCoords_of_add_coordX_mul_of γ δ s t p 0

@[simp]
theorem polynomialCoords_coordX : E u = (0, 1) := by
  simpa using polynomialCoords_of_add_coordX_mul_of γ δ s t 0 1

@[simp]
theorem polynomialCoords_coordY : E v = (X, 0) := by
  rw [← of_X_eq_coordY, polynomialCoords_of]

@[simp]
theorem polynomialCoords_algebraMap (a : A) : E (ι a) = (C a, 0) := by
  rw [← of_C, polynomialCoords_of]

@[simp]
theorem polynomialCoords_one : E 1 = (1, 0) := by
  simpa only [map_one] using polynomialCoords_of γ δ s t 1

/-- The first section generator has constant coefficient `-C s` and linear coefficient one. -/
@[simp]
theorem polynomialCoords_coordX_sub : E (u - ι s) = (-C s, 1) := by
  rw [map_sub, polynomialCoords_coordX, polynomialCoords_algebraMap]
  simp [Prod.mk_sub_mk]

theorem polynomialCoords_of_mul (p : A[X]) (r : R) :
    E (φ p * r) = (p * (E r).1, p * (E r).2) := by
  rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul]
  exact Prod.ext rfl rfl

/-- Multiplication by `v - t` multiplies both coordinates by `X - C t`, so both
vanish upon evaluation at `t`. -/
theorem polynomialCoords_coordY_sub_mul (r : R) :
    E ((v - ι t) * r) = ((X - C t) * (E r).1, (X - C t) * (E r).2) := by
  rw [← of_X_eq_coordY, ← of_C, ← map_sub, polynomialCoords_of_mul]

/-- The action of the root in polynomial coordinates is the companion matrix of the
defining monic quadratic. -/
theorem polynomialCoords_coordX_mul (r : R) :
    E (u * r) = ((C ((nodeForm γ δ).eval s t) - C δ * X ^ 2) * (E r).2,
      (E r).1 - C γ * X * (E r).2) := by
  have h := eval_coordX_coordY γ δ s t
  rw [eval_nodeForm] at h
  apply (E).symm.injective
  rw [LinearEquiv.symm_apply_apply, polynomialCoords_symm_apply]
  simp only [map_sub, map_mul, map_pow, of_C, of_X_eq_coordY, ← h]
  conv_lhs => arg 2; rw [← of_add_coordX_mul_of_polynomialCoords γ δ s t r]
  ring

/-- Second coefficient after multiplication by the first section coordinate. -/
theorem polynomialCoords_coordX_sub_mul_snd (r : R) :
    (E ((u - ι s) * r)).2 = (E r).1 - (C s + C γ * X) * (E r).2 := by
  rw [sub_mul, map_sub, ← of_C, polynomialCoords_of_mul, polynomialCoords_coordX_mul]
  simp only [Prod.snd_sub]
  ring

/-- Coordinates of the numerator of Knudsen's dual generator. -/
@[simp]
theorem polynomialCoords_dualNumerator :
    E (u + ι s + ι γ * ι t) = (C (s + γ * t), 1) := by
  apply (E).symm.injective
  rw [LinearEquiv.symm_apply_apply, polynomialCoords_symm_apply]
  simp [add_assoc, add_comm]

/-- The linear coefficient of a multiple of the dual numerator. -/
theorem polynomialCoords_dualNumerator_mul_snd (r : R) :
    (E ((u + ι s + ι γ * ι t) * r)).2 =
      (E r).1 + (C (s + γ * t) - C γ * X) * (E r).2 := by
  have hb : u + ι s + ι γ * ι t = u + φ (C (s + γ * t)) := by
    simp [add_assoc]
  rw [hb, add_mul, map_add, polynomialCoords_coordX_mul, polynomialCoords_of_mul]
  simp only [Prod.snd_add]
  ring

end TauCeti.PointedNodeRing
