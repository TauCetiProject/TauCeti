/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.BraidPolynomial

import Mathlib.Tactic.Ring

/-!
# Rescaling quiver Hecke parameters

A change of dot coordinates by units `μ i` and of distinct-colour crossings by units
`κ i j` changes the parameter polynomial to
`Q' i j (u,v) = κ i j * κ j i * Q i j (μ i ⁻¹ * u, μ j ⁻¹ * v)`.
This module constructs the resulting Rouquier parameter family, including its leading
units and lower coefficients, over any commutative ring. Rescalings compose and are
invertible, and commute with change of coefficient ring.

The quadratic identity `Q' i j (μ i * u, μ j * v) = κ i j * κ j i * Q i j (u,v)`
and the corresponding three-variable braid identity supply the polynomial identities
needed to change dot and crossing generators in a quiver Hecke presentation. The braid
polynomial acquires the additional factor `μ i ⁻¹`, since its denominator uses two dots
of colour `i`. No homogeneity or domain hypothesis is needed.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §§1–2.
-/

public section

namespace TauCeti.KLR.Parameters

open MvPolynomial

variable {I k k' : Type*} [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-- Change dot coordinates by `μ` and distinct-colour crossings by `κ`.
The two ordered crossing scales enter symmetrically, so no symmetry assumption on `κ`
is needed, even at disconnected colours. -/
def rescale (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) : Parameters A k where
  t i j h := κ i j h * κ j i h.symm * P.t i j h * (μ i)⁻¹ ^ edgeDegree A i j
  t_symm i j h hz := by
    have hz' := (A.zero_comm i j).mp hz
    simp only [(edgeDegree_eq_zero_iff A h).2 hz,
      (edgeDegree_eq_zero_iff A h.symm).2 hz', pow_zero, mul_one]
    rw [P.t_symm i j h hz, mul_comm (κ i j h) (κ j i h.symm)]
  s i j h p q := (κ i j h : k) * (κ j i h.symm : k) * P.s i j h p q *
    ((μ i)⁻¹ : kˣ) ^ (p : ℕ) * ((μ j)⁻¹ : kˣ) ^ (q : ℕ)
  s_symm i j h p q := by
    rw [P.s_symm i j h p q]
    ring

@[simp]
theorem rescale_t (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) (i j : I) (h : i ≠ j) :
    (P.rescale μ κ).t i j h =
      κ i j h * κ j i h.symm * P.t i j h * (μ i)⁻¹ ^ edgeDegree A i j := (rfl)

@[simp]
theorem rescale_s (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    (i j : I) (h : i ≠ j) (p q) :
    (P.rescale μ κ).s i j h p q =
      (κ i j h : k) * (κ j i h.symm : k) * P.s i j h p q *
        ((μ i)⁻¹ : kˣ) ^ (p : ℕ) * ((μ j)⁻¹ : kˣ) ^ (q : ℕ) := (rfl)

/-- Unit scales leave the parameter family unchanged. -/
@[simp]
theorem rescale_one : P.rescale (fun _ ↦ 1) (fun _ _ _ ↦ 1) = P := by
  ext <;> simp

/-- Successive changes of dot and crossing scales multiply the corresponding units. -/
theorem rescale_rescale (μ μ' : I → kˣ) (κ κ' : ∀ i j : I, i ≠ j → kˣ) :
    (P.rescale μ κ).rescale μ' κ' =
      P.rescale (fun i ↦ μ i * μ' i) (fun i j h ↦ κ i j h * κ' i j h) := by
  ext
  · simp only [rescale_t, mul_inv_rev, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow]
    ring
  · simp only [rescale_s, mul_inv_rev, Units.val_mul, mul_pow]
    ring

/-- Inverting all the scales undoes rescaling. -/
@[simp]
theorem rescale_rescale_inv (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) :
    (P.rescale μ κ).rescale (fun i ↦ (μ i)⁻¹) (fun i j h ↦ (κ i j h)⁻¹) = P := by
  rw [rescale_rescale]
  simp

/-- Rescaling is an equivalence of parameter families, with inverse obtained by inverting
all dot and crossing scales. -/
def rescaleEquiv (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) :
    Parameters A k ≃ Parameters A k where
  toFun P := P.rescale μ κ
  invFun P := P.rescale (fun i ↦ (μ i)⁻¹) (fun i j h ↦ (κ i j h)⁻¹)
  left_inv P := P.rescale_rescale_inv μ κ
  right_inv P := by
    simpa using P.rescale_rescale_inv (fun i ↦ (μ i)⁻¹) (fun i j h ↦ (κ i j h)⁻¹)

@[simp]
theorem rescaleEquiv_apply (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    (P : Parameters A k) : rescaleEquiv μ κ P = P.rescale μ κ := (rfl)

@[simp]
theorem rescaleEquiv_symm (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) :
    (rescaleEquiv (A := A) μ κ).symm =
      rescaleEquiv (fun i ↦ (μ i)⁻¹) (fun i j h ↦ (κ i j h)⁻¹) := by
  ext P <;> rfl

/-- Parameter rescaling commutes with arbitrary changes of coefficient ring. -/
theorem map_rescale (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) (f : k →+* k') :
    (P.rescale μ κ).map f = (P.map f).rescale
      (fun i ↦ Units.map f.toMonoidHom (μ i))
      (fun i j h ↦ Units.map f.toMonoidHom (κ i j h)) := by
  ext <;> simp [map_mul, map_pow]

/-- The quadratic polynomial after rescaling is a scalar multiple of the original
polynomial in the inverse dot coordinates. -/
theorem Q_rescale (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    {i j : I} (h : i ≠ j) :
    (P.rescale μ κ).Q i j = C ((κ i j h : k) * (κ j i h.symm : k)) *
      MvPolynomial.rescale ![(↑((μ i)⁻¹) : k), ↑((μ j)⁻¹)] (P.Q i j) := by
  classical
  by_cases hz : A.cartan i j = 0
  · simp [Q_of_cartan_eq_zero _ h hz, (edgeDegree_eq_zero_iff A h).2 hz,
      C_mul, mul_assoc]
  rw [Q_of_cartan_ne_zero _ h hz, Q_of_cartan_ne_zero _ h hz]
  have hsum :
      (∑ p : Fin (edgeDegree A i j), ∑ q : Fin (edgeDegree A j i),
        C ((P.rescale μ κ).s i j h p q) * X 0 ^ (p : ℕ) * X 1 ^ (q : ℕ)) =
      C ((κ i j h : k) * (κ j i h.symm : k)) *
        MvPolynomial.rescale ![(↑((μ i)⁻¹) : k), ↑((μ j)⁻¹)]
          (∑ p : Fin (edgeDegree A i j), ∑ q : Fin (edgeDegree A j i),
            C (P.s i j h p q) * X 0 ^ (p : ℕ) * X 1 ^ (q : ℕ)) := by
    simp only [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    simp only [rescale_s, map_mul, map_pow, algHom_C, algebraMap_eq, rescale_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    ring
  rw [hsum]
  simp only [rescale_t, Units.val_mul, Units.val_pow_eq_pow_val, map_add, map_mul,
    map_pow, algHom_C, algebraMap_eq, rescale_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  ring

/-- Rescaling the new dot coordinates recovers the required multiple of `Q`.
This is the quadratic-relation identity for changing KLR generators. -/
theorem mvPolynomialRescale_Q_rescale (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    {i j : I} (h : i ≠ j) :
    MvPolynomial.rescale ![(μ i : k), (μ j : k)] ((P.rescale μ κ).Q i j) =
      C ((κ i j h : k) * (κ j i h.symm : k)) * P.Q i j := by
  rw [Q_rescale P μ κ h, map_mul, algHom_C]
  congr 1
  apply MvPolynomial.rescale_rescale_of_mul_eq_one
  intro r
  fin_cases r <;> simp

/-- The braid polynomial in inverse dot coordinates. Its extra inverse dot scale comes
from dividing by a difference of two variables of colour `i`. -/
theorem braidPolynomial_rescale (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    {i j : I} (h : i ≠ j) :
    (P.rescale μ κ).braidPolynomial i j =
      C ((κ i j h : k) * (κ j i h.symm : k) * ↑((μ i)⁻¹)) *
        MvPolynomial.rescale ![(↑((μ i)⁻¹) : k), ↑((μ i)⁻¹), ↑((μ j)⁻¹)]
          (P.braidPolynomial i j) := by
  rw [braidPolynomial_def, Q_rescale P μ κ h,
    firstDividedDifference_C_mul, firstDividedDifference_rescale, ← braidPolynomial_def]
  simp only [map_mul, mul_assoc]

/-- The braid-relation identity in the new dot coordinates, with the necessary
inverse scale of the outside colour. -/
theorem mvPolynomialRescale_braidPolynomial_rescale (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    {i j : I} (h : i ≠ j) :
    MvPolynomial.rescale ![(μ i : k), (μ i : k), (μ j : k)]
        ((P.rescale μ κ).braidPolynomial i j) =
      C ((κ i j h : k) * (κ j i h.symm : k) * ↑((μ i)⁻¹)) * P.braidPolynomial i j := by
  rw [braidPolynomial_rescale P μ κ h, map_mul, algHom_C]
  congr 1
  apply MvPolynomial.rescale_rescale_of_mul_eq_one
  intro r
  fin_cases r <;> simp

end TauCeti.KLR.Parameters
