/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Matrix coefficients of tuple representations

Coefficients of a representation of an indexed product are invariant under diagonal
conjugation when the vector and linear form are invariant. Tensor products multiply coefficients.

## Main results

* `Representation.tupleCoefficient`, `Representation.tupleCoefficient_apply`
* `Representation.tupleCoefficient_mul_diag`, `Representation.tupleCoefficient_diag_mul`
* `Representation.tupleCoefficient_conj`, `Representation.tupleCoefficient_tprod`
* `Representation.tupleCoefficient_trivial_one`, `Representation.tupleCoefficient_zero`
-/

@[expose] public section

open scoped TensorProduct

namespace Representation

variable {R G H I V U : Type*} [CommRing R] [Group G] [Group H]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

/-- The matrix coefficient of a vector and a linear form at a tuple. -/
def tupleCoefficient (ρ : Representation R (I → G) V) (x : V)
    (ξ : V →ₗ[R] R) (g : I → G) : R := ξ (ρ g x)

/-- The value of the coefficient at a tuple. -/
theorem tupleCoefficient_apply (ρ : Representation R (I → G) V) (x : V)
    (ξ : V →ₗ[R] R) (g : I → G) : ρ.tupleCoefficient x ξ g = ξ (ρ g x) := rfl

variable (ρ : Representation R (I → G) V) (x : V) (ξ : V →ₗ[R] R)
  (f : H →* G)

/-- An invariant vector gives right invariance under diagonal multiplication. -/
theorem tupleCoefficient_mul_diag (hx : ∀ h : H, ρ (fun _ => f h) x = x)
    (g : I → G) (h : H) :
    ρ.tupleCoefficient x ξ (g * fun _ => f h) = ρ.tupleCoefficient x ξ g := by
  simp [tupleCoefficient, map_mul, hx]

/-- An invariant linear form gives left invariance under diagonal multiplication. -/
theorem tupleCoefficient_diag_mul (hξ : ∀ h : H, ∀ v, ξ (ρ (fun _ => f h) v) = ξ v)
    (g : I → G) (h : H) :
    ρ.tupleCoefficient x ξ ((fun _ => f h) * g) = ρ.tupleCoefficient x ξ g := by
  simp [tupleCoefficient, map_mul, hξ]

/-- An invariant vector and linear form give invariance under simultaneous conjugation. -/
theorem tupleCoefficient_conj (hx : ∀ h : H, ρ (fun _ => f h) x = x)
    (hξ : ∀ h : H, ∀ v, ξ (ρ (fun _ => f h) v) = ξ v) (g : I → G) (h : H) :
    ρ.tupleCoefficient x ξ (fun i => f h * g i * (f h)⁻¹) =
      ρ.tupleCoefficient x ξ g := by
  have : (fun i => f h * g i * (f h)⁻¹) =
      (fun _ => f h) * g * (fun _ => f h⁻¹) := by
    ext i
    simp
  rw [this, tupleCoefficient_mul_diag ρ x ξ f hx, tupleCoefficient_diag_mul ρ x ξ f hξ]

/-- The coefficient of a tensor product at a pure tensor is the product of the coefficients. -/
theorem tupleCoefficient_tprod (σ : Representation R (I → G) U) (y : U)
    (η : U →ₗ[R] R) (g : I → G) :
    (ρ.tprod σ).tupleCoefficient (x ⊗ₜ[R] y)
      ((TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map ξ η)) g =
      ρ.tupleCoefficient x ξ g * σ.tupleCoefficient y η g := by
  simp [tupleCoefficient, Representation.tprod, smul_eq_mul]

/-- The coefficient of the trivial representation at one with the identity form is one. -/
theorem tupleCoefficient_trivial_one (g : I → G) :
    (Representation.trivial R (I → G) R).tupleCoefficient 1 LinearMap.id g = 1 := by
  simp [tupleCoefficient, Representation.trivial]

/-- The zero linear form gives the zero coefficient. -/
@[simp] theorem tupleCoefficient_zero (g : I → G) : ρ.tupleCoefficient x 0 g = 0 := by
  simp [tupleCoefficient]

end Representation
