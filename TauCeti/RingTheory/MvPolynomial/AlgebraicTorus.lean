/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import TauCeti.RingTheory.MvPolynomial.ZeroLocus

/-!
# The equations of the algebraic torus

Over a commutative ring `R`, the algebraic torus `(Rˣ)^ι` is the affine complete intersection
`{(x, y) ∈ R^ι × R^ι | xᵢ yᵢ = 1 for all i}`, cut out of the affine space with coordinates
indexed by `ι ⊕ ι` by the equations `xᵢ yᵢ - 1`. At every point of this zero locus the Jacobian
matrix of the equations is surjective, so the algebraic torus is a smooth complete intersection.

## Main declarations

* `TauCeti.algebraicTorusEquations`: the equations `xᵢ yᵢ - 1` in the variables `ι ⊕ ι`.
* `TauCeti.mem_affineZeroLocus_algebraicTorusEquations`: a point lies on their zero locus exactly
  when `xᵢ yᵢ = 1` for every `i`.
* `TauCeti.mulVec_surjective_jacobiMatrixAt_algebraicTorusEquations`: their Jacobian has full rank
  at every point of their zero locus.
-/

public section

open Function MvPolynomial

namespace TauCeti

variable (R : Type*) [CommRing R] (ι : Type*)

/-- The equations `xᵢ yᵢ - 1`, for `i : ι`, of the algebraic torus `(Rˣ)^ι` in the affine space
with coordinates `x = (x_i)` indexed by `Sum.inl` and `y = (y_i)` indexed by `Sum.inr`. -/
noncomputable def algebraicTorusEquations (i : ι) : MvPolynomial (ι ⊕ ι) R :=
  X (Sum.inl i) * X (Sum.inr i) - 1

variable {R ι}

/-- The `i`-th equation of the algebraic torus is `xᵢ yᵢ - 1`. -/
theorem algebraicTorusEquations_apply (i : ι) :
    algebraicTorusEquations R ι i = X (Sum.inl i) * X (Sum.inr i) - 1 :=
  (rfl)

/-- The `i`-th equation of the algebraic torus evaluates at `z` to `xᵢ yᵢ - 1`. -/
@[simp]
theorem eval_algebraicTorusEquations (z : ι ⊕ ι → R) (i : ι) :
    eval z (algebraicTorusEquations R ι i) = z (Sum.inl i) * z (Sum.inr i) - 1 := by
  simp [algebraicTorusEquations_apply]

/-- A point lies on the algebraic torus exactly when `xᵢ yᵢ = 1` for every `i`. -/
-- High priority, so that `simp` uses it before the general `TauCeti.mem_affineZeroLocus`.
@[simp high]
theorem mem_affineZeroLocus_algebraicTorusEquations {z : ι ⊕ ι → R} :
    z ∈ affineZeroLocus (algebraicTorusEquations R ι) ↔
      ∀ i, z (Sum.inl i) * z (Sum.inr i) = 1 := by
  simp [mem_affineZeroLocus, sub_eq_zero]

/-- **The algebraic torus is a smooth complete intersection.** At every point of the zero locus
of `xᵢ yᵢ - 1`, the Jacobian matrix of these equations is surjective: the derivative of the
`i`-th equation in the direction `xᵢ` is the unit `yᵢ`. -/
theorem mulVec_surjective_jacobiMatrixAt_algebraicTorusEquations [Fintype ι]
    {z : ι ⊕ ι → R} (hz : z ∈ affineZeroLocus (algebraicTorusEquations R ι)) :
    Surjective (jacobiMatrixAt (algebraicTorusEquations R ι) z).mulVec := by
  classical
  rw [mem_affineZeroLocus_algebraicTorusEquations] at hz
  refine fun w ↦ ⟨Sum.elim (fun j ↦ w j * z (Sum.inl j)) 0, funext fun i ↦ ?_⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, algebraicTorusEquations_apply,
    Pi.single_apply, apply_ite (MvPolynomial.eval z), ite_mul]
  linear_combination w i * hz i

end TauCeti
