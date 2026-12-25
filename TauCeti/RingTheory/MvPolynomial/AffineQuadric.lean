/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.DiagonalForm
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import TauCeti.RingTheory.MvPolynomial.ZeroLocus

/-!
# The equation of the affine quadric

Over a commutative ring `R`, the affine quadric `{z ∈ R^ι | ∑ i, z i ^ 2 = 1}` is cut out of the
affine space with coordinates indexed by a finite type `ι` by the single equation
`∑ i, X i ^ 2 - 1`, the diagonal form `TauCeti.diagonalForm 2 1` minus one. When `2` is a unit
of `R`, the Jacobian matrix of this equation is surjective at every point of its zero locus, so
the affine quadric is a smooth hypersurface. Over `ℂ` with `ι = Fin (n + 1)` it is the complex
`n`-dimensional quadric `z₀² + ⋯ + zₙ² = 1`.

## Main declarations

* `TauCeti.affineQuadricEquation`: the equation `∑ i, X i ^ 2 - 1`, as a family indexed by
  `Unit`.
* `TauCeti.mem_affineZeroLocus_affineQuadricEquation`: a point lies on its zero locus exactly
  when the squares of its coordinates sum to one.
* `TauCeti.mulVec_surjective_jacobiMatrixAt_affineQuadricEquation`: if `2` is a unit, its
  Jacobian has full rank at every point of its zero locus.
-/

public section

open Function MvPolynomial

namespace TauCeti

variable (R : Type*) [CommRing R] (ι : Type*) [Fintype ι]

/-- The equation `∑ i, X i ^ 2 - 1` of the affine quadric in the affine space with coordinates
indexed by `ι`, as a family of equations indexed by `Unit`. -/
noncomputable def affineQuadricEquation (_ : Unit) : MvPolynomial ι R :=
  diagonalForm 2 1 - 1

variable {R ι}

/-- The equation of the affine quadric is the diagonal form `∑ i, X i ^ 2` minus one. -/
theorem affineQuadricEquation_apply (u : Unit) :
    affineQuadricEquation R ι u = diagonalForm 2 1 - 1 :=
  (rfl)

/-- The equation of the affine quadric evaluates at `z` to `∑ i, z i ^ 2 - 1`. -/
@[simp]
theorem eval_affineQuadricEquation (z : ι → R) (u : Unit) :
    eval z (affineQuadricEquation R ι u) = ∑ i, z i ^ 2 - 1 := by
  simp [affineQuadricEquation_apply]

/-- A point lies on the affine quadric exactly when the squares of its coordinates sum to one. -/
-- High priority, so that `simp` uses it before the general `TauCeti.mem_affineZeroLocus`.
@[simp high]
theorem mem_affineZeroLocus_affineQuadricEquation {z : ι → R} :
    z ∈ affineZeroLocus (affineQuadricEquation R ι) ↔ ∑ i, z i ^ 2 = 1 := by
  simp [mem_affineZeroLocus, sub_eq_zero]

/-- **The affine quadric is smooth when `2` is a unit.** At every point of the zero locus of
`∑ i, X i ^ 2 - 1`, the Jacobian matrix of this equation is surjective: it sends the point itself
to `2`, by Euler's identity for the quadratic form `∑ i, X i ^ 2`. -/
theorem mulVec_surjective_jacobiMatrixAt_affineQuadricEquation (h2 : IsUnit (2 : R))
    {z : ι → R} (hz : z ∈ affineZeroLocus (affineQuadricEquation R ι)) :
    Surjective (jacobiMatrixAt (affineQuadricEquation R ι) z).mulVec := by
  have h := mulVec_surjective_jacobiMatrixAt_sub_C (isHomogeneous_diagonalForm 2 (1 : ι → R))
    (c := 1) (by simpa using h2) (v := z) (by simpa using hz)
  rwa [map_one, ← funext (affineQuadricEquation_apply (R := R) (ι := ι))] at h

end TauCeti
