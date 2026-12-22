/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Matrix.Coordinates
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.StdBasis

/-!
# Continuous matrix coordinates

The entries of a continuous representation give continuous coordinates.
The target has the product topology indexed by pairs of rows and columns.
For real matrices the entries in any fixed basis give a continuous linear equivalence.
-/

public section

namespace TauCeti

/-- A continuous representation has continuous matrix coordinates. -/
@[fun_prop] theorem continuous_matrixCoordinates {G ι R : Type*} [MulOne G]
    [Fintype ι] [DecidableEq ι] [Semiring R] [TopologicalSpace R] [TopologicalSpace G]
    {ρ : G →* Matrix.GeneralLinearGroup ι R} (hρ : Continuous ρ) :
    Continuous (matrixCoordinates ρ) := by
  apply continuous_pi
  rintro ⟨i, j⟩
  simp only [matrixCoordinates_apply]
  exact (Units.continuous_val.comp hρ).matrix_elem i j

end TauCeti

open Matrix Module
open scoped Matrix.Norms.Operator

namespace Module.Basis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix units relative to a basis of the underlying coordinate space. -/
noncomputable def matrixBasis (b : Basis ι ℝ (ι → ℝ)) : Basis (ι × ι) ℝ (Matrix ι ι ℝ) :=
  b.end.map Matrix.toLinAlgEquiv'.symm.toLinearEquiv

@[simp] theorem matrixBasis_apply (b : Basis ι ℝ (ι → ℝ)) (a : ι × ι) :
    b.matrixBasis a = Matrix.toLinAlgEquiv'.symm (b.end a) := by
  rw [matrixBasis, Basis.map_apply, AlgEquiv.toLinearEquiv_apply]

/-- Matrix entries in the given basis as a linear coordinate system. -/
noncomputable def matrixCoordinates (b : Basis ι ℝ (ι → ℝ)) :
    Matrix ι ι ℝ ≃L[ℝ] (ι × ι → ℝ) :=
  b.matrixBasis.equivFunL

@[simp] theorem matrixCoordinates_apply (b : Basis ι ℝ (ι → ℝ)) (X : Matrix ι ι ℝ) (i j : ι) :
    b.matrixCoordinates X (i, j) = LinearMap.toMatrix b b (Matrix.mulVecLin X) i j := by
  have h : Matrix.toLinAlgEquiv' X = X.mulVecLin := by
    apply LinearMap.ext
    intro v
    rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply]
  rw [matrixCoordinates, Basis.equivFunL_apply, matrixBasis, Basis.map_repr,
    AlgEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    AlgEquiv.toLinearEquiv_apply, h, Basis.end, Basis.linearMap, Basis.map_repr,
    LinearEquiv.symm_symm, LinearEquiv.trans_apply, Matrix.stdBasis_repr_apply]

end Module.Basis
