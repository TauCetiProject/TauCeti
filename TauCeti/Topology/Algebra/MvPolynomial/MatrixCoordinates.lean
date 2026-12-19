/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.MatrixCoordinates
public import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicSet
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Continuous matrix coordinates

The entries of a continuous representation give continuous coordinates.
They allow the closedness criterion for algebraic sets to apply to the source of
the representation.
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
