/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Compound

/-!
# Continuity of compound matrices

Every entry of the compound matrix `A.compound r` is an `r × r` minor of `A`, a polynomial in the
entries, so the compound matrix of a continuous matrix-valued map is continuous. Composing a
continuous matrix representation with `Matrix.compoundMonoidHom` therefore gives a continuous
representation, its `r`-th exterior power.
-/

public section

/-- The `r`-th compound matrix of a continuous matrix-valued map is continuous: its entries are
minors. -/
@[continuity, fun_prop]
theorem Continuous.matrix_compound {X R ι κ : Type*} [TopologicalSpace X] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [LinearOrder ι] [LinearOrder κ]
    {A : X → Matrix ι κ R} (hA : Continuous A) (r : ℕ) :
    Continuous fun x ↦ (A x).compound r :=
  continuous_matrix fun S T ↦ by
    simp only [Matrix.compound_apply]
    exact (hA.matrix_submatrix _ _).matrix_det
