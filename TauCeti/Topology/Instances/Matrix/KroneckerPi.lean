/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

/-!
# Continuity of Kronecker products of finite families of matrices

Every entry of `Matrix.kroneckerPi A` is a finite product of entries of the factors, so the
Kronecker product of a finite family of continuous matrix-valued maps is continuous. In particular
the Kronecker product `Matrix.kroneckerPiHom` of a finite family of continuous matrix
representations, their tensor product, is continuous, and so is the Kronecker power
`Matrix.kroneckerPower` of a continuous matrix-valued map.
-/

public section

/-- The Kronecker product of a finite family of continuous matrix-valued maps is continuous. -/
@[continuity, fun_prop]
theorem Continuous.matrix_kroneckerPi {X R S : Type*} [Fintype S] {a b : S → Type*}
    [TopologicalSpace X] [CommMonoid R] [TopologicalSpace R] [ContinuousMul R]
    {A : ∀ s, X → Matrix (a s) (b s) R} (hA : ∀ s, Continuous (A s)) :
    Continuous fun x ↦ Matrix.kroneckerPi fun s ↦ A s x :=
  continuous_matrix fun β α ↦ by
    simp only [Matrix.kroneckerPi_apply]
    exact continuous_finsetProd _ fun s _ ↦ (hA s).matrix_elem _ _

/-- The Kronecker power of a continuous matrix-valued map is continuous. -/
@[continuity, fun_prop]
theorem Continuous.matrix_kroneckerPower {X R S m n : Type*} [Fintype S] [TopologicalSpace X]
    [CommMonoid R] [TopologicalSpace R] [ContinuousMul R] {A : X → Matrix m n R}
    (hA : Continuous A) : Continuous fun x ↦ (A x).kroneckerPower S := by
  simp only [Matrix.kroneckerPower_eq_kroneckerPi]
  exact .matrix_kroneckerPi fun _ ↦ hA
