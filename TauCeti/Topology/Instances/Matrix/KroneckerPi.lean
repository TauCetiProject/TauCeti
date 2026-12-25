/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

/-!
# Continuity of finite Kronecker products of matrices

The entries of the Kronecker product of a finite family of matrices are finite products of entries
of the factors. So over a commutative topological monoid the Kronecker product of continuously
varying matrices is continuous, for the entrywise product topology, and so is the Kronecker power
of a continuously varying matrix.

## Main results

* `Continuous.matrix_kroneckerPi`: continuity of the Kronecker product of a finite family.
* `Continuous.matrix_kroneckerPower`: continuity of the Kronecker power.
-/

public section

open Matrix

variable {X R S : Type*} [TopologicalSpace X] [TopologicalSpace R] [CommMonoid R] [ContinuousMul R]
  [Fintype S]

/-- The Kronecker product of a finite family of continuous matrix-valued functions is
continuous. -/
@[continuity, fun_prop]
theorem Continuous.matrix_kroneckerPi {a b : S → Type*} {A : X → ∀ s, Matrix (a s) (b s) R}
    (hA : ∀ s, Continuous fun x ↦ A x s) : Continuous fun x ↦ kroneckerPi (A x) := by
  refine continuous_matrix fun p q ↦ ?_
  simp only [kroneckerPi_apply]
  exact continuous_finsetProd _ fun s _ ↦ (hA s).matrix_elem _ _

/-- The Kronecker power of a continuous matrix-valued function is continuous. -/
@[continuity, fun_prop]
theorem Continuous.matrix_kroneckerPower {m n : Type*} {A : X → Matrix m n R}
    (hA : Continuous A) : Continuous fun x ↦ (A x).kroneckerPower S := by
  simp only [kroneckerPower_eq_kroneckerPi]
  exact .matrix_kroneckerPi fun _ ↦ hA
