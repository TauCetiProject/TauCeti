/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic

/-!
# Continuity of the Pfaffian

The Pfaffian of a matrix over a topological commutative ring is a polynomial in the entries, so it
is continuous for the entrywise topology.

## Main results

* `Continuous.matrix_pfaffian`: the Pfaffian of a continuous family of matrices is continuous.
-/

public section

open Matrix TauCeti

/-- The Pfaffian of a continuous family of matrices is continuous. -/
@[continuity, fun_prop]
theorem Continuous.matrix_pfaffian {X n R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [CommRing R] [IsTopologicalRing R] [Fintype n] [LinearOrder n] {A : X → Matrix n n R}
    (hA : Continuous A) : Continuous fun x ↦ (A x).pfaffian := by
  simp only [pfaffian_def, PerfectMatching.weight_def]
  refine continuous_finsetSum _ fun D _ ↦ continuous_const.mul
    (continuous_finsetProd _ fun a _ ↦ ?_)
  split_ifs
  exacts [hA.matrix_elem _ _, continuous_const]
