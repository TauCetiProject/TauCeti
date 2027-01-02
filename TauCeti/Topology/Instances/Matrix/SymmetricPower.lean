/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.SymmetricPower.Matrix

/-!
# Continuity of symmetric powers of matrices

Every entry of the symmetric power `A.symmetricPower d` is a polynomial in the entries of `A`, so
over a topological semiring the symmetric power of a continuous matrix-valued map is continuous.
-/

public section

/-- The `d`-th symmetric power of a continuous matrix-valued map is continuous: its entries are
polynomials in the entries of the matrix. -/
@[continuity, fun_prop]
theorem Continuous.matrix_symmetricPower {X R ι κ : Type*} [TopologicalSpace X] [CommSemiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] [Finite ι] [Fintype κ] [DecidableEq κ]
    {A : X → Matrix ι κ R} (hA : Continuous A) (d : ℕ) :
    Continuous fun x ↦ (A x).symmetricPower d := by
  classical
  have := Fintype.ofFinite ι
  refine continuous_matrix fun s t ↦ ?_
  obtain ⟨q, rfl⟩ := Sym.ofFn_surjective t
  simp only [Matrix.symmetricPower_apply_ofFn]
  fun_prop
