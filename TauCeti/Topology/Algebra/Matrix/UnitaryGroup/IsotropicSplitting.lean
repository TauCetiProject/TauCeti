/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# Continuity of the unipotent elements of an isotropic splitting

Over a topological commutative ring with continuous involution `R`, the unipotent element `n(c, b)`
of an isotropic splitting (`TauCeti.IsotropicSplitting.unipotent`) is given by a matrix whose
entries are polynomial in the entries of `c`, `b` and their conjugates, and so is its inverse
`n(-c, -b)`. So `n(c, b)` depends continuously on `(c, b)`.

## Main results

* `TauCeti.IsotropicSplitting.continuous_unipotent`: the unipotent element `n(c, b)` depends
  continuously on `(c, b)`.
-/

public section

open Matrix

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [ContinuousStar R] {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype p] [DecidableEq p] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R}
  (D : IsotropicSplitting A A₀ p) [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)

/-- The unipotent element `n(c, b)` of a splitting over a topological ring depends continuously on
`(c, b)`. -/
@[fun_prop]
theorem continuous_unipotent :
    Continuous fun x : Matrix n₀ p R × Matrix p p R ↦ D.unipotent hj x.1 x.2 := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · simp only [Function.comp_def, val_unipotent]
    fun_prop
  · simp only [← Subgroup.coe_inv, unipotent_inv, val_unipotent]
    fun_prop

end TauCeti.IsotropicSplitting
