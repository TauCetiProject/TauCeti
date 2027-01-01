/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Generalized Steinberg representations of `GLₙ₊₁`

The generalized Steinberg representations `Sp_J(M)` of `TauCeti.TitsSystem.generalizedSteinberg` for
the standard Tits system `TauCeti.glTitsSystem F n` of `GLₙ₊₁(F)`, over a topological field `F`.

## Main results

* `TauCeti.TitsSystem.generalizedSteinberg_glTitsSystem_scalar_apply`: the scalar matrices act
  trivially, so `Sp_J(M)` has trivial central character.

## References

* P. Schneider, U. Stuhler, *The cohomology of p-adic symmetric spaces*, Invent. Math. 105 (1991).
-/

public section

open Matrix

namespace TauCeti.TitsSystem

/-- The scalar matrices act trivially on the generalized Steinberg representations of `GLₙ₊₁`. -/
@[simp]
theorem generalizedSteinberg_glTitsSystem_scalar_apply {R F M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
    (J : Set (glTitsSystem F n).simple) (z : Fˣ) (v) :
    (glTitsSystem F n).generalizedSteinberg R M J
      (GeneralLinearGroup.scalar (Fin (n + 1)) z) v = v := by
  refine generalizedSteinberg_apply_of_mem_normalCore (Subgroup.center_inf_le_normalCore _
    ⟨GeneralLinearGroup.center_eq_range_scalar.ge ⟨z, rfl⟩,
      subgroupB_le_standardParabolic _ J ?_⟩) v
  rw [glTitsSystem_subgroupB, UpperTriangularGroup.mem_iff]
  exact blockTriangular_diagonal _

end TauCeti.TitsSystem
