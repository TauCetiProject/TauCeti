/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# The unitary group in graded coordinates as a topological group

For a grading `Y : J.Grading X m N c` of a Gram matrix `J` over a topological star ring `R`,
reindexing along `Y.indexEquiv` identifies `Matrix.unitaryGroupOf J` with
`Matrix.unitaryGroupOf (gradedGram X m N)` (`Matrix.Grading.unitaryGroupEquiv`). Since the units
topology on `GL` is induced by the matrix entries and inverse matrix entries, this isomorphism is
continuous in both directions (`Matrix.Grading.unitaryGroupContinuousMulEquiv`).

## Main definitions

* `Matrix.Grading.unitaryGroupContinuousMulEquiv`: `Matrix.Grading.unitaryGroupEquiv` as an
  isomorphism of topological groups.
-/

public section

open TauCeti

namespace Matrix.Grading

variable {R ι X : Type*} [Ring R] [StarRing R] [TopologicalSpace R]
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {m : ℕ} {J : Matrix ι ι R} {N c : R} (Y : J.Grading X m N c)

/-- The **unitary group in graded coordinates**, as an isomorphism of topological groups:
`Matrix.Grading.unitaryGroupEquiv` is continuous in both directions for the units topologies. -/
def unitaryGroupContinuousMulEquiv :
    unitaryGroupOf J ≃ₜ* unitaryGroupOf (gradedGram X m N) where
  __ := Y.unitaryGroupEquiv
  continuous_toFun := by
    change Continuous Y.unitaryGroupEquiv
    refine continuous_induced_rng.2 <| Units.continuous_iff.2 ⟨?_, ?_⟩
    · simpa only [Function.comp_def, coe_unitaryGroupEquiv] using
        unitaryGroupOf.continuous_val.matrix_submatrix Y.indexEquiv.symm Y.indexEquiv.symm
    · simpa only [Function.comp_def, ← Subgroup.coe_inv, ← map_inv, coe_unitaryGroupEquiv] using
        (Units.continuous_coe_inv.comp (continuous_subtypeVal :
          Continuous fun g : unitaryGroupOf J ↦ (g : GL ι R))).matrix_submatrix
          Y.indexEquiv.symm Y.indexEquiv.symm
  continuous_invFun := by
    change Continuous Y.unitaryGroupEquiv.symm
    refine continuous_induced_rng.2 <| Units.continuous_iff.2 ⟨?_, ?_⟩
    · simpa only [Function.comp_def, coe_unitaryGroupEquiv_symm] using
        unitaryGroupOf.continuous_val.matrix_submatrix Y.indexEquiv Y.indexEquiv
    · simpa only [Function.comp_def, ← Subgroup.coe_inv, ← map_inv,
          coe_unitaryGroupEquiv_symm] using
        (Units.continuous_coe_inv.comp (continuous_subtypeVal :
          Continuous fun h : unitaryGroupOf (gradedGram X m N) ↦
            (h : GL (X ⊕ Fin m) R))).matrix_submatrix Y.indexEquiv Y.indexEquiv

/-- As a function, `Y.unitaryGroupContinuousMulEquiv` is `Y.unitaryGroupEquiv`. -/
@[simp]
theorem coe_unitaryGroupContinuousMulEquiv :
    ⇑Y.unitaryGroupContinuousMulEquiv = Y.unitaryGroupEquiv :=
  (rfl)

/-- As a function, the inverse of `Y.unitaryGroupContinuousMulEquiv` is that of
`Y.unitaryGroupEquiv`. -/
@[simp]
theorem coe_unitaryGroupContinuousMulEquiv_symm :
    ⇑Y.unitaryGroupContinuousMulEquiv.symm = Y.unitaryGroupEquiv.symm :=
  (rfl)

end Matrix.Grading
