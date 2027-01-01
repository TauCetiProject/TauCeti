/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Instances.Matrix

/-!
# The topology of the action of the general linear group on vectors

Let `F` be a topological field in which the units are open and inversion is continuous on them. Then
the orbit map `a ↦ y a` of a nonzero row `y` under `GL n F` is open
(`Matrix.GeneralLinearGroup.isOpenMap_vecMul`): it is the restriction of a surjective linear map to
the open set of invertible matrices.
-/

public section

open Matrix

/-- The orbit map of a nonzero row under `GL n F` is open. -/
theorem Matrix.GeneralLinearGroup.isOpenMap_vecMul {n F : Type*} [Fintype n] [DecidableEq n]
    [Field F] [TopologicalSpace F] [IsTopologicalRing F] [IsOpenUnits F] {y : n → F} (hy : y ≠ 0) :
    IsOpenMap fun a : GL n F ↦ y ᵥ* (a : Matrix n n F) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hsurj : Function.Surjective (vecMulBilin F F y : Matrix n n F →ₗ[F] n → F) := fun z ↦
    ⟨vecMulVec (Pi.single i (y i)⁻¹) z, by simp [vecMul_vecMulVec, mul_inv_cancel₀ hi]⟩
  simpa only [Function.comp_def, vecMulBilin_apply] using
    (IsModuleTopology.isOpenMap_of_surjective hsurj).comp
      IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap
