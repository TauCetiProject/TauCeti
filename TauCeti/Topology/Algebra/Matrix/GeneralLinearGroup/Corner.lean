/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Continuity of corner matrices

Over a topological ring, the invertible left corner matrix `TauCeti.leftCornerGL a y`, which is
`L(a, y) = [[a, y], [0, 1]]`, depends continuously on the block `a` and the column `y`
(`Continuous.leftCornerGL`).
-/

public section

open Matrix

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ}

/-- The left corner matrix `L(a, y) = [[a, y], [0, 1]]` depends continuously on `a` and `y`. -/
@[fun_prop]
theorem Continuous.leftCornerGL {X : Type*} [TopologicalSpace X] {f : X → GL (Fin n) R}
    {g : X → Fin n → R} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ TauCeti.leftCornerGL (f x) (g x) := by
  have h {f : X → GL (Fin n) R} {g : X → Fin n → R} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun p ↦
        (TauCeti.leftCornerGL (f p) (g p) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
    have hf' := Units.continuous_val.comp hf
    refine continuous_matrix fun i j ↦ ?_
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [TauCeti.coe_leftCornerGL_last_last, TauCeti.coe_leftCornerGL_last_castSucc,
        TauCeti.coe_leftCornerGL_castSucc_last, TauCeti.coe_leftCornerGL_castSucc_castSucc]
    · fun_prop
    · fun_prop
    · fun_prop
    · exact hf'.matrix_elem _ _
  refine Units.continuous_iff.2 ⟨h hf hg, ?_⟩
  simp only [TauCeti.leftCornerGL_inv]
  exact h hf.inv ((Units.continuous_val.comp hf.inv).matrix_mulVec hg).neg
