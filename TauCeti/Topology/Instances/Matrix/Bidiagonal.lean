/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Bidiagonal.Model

/-!
# Continuity of the lower bidiagonal matrix of a sequence of pairs

The lower bidiagonal matrix `TauCeti.bidiagonalModel q` is a continuous function of the sequence `q`
of its diagonal and subdiagonal entries.
-/

public section

namespace TauCeti

/-- The bidiagonal matrix is a continuous function of its parameters. -/
@[fun_prop]
theorem continuous_bidiagonalModel {R : Type*} [Zero R] [TopologicalSpace R] {n : ℕ} :
    Continuous (bidiagonalModel : (Fin n → R × R) → Matrix (Fin n) (Fin n) R) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [bidiagonalModel_apply]
  split_ifs <;> fun_prop

end TauCeti
