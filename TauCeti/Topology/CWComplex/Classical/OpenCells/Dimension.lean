/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Topology.CWComplex.Classical.OpenCells.Basic

/-!
# The dimension of an open cell is a topological invariant

An open `n`-cell of a relative CW complex is homeomorphic to an open ball of `ℝⁿ`. By invariance of
domain it therefore determines `n`, even among the cells of different complexes
(`Topology.RelCWComplex.eq_of_homeomorph_openCell`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 2.26.
-/

public section

open Metric Set Topology

namespace Topology.RelCWComplex

/-- **Invariance of the dimension of a cell.** Homeomorphic open cells of relative CW complexes have
the same dimension. -/
theorem eq_of_homeomorph_openCell {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C D : Set X} {C' D' : Set Y} [RelCWComplex C D] [RelCWComplex C' D'] {n m : ℕ}
    {i : cell C n} {j : cell C' m}
    (e : openCell n i ≃ₜ openCell m j) : n = m := by
  have : Nonempty (ball (0 : Fin n → ℝ) 1) := ⟨0, mem_ball_self one_pos⟩
  simpa using (isOpen_ball.isOpenEmbedding_subtypeVal
    (X := Fin n → ℝ)).finrank_eq (E := Fin n → ℝ) (F := Fin m → ℝ)
    ((isOpen_ball.isOpenEmbedding_subtypeVal (X := Fin m → ℝ)).comp
      (((TauCeti.openCellHomeomorph n i).trans e).trans
        (TauCeti.openCellHomeomorph m j).symm).isOpenEmbedding)

end Topology.RelCWComplex
