/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.CellAction.Cellular
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Topology.CWComplex.Classical.OpenCells

/-!
# Cellular actions by homeomorphisms preserve the dimension of cells

An open `n`-cell of a CW complex is homeomorphic to an open ball of `ℝⁿ`, so by invariance of
domain it determines `n`, even among the cells of different complexes
(`Topology.RelCWComplex.eq_of_homeomorph_openCell`). Hence an action by homeomorphisms that carries
open cells onto open cells carries `n`-cells onto `n`-cells
(`TauCeti.isCellularAction_iff_forall_exists_smul_openCell_eq`), and it acts on the `n`-cells for
each `n` through `TauCeti.cellMulAction`.

## References

* T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Section II.1.
-/

public section

open Metric Set Topology Topology.RelCWComplex
open scoped Pointwise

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

namespace TauCeti

variable {G X : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- A homeomorphism of an action carrying an open cell onto an open cell preserves its
dimension. -/
@[to_additive /-- A homeomorphism of an additive action carrying an open cell onto an open cell
preserves its dimension. -/]
theorem eq_of_smul_openCell_eq {C D C' D' : Set X} [RelCWComplex C D] [RelCWComplex C' D']
    {n m : ℕ} {i : cell C n} {j : cell C' m} {g : G} (h : g • openCell n i = openCell m j) :
    n = m :=
  eq_of_homeomorph_openCell
    (((Homeomorph.smul g).image (openCell n i)).trans (.setCongr h))

variable {C : Set X} [CWComplex C]

/-- An action by homeomorphisms is cellular exactly when every group element carries each open
`n`-cell onto an open `n`-cell, for every `n`. -/
@[to_additive isCellularAddAction_iff_forall_exists_vadd_openCell_eq
/-- An additive action by homeomorphisms is cellular exactly when every group element carries each
open `n`-cell onto an open `n`-cell, for every `n`. -/]
theorem isCellularAction_iff_forall_exists_smul_openCell_eq :
    IsCellularAction G C ↔
      ∀ (g : G) (n : ℕ) (i : cell C n), ∃ j : cell C n, g • openCell n i = openCell n j := by
  refine ⟨fun h g n i ↦ ?_, isCellularAction_of_forall_exists_smul_openCell_eq⟩
  obtain ⟨⟨m, j⟩, hj⟩ := (isCellularAction_def G C).1 h g ⟨n, i⟩
  obtain rfl := eq_of_smul_openCell_eq hj
  exact ⟨j, hj⟩

/-- In a cellular action by homeomorphisms, translates of a cell have the same dimension. -/
@[to_additive /-- In a cellular additive action by homeomorphisms, translates of a cell have the
same dimension. -/]
theorem IsCellularAction.smul_fst (h : IsCellularAction G C) (g : G) (e : Σ n, cell C n) :
    letI := h.mulAction
    (g • e).1 = e.1 :=
  (eq_of_smul_openCell_eq (h.smul_openCell g e)).symm

end TauCeti
