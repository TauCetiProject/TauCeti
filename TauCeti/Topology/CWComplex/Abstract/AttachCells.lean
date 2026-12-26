/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import TauCeti.AlgebraicTopology.RelativeCellComplex.AttachCells
public import TauCeti.CategoryTheory.ComposableArrows.Step
public import TauCeti.Topology.CWComplex.Abstract.Classical
public import TauCeti.Topology.CWComplex.Classical.Skeleton.CellMap

/-!
# Attaching cells of a single dimension is a relative CW complex

Let `c : AttachCells (TopCat.RelativeCWComplex.basicCell n) f` express that `Y` is obtained from
`X` by attaching `n`-disks along their boundary spheres, `f : X ⟶ Y` being the inclusion. Then
`f` is a categorical relative CW complex (`HomotopicalAlgebra.AttachCells.toRelativeCWComplex`):
its sequence of stages is constantly `X` up to stage `n` and constantly `Y` from stage `n + 1` on
(`ComposableArrows.stepFunctor`), the cells attached at stage `n` are those of `c`, and no cells are
attached at the other stages (`HomotopicalAlgebra.AttachCells.ofIsIso`).

Through the comparison `TopCat.RelativeCWComplex.toRelCWComplex`, `Y` is therefore a classical
relative CW complex relative to the range of `f`, whose cells all have dimension `n`
(`HomotopicalAlgebra.AttachCells.isEmpty_cell_toRelCWComplex`,
`HomotopicalAlgebra.AttachCells.cellToRelCWComplexEquiv`), with the characteristic maps of `c`
(`HomotopicalAlgebra.AttachCells.map_cellToRelCWComplexEquiv_symm`). In particular its skeleta
up to dimension `n` are the range of `f`
(`HomotopicalAlgebra.AttachCells.skeletonLT_toRelCWComplex`), so the cellular theory of classical
relative CW complexes, such as Hatcher's Corollary 4.12, applies to a single attachment of cells.
This is how cells are attached to kill homotopy groups.

## Main definitions

* `HomotopicalAlgebra.AttachCells.toRelativeCWComplex`: the relative CW complex of a single
  attachment of `n`-cells.
* `HomotopicalAlgebra.AttachCells.cellToRelCWComplexEquiv`: its classical `n`-cells are the cells
  of `c`.

## Main results

* `HomotopicalAlgebra.AttachCells.toRelativeCWComplex_cells_ι`: its cells are included as in `c`.
* `HomotopicalAlgebra.AttachCells.isEmpty_cell_toRelCWComplex`: it has no classical cells outside
  dimension `n`.
* `HomotopicalAlgebra.AttachCells.skeletonLT_toRelCWComplex`: its skeleta up to dimension `n` are
  the range of `f`.
* `HomotopicalAlgebra.AttachCells.skeletonLT_toRelCWComplex_eq_univ`: its skeleta above dimension
  `n` are all of `Y`.
* `HomotopicalAlgebra.AttachCells.coe_cellAttachingMap_toRelCWComplex_apply`: the attaching maps
  of its classical cells are those of `c`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0 for attaching cells, and Section 4.1 for attaching cells to kill homotopy groups.
* R. Fritsch and R. Piccinini, *Cellular Structures in Topology*, Cambridge University Press,
  1990, for the categorical definition of relative CW complexes.

## Implementation notes

The stages and their colimit follow the pattern of Mathlib's
`CategoryTheory.TransfiniteCompositionOfShape.iic`, which restricts a transfinite composition
along a monotone reindexing: here the fixed diagram `ComposableArrows.mk₁ f` over `Fin 2` is
reindexed along the monotone step function `ComposableArrows.stepIndex n`, its colimit cocone comes
from the terminal object `Fin.last 1` (`CategoryTheory.Limits.colimitOfDiagramTerminal`), and it
is transported along the final reindexing by `CategoryTheory.Functor.Final.isColimitWhiskerEquiv`.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Topology Set
open CategoryTheory.ComposableArrows (stepIndex stepIndex_of_le stepIndex_of_lt monotone_stepIndex
  stepFunctor isIso_stepFunctor_map mk₁ArrowIso stepFunctorArrowIso)

universe v u

namespace TauCeti

/-- The index changes only from stage `n` to stage `n + 1`. -/
lemma stepIndex_succ_of_ne {n k : ℕ} (h : k ≠ n) :
    stepIndex n (k + 1) = stepIndex n k := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [stepIndex_of_le h, stepIndex_of_le h.le]
  · rw [stepIndex_of_lt h, stepIndex_of_lt (by omega)]

/-- The reindexing `ℕ ⥤ Fin 2` along `stepIndex n` is final: its value `1` is reached. -/
instance final_monotone_stepIndex_functor (n : ℕ) :
    (monotone_stepIndex n).functor.Final :=
  (Monotone.final_functor_iff _).2 fun _ ↦ ⟨n + 1, by
    rw [stepIndex_of_lt (Nat.lt_succ_self n)]
    exact Fin.le_last _⟩

variable {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) (n : ℕ)

/-- Away from stage `n`, the steps of `stepFunctor f n` are isomorphisms. -/
lemma isIso_stepFunctor_map_succ {k : ℕ} (hk : k ≠ n) :
    IsIso ((stepFunctor f n).map (homOfLE (Order.le_succ k))) :=
  isIso_stepFunctor_map f _ (stepIndex_succ_of_ne hk).symm

private lemma mk₁ArrowIso_hom_right_comp {a b : Fin 2} (hab : a ≤ b) (ha : a = 0) (hb : b = 1)
    (hb' : b ⟶ Fin.last 1) :
    (mk₁ArrowIso f (homOfLE hab) ha hb).hom.right ≫ (ComposableArrows.mk₁ f).map hb' = 𝟙 Y := by
  subst ha hb
  rw [Subsingleton.elim hb' (𝟙 _), CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).trans rfl

/-- The step of `stepFunctor f n` from stage `n` to stage `n + 1` is `f`. -/
def attachStageArrowIso :
    Arrow.mk f ≅ Arrow.mk ((stepFunctor f n).map (homOfLE (Order.le_succ n))) :=
  stepFunctorArrowIso f _ le_rfl (Nat.lt_succ_self n)

private lemma attachStageArrowIso_hom_right_comp :
    Arrow.rightFunc.map (attachStageArrowIso f n).hom ≫
      (ComposableArrows.mk₁ f).map ((Fin.isTerminalLast 1).from (stepIndex n (n + 1))) =
      𝟙 Y :=
  mk₁ArrowIso_hom_right_comp f (monotone_stepIndex n (Order.le_succ n)) (stepIndex_of_le le_rfl)
    (stepIndex_of_lt (Nat.lt_succ_self n)) _

end TauCeti

namespace HomotopicalAlgebra.AttachCells

open TauCeti

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {n : ℕ}
  (c : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell n) f)

/-- **Attaching cells of a single dimension is a relative CW complex.** If `Y` is obtained from
`X` by attaching `n`-disks along `f`, then `f` is a relative CW complex whose stages are `X` up to
stage `n` and `Y` afterwards; the cells attached at stage `n` are those of `c`, and no cells are
attached at the other stages. The body is exposed so that the stages are those of
`ComposableArrows.stepFunctor f n` by definition, which the statements about its attached cells
need in order to typecheck; the stages and their inclusions into `Y` are characterised by
`toRelativeCWComplex_F` and `toRelativeCWComplex_incl_app`. -/
@[expose] def toRelativeCWComplex : TopCat.RelativeCWComplex.{u} f where
  F := stepFunctor f n
  isoBot := Iso.refl _
  incl := Functor.whiskerLeft (monotone_stepIndex n).functor
    (coconeOfDiagramTerminal (Fin.isTerminalLast 1) (ComposableArrows.mk₁ f)).ι
  isColimit := (Functor.Final.isColimitWhiskerEquiv (monotone_stepIndex n).functor _).symm
    (colimitOfDiagramTerminal (Fin.isTerminalLast 1) (ComposableArrows.mk₁ f))
  fac := Category.id_comp _
  attachCells k _ :=
    if hk : k = n then hk ▸ c.ofArrowIso (attachStageArrowIso f n)
    else
      have := isIso_stepFunctor_map_succ f n hk
      ofIsIso _ _

/-- The stages of `c.toRelativeCWComplex` are those of `ComposableArrows.stepFunctor f n`. -/
lemma toRelativeCWComplex_F : c.toRelativeCWComplex.F = stepFunctor f n := rfl

/-- The inclusion of stage `k` of `c.toRelativeCWComplex` into `Y` is the image under
`ComposableArrows.mk₁ f` of the morphism to the last object of `Fin 2`. -/
lemma toRelativeCWComplex_incl_app (k : ℕ) :
    c.toRelativeCWComplex.incl.app k =
      (ComposableArrows.mk₁ f).map ((Fin.isTerminalLast 1).from (stepIndex n k)) :=
  rfl

/-- At stage `n`, the cells of `c.toRelativeCWComplex` are attached as in `c`. -/
lemma toRelativeCWComplex_attachCells_self :
    c.toRelativeCWComplex.attachCells n (not_isMax n) =
      c.ofArrowIso (attachStageArrowIso f n) := by
  simp [toRelativeCWComplex]

/-- No cells of `c.toRelativeCWComplex` are attached at the stages other than `n`. -/
theorem isEmpty_toRelativeCWComplex_attachCells_ι {k : ℕ} (hk : k ≠ n) (h : ¬ IsMax k) :
    IsEmpty (c.toRelativeCWComplex.attachCells k h).ι := by
  simp only [toRelativeCWComplex, hk, dite_false]
  infer_instance

/-- The cells of `c.toRelativeCWComplex` attached at stage `n` are the cells of `c`. -/
def toRelativeCWComplexAttachCellsEquiv :
    (c.toRelativeCWComplex.attachCells n (not_isMax n)).ι ≃ c.ι :=
  Equiv.cast (congrArg ι c.toRelativeCWComplex_attachCells_self)

/-- The inclusion of a cell attached at stage `n` of `c.toRelativeCWComplex` is the inclusion of
the corresponding cell of `c`. -/
lemma toRelativeCWComplex_cells_ι (k : (c.toRelativeCWComplex.attachCells n (not_isMax n)).ι) :
    (⟨n, not_isMax n, k⟩ : c.toRelativeCWComplex.Cells).ι =
      c.cell (c.toRelativeCWComplexAttachCellsEquiv k) := by
  -- Generalize the attachment at stage `n`, so that its identification with `c` can be
  -- substituted away.
  have key (a : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell n)
      ((stepFunctor f n).map (homOfLE (Order.le_succ n))))
      (h : a = c.ofArrowIso (attachStageArrowIso f n)) (k : a.ι) :
      a.cell k ≫ (ComposableArrows.mk₁ f).map
          ((Fin.isTerminalLast 1).from (stepIndex n (n + 1))) =
        c.cell (cast (congrArg AttachCells.ι h) k :
          (c.ofArrowIso (attachStageArrowIso f n)).ι) := by
    subst h
    have hk : (c.ofArrowIso (attachStageArrowIso f n)).cell k =
        c.cell k ≫ Arrow.rightFunc.map (attachStageArrowIso f n).hom :=
      (Category.assoc _ _ _).symm
    rw [hk, Category.assoc, attachStageArrowIso_hom_right_comp, Category.comp_id]
    rfl
  exact key _ c.toRelativeCWComplex_attachCells_self k

/-- The classical relative CW structure on `Y`, relative to the range of `f`, read off
`c.toRelativeCWComplex`, has no cells outside dimension `n`. -/
theorem isEmpty_cell_toRelCWComplex {m : ℕ} (hm : m ≠ n) :
    letI := c.toRelativeCWComplex.toRelCWComplex
    IsEmpty (RelCWComplex.cell (univ : Set Y) m) :=
  (c.toRelativeCWComplex.toRelCWComplexCellEquiv m).isEmpty_congr.2
    (c.isEmpty_toRelativeCWComplex_attachCells_ι hm (not_isMax m))

/-- The `n`-cells of the classical relative CW structure read off `c.toRelativeCWComplex` are the
cells of `c`. -/
def cellToRelCWComplexEquiv :
    letI := c.toRelativeCWComplex.toRelCWComplex
    RelCWComplex.cell (univ : Set Y) n ≃ c.ι :=
  (c.toRelativeCWComplex.toRelCWComplexCellEquiv n).trans c.toRelativeCWComplexAttachCellsEquiv

/-- The characteristic map of an `n`-cell of the classical relative CW structure read off
`c.toRelativeCWComplex` is the inclusion of the corresponding cell of `c`, read on the closed
ball through the radial homeomorphism `TauCeti.diskHomeomorphClosedBall`. -/
theorem map_cellToRelCWComplexEquiv_symm (i : c.ι) (x : closedBall (0 : Fin n → ℝ) 1) :
    letI := c.toRelativeCWComplex.toRelCWComplex
    RelCWComplex.map n (c.cellToRelCWComplexEquiv.symm i) x =
      c.cell i ((diskHomeomorphClosedBall n).symm x) := by
  rw [TopCat.RelativeCWComplex.toRelCWComplex_map_apply, toRelativeCWComplex_cells_ι]
  simp [cellToRelCWComplexEquiv]

/-- Up to dimension `n`, the skeleta of the classical relative CW structure read off
`c.toRelativeCWComplex` are the range of `f`: there are no cells of dimension less than `n`. -/
theorem skeletonLT_toRelCWComplex [T2Space Y] {m : ℕ} (hm : m ≤ n) :
    letI := c.toRelativeCWComplex.toRelCWComplex
    (RelCWComplex.skeletonLT (univ : Set Y) m : Set Y) = range f :=
  c.toRelativeCWComplex.skeletonLT_toRelCWComplex_eq_range fun _ hk ↦
    c.isEmpty_toRelativeCWComplex_attachCells_ι (by omega) _

/-- From dimension `n + 1` on, the skeleta of the classical relative CW structure read off
`c.toRelativeCWComplex` are all of `Y`: there are no cells of dimension greater than `n`. -/
theorem skeletonLT_toRelCWComplex_eq_univ [T2Space Y] {m : ℕ} (hm : n < m) :
    letI := c.toRelativeCWComplex.toRelCWComplex
    (RelCWComplex.skeletonLT (univ : Set Y) m : Set Y) = univ :=
  letI := c.toRelativeCWComplex.toRelCWComplex
  skeletonLT_eq_complex_of_isEmpty_cell _ _ fun _ hl ↦ c.isEmpty_cell_toRelCWComplex (by omega)

/-- The attaching map of an `n`-cell of the classical relative CW structure read off
`c.toRelativeCWComplex` is the inclusion of the corresponding cell of `c`, restricted to the
boundary sphere. -/
theorem coe_cellAttachingMap_toRelCWComplex_apply [T2Space Y] :
    letI := c.toRelativeCWComplex.toRelCWComplex
    ∀ (j : RelCWComplex.cell (univ : Set Y) n) (z : TopCat.diskBoundary.{u} n),
      (cellAttachingMap j z : Y) =
        c.cell (c.cellToRelCWComplexEquiv j) (TopCat.diskBoundaryInclusion n z) := by
  let := c.toRelativeCWComplex.toRelCWComplex
  intro j z
  obtain ⟨i, rfl⟩ := c.cellToRelCWComplexEquiv.symm.surjective j
  rw [coe_cellAttachingMap_apply, c.map_cellToRelCWComplexEquiv_symm,
    Homeomorph.symm_apply_apply, Equiv.apply_symm_apply]

end HomotopicalAlgebra.AttachCells
