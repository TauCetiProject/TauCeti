/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Constructions.ReducedSuspension
public import TauCeti.Topology.CWComplex.Classical.Cylinder
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
public import TauCeti.Topology.CWComplex.Classical.Normal
public import TauCeti.Topology.CWComplex.Classical.PairQuotient
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# The CW structure on the reduced suspension

Let `X` be a CW complex whose basepoint `x₀` is a `0`-cell. The reduced suspension
`ΣX = (X × I) / (X × ∂I ∪ {x₀} × I)` is again a CW complex
(`TauCeti.ReducedSuspension.cwComplex`, an instance), and it is Hausdorff, since `X` is normal
(`TauCeti.instNormalSpaceOfCWComplexUniv`) and the reduced suspension of a completely regular `T₁`
space is Hausdorff (`TauCeti.ReducedSuspension.instT2Space`). It has exactly one
`0`-cell, at the basepoint, and one `(n + 1)`-cell for each `n`-cell of `X` other than the
basepoint (`TauCeti.ReducedSuspension.cellEquiv`). The cell over an `n`-cell with characteristic
map `φ` is its suspension: its characteristic map sends `x` to
`[φ (Fin.init x), (x (Fin.last n) + 1) / 2]`, and its open and closed cells are the images of the
products of those of the `n`-cell with `(0, 1)` and with `I`. Since the basepoint of `ΣX` is again
a `0`-cell (`TauCeti.ReducedSuspension.basepoint_mem_skeletonLT_one`), the instance applies to
iterated suspensions as well. When `X` is finite, so is `ΣX` (an instance).

This makes the reduced suspension an operation on pointed CW complexes based at `0`-cells. Reduced
cohomology theories on such complexes compare their values on `X` and on `ΣX` through their
suspension isomorphisms, which needs `ΣX` to be a complex of the same kind.

The structure is built in two steps.

* The basepoint is a subcomplex (`TauCeti.singletonSubcomplex`), so `X` is a CW complex relative
  to `{x₀}`. The cylinder on this relative CW complex (`TauCeti.relCWComplexCylinder`) is a CW
  structure on `X × I` relative to `X × {0, 1} ∪ {x₀} × I`, which is exactly the locus that the
  reduced suspension collapses (`TauCeti.ReducedSuspension.cylinderRelCWComplex`). Its
  `(n + 1)`-cells are the products of the `n`-cells of `X` other than `x₀` with the open interval.
* The reduced suspension is the pointed quotient of `X × I` by that locus
  (`TauCeti.ReducedSuspension.homeomorphOrdinaryPairQuotient`), which is a CW complex whose cells
  are a `0`-cell at the basepoint and those of the relative cylinder
  (`TauCeti.ordinaryPairQuotientCWComplex`).

## Main definitions

* `TauCeti.ReducedSuspension.cylinderRelCWComplex`: the CW structure on the cylinder `X × I`
  relative to `X × {0, 1} ∪ {x₀} × I`.
* `TauCeti.ReducedSuspension.cylinderCellEquiv`: its `(n + 1)`-cells are the `n`-cells of `X` whose
  open cell does not contain the basepoint.
* `TauCeti.ReducedSuspension.cwComplex`: the CW structure on the reduced suspension.
* `TauCeti.ReducedSuspension.cellEquiv`: its `(n + 1)`-cells are the `n`-cells of `X` whose open
  cell does not contain the basepoint.

## Main results

* `TauCeti.ReducedSuspension.cylinderRelCWComplex_map_cylinderCellEquiv_symm`,
  `TauCeti.ReducedSuspension.cylinderRelCWComplex_openCell_cylinderCellEquiv_symm`,
  `TauCeti.ReducedSuspension.cylinderRelCWComplex_closedCell_cylinderCellEquiv_symm`,
  `TauCeti.ReducedSuspension.cylinderRelCWComplex_cellFrontier_cylinderCellEquiv_symm`: the
  characteristic maps, open cells, closed cells and cell frontiers of the relative cylinder.
* `TauCeti.ReducedSuspension.cwComplex_map_cellEquiv_symm`: the characteristic map of the cell
  over an `n`-cell of `X` is the suspension of its characteristic map.
* `TauCeti.ReducedSuspension.cwComplex_openCell_cellEquiv_symm`,
  `TauCeti.ReducedSuspension.cwComplex_closedCell_cellEquiv_symm`: its open and closed cells.
* `TauCeti.ReducedSuspension.uniqueCellZero`, `TauCeti.ReducedSuspension.cwComplex_map_zero`: there
  is exactly one `0`-cell, at the basepoint.
* `TauCeti.ReducedSuspension.basepoint_mem_skeletonLT_one`: the basepoint is a `0`-cell.
* `TauCeti.ReducedSuspension.finite_cwComplex`: the reduced suspension of a finite CW complex is
  finite.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0, Operations on
  Spaces: the cell structures of products with the interval, of quotients by subcomplexes, and of
  the reduced suspension of a CW complex based at a `0`-cell.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex

open scoped unitInterval

universe u

namespace TauCeti

namespace ReducedSuspension

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x₀ : X}
  [hx₀ : Fact (x₀ ∈ skeletonLT (univ : Set X) 1)]

variable (X x₀) in
/-- The basepoint `x₀`, as a subcomplex of `X`. -/
private abbrev baseSubcomplex : CWComplex.Subcomplex (univ : Set X) :=
  singletonSubcomplex hx₀.out

variable (X x₀) in
/-- The cylinder on `X` relative to the subcomplex `{x₀}`, before its base and its total space are
rewritten. -/
@[instance_reducible]
private def relCWComplexCylinderAux :
    RelCWComplex (univ ×ˢ univ : Set (X × I))
      (univ ×ˢ {0, 1} ∪ (baseSubcomplex X x₀ : Set X) ×ˢ univ) :=
  @TauCeti.relCWComplexCylinder X _ univ (baseSubcomplex X x₀) (baseSubcomplex X x₀).relCWComplex _

variable (X x₀) in
private theorem id_image_base :
    id '' (univ ×ˢ {0, 1} ∪ (baseSubcomplex X x₀ : Set X) ×ˢ univ : Set (X × I)) =
      reducedSuspensionLocus X x₀ := by
  ext ⟨x, s⟩
  simp only [image_id, coe_singletonSubcomplex, mem_union, mem_prod, mem_univ, mem_insert_iff,
    mem_singleton_iff, true_and, and_true, mem_reducedSuspensionLocus]
  tauto

variable (X x₀) in
/-- **The cylinder on a CW complex based at a `0`-cell.** The cylinder `X × I` is a CW complex
relative to `X × {0, 1} ∪ {x₀} × I`, the locus that the reduced suspension collapses. It has no
`0`-cells, and its `(n + 1)`-cells are the products of the `n`-cells of `X` other than the basepoint
with the open interval (`TauCeti.ReducedSuspension.cylinderCellEquiv`). This is
`TauCeti.relCWComplexCylinder` for `X` relative to `{x₀}`. -/
@[instance_reducible]
def cylinderRelCWComplex : RelCWComplex (univ : Set (X × I)) (reducedSuspensionLocus X x₀) :=
  letI := relCWComplexCylinderAux X x₀
  IsClosedEmbedding.id.relCWComplex ((image_id _).trans univ_prod_univ) (id_image_base X x₀)

/-- The cylinder on `X` relative to its two ends and the segment over the basepoint has no
`0`-cells. -/
instance isEmpty_cell_cylinderRelCWComplex_zero :
    IsEmpty (@cell (X × I) _ univ _ (cylinderRelCWComplex X x₀) 0) :=
  letI := relCWComplexCylinderAux X x₀
  (IsClosedEmbedding.id.relCWComplexCellEquiv ((image_id _).trans univ_prod_univ)
    (id_image_base X x₀) 0).isEmpty

variable (X x₀) in
/-- The `(n + 1)`-cells of the cylinder on `X` relative to its two ends and the segment over the
basepoint are the `n`-cells of `X` whose open cell does not contain the basepoint. -/
def cylinderCellEquiv (n : ℕ) :
    @cell (X × I) _ univ _ (cylinderRelCWComplex X x₀) (n + 1) ≃
      {c : cell (univ : Set X) n // x₀ ∉ openCell n c} :=
  letI := relCWComplexCylinderAux X x₀
  (IsClosedEmbedding.id.relCWComplexCellEquiv ((image_id _).trans univ_prod_univ)
    (id_image_base X x₀) (n + 1)).trans <|
  (@cellCylinderEquiv X _ univ (baseSubcomplex X x₀) (baseSubcomplex X x₀).relCWComplex _
    n).trans <| ((baseSubcomplex X x₀).relCWComplexCellEquiv n).trans <|
      Equiv.subtypeEquivRight fun c ↦ not_congr (mem_singletonSubcomplex_I hx₀.out c)

section Cylinder

variable {n : ℕ} (c : {c : cell (univ : Set X) n // x₀ ∉ openCell n c})

/-- The characteristic map of the cell of the cylinder over an `n`-cell of `X` with characteristic
map `φ` sends `x` to `(φ (Fin.init x), projIcc 0 1 _ ((x (Fin.last n) + 1) / 2))`. On the closed
unit ball the interval coordinate is `(x (Fin.last n) + 1) / 2`. -/
@[simp]
theorem cylinderRelCWComplex_map_cylinderCellEquiv_symm (x : Fin (n + 1) → ℝ) :
    @RelCWComplex.map (X × I) _ univ _ (cylinderRelCWComplex X x₀) (n + 1)
        ((cylinderCellEquiv X x₀ n).symm c) x =
      (RelCWComplex.map n c.val (Fin.init x),
        projIcc 0 1 zero_le_one ((x (Fin.last n) + 1) / 2)) := by
  let := relCWComplexCylinderAux X x₀
  rw [IsClosedEmbedding.id.coe_map_relCWComplex ((image_id _).trans univ_prod_univ)
    (id_image_base X x₀),
    Function.id_comp, @map_relCWComplexCylinder_apply X _ univ (baseSubcomplex X x₀)
    (baseSubcomplex X x₀).relCWComplex, RelCWComplex.Subcomplex.map_relCWComplex]
  simp [cylinderCellEquiv]

-- This lemma and the next two have high priority, since the lemmas on images of cells, on cylinders
-- and on subcomplexes also apply to their left sides.
/-- The open cell of the cylinder over an `n`-cell of `X` is the product of its open cell with the
open interval `(0, 1)`. -/
@[simp high]
theorem cylinderRelCWComplex_openCell_cylinderCellEquiv_symm :
    @openCell (X × I) _ univ _ (cylinderRelCWComplex X x₀) (n + 1)
        ((cylinderCellEquiv X x₀ n).symm c) = openCell n c.val ×ˢ Ioo 0 1 := by
  let := relCWComplexCylinderAux X x₀
  rw [IsClosedEmbedding.id.openCell_relCWComplex ((image_id _).trans univ_prod_univ)
    (id_image_base X x₀),
    image_id, @openCell_relCWComplexCylinder X _ univ (baseSubcomplex X x₀)
    (baseSubcomplex X x₀).relCWComplex, RelCWComplex.Subcomplex.openCell_relCWComplex]
  simp [cylinderCellEquiv]

/-- The closed cell of the cylinder over an `n`-cell of `X` is the product of its closed cell with
the interval. -/
@[simp high]
theorem cylinderRelCWComplex_closedCell_cylinderCellEquiv_symm :
    @closedCell (X × I) _ univ _ (cylinderRelCWComplex X x₀) (n + 1)
        ((cylinderCellEquiv X x₀ n).symm c) = closedCell n c.val ×ˢ univ := by
  let := relCWComplexCylinderAux X x₀
  rw [IsClosedEmbedding.id.closedCell_relCWComplex ((image_id _).trans univ_prod_univ)
    (id_image_base X x₀),
    image_id, @closedCell_relCWComplexCylinder X _ univ (baseSubcomplex X x₀)
    (baseSubcomplex X x₀).relCWComplex, RelCWComplex.Subcomplex.closedCell_relCWComplex]
  simp [cylinderCellEquiv]

/-- The frontier of the cell of the cylinder over an `n`-cell of `X` consists of the product of its
frontier with the interval and of its closed cell at the two ends. -/
@[simp high]
theorem cylinderRelCWComplex_cellFrontier_cylinderCellEquiv_symm :
    @cellFrontier (X × I) _ univ _ (cylinderRelCWComplex X x₀) (n + 1)
        ((cylinderCellEquiv X x₀ n).symm c) =
      cellFrontier n c.val ×ˢ univ ∪ closedCell n c.val ×ˢ {0, 1} := by
  let := relCWComplexCylinderAux X x₀
  rw [IsClosedEmbedding.id.cellFrontier_relCWComplex ((image_id _).trans univ_prod_univ)
    (id_image_base X x₀),
    image_id, @cellFrontier_relCWComplexCylinder X _ univ (baseSubcomplex X x₀)
    (baseSubcomplex X x₀).relCWComplex, RelCWComplex.Subcomplex.cellFrontier_relCWComplex,
    RelCWComplex.Subcomplex.closedCell_relCWComplex]
  simp [cylinderCellEquiv]

end Cylinder

/-- The cylinder on a finite CW complex, relative to its two ends and the segment over the
basepoint, is finite. -/
theorem finite_cylinderRelCWComplex [RelCWComplex.Finite (univ : Set X)] :
    @RelCWComplex.Finite (X × I) _ univ _ (cylinderRelCWComplex X x₀) := by
  have h := (baseSubcomplex X x₀).finite_relCWComplex
  let := relCWComplexCylinderAux X x₀
  have : RelCWComplex.Finite (univ ×ˢ univ : Set (X × I)) :=
    @finite_relCWComplexCylinder X _ univ _ (baseSubcomplex X x₀).relCWComplex _ h
  exact IsClosedEmbedding.id.finite_relCWComplex ((image_id _).trans univ_prod_univ)
    (id_image_base X x₀)

variable (X x₀) in
/-- The CW structure on the pointed quotient of the cylinder by the collapsed locus. -/
@[instance_reducible]
private def quotientCWComplex :
    CWComplex (univ : Set (reducedSuspensionPair X x₀).ordinaryPairQuotient) :=
  ordinaryPairQuotientCWComplex (hB := cylinderRelCWComplex X x₀)

variable (X x₀) in
/-- The identification of the pointed quotient of the cylinder with the reduced suspension. -/
private abbrev quotientHomeomorph :
    (reducedSuspensionPair X x₀).ordinaryPairQuotient ≃ₜ ReducedSuspension X x₀ :=
  (homeomorphOrdinaryPairQuotient X x₀).symm

variable (X x₀) in
omit [T2Space X] [CWComplex (univ : Set X)] hx₀ in
private theorem quotientHomeomorph_image_univ : quotientHomeomorph X x₀ '' univ = univ :=
  image_univ_of_surjective (quotientHomeomorph X x₀).surjective

/-- **The reduced suspension of a CW complex based at a `0`-cell is a CW complex.** It has one
`0`-cell, the basepoint, and one `(n + 1)`-cell for each `n`-cell of `X` other than the basepoint
(`TauCeti.ReducedSuspension.cellEquiv`), whose characteristic map is the suspension of that of the
cell of `X` (`TauCeti.ReducedSuspension.cwComplex_map_cellEquiv_symm`). -/
@[instance_reducible]
def cwComplex : CWComplex (univ : Set (ReducedSuspension X x₀)) :=
  letI := quotientCWComplex X x₀
  letI := (quotientHomeomorph X x₀).isClosedEmbedding.relCWComplex (C := univ) (D := ∅)
    (C' := univ) (D' := ∅) (quotientHomeomorph_image_univ X x₀) (image_empty _)
  RelCWComplex.toCWComplex univ

attribute [instance] cwComplex

/-- The cells of the reduced suspension are those of the point together with those of the
cylinder on `X` relative to its basepoint. -/
private def quotientCellEquiv (n : ℕ) :
    letI := cylinderRelCWComplex X x₀
    cell (univ : Set (ReducedSuspension X x₀)) n ≃
      cell (univ : Set PUnit.{u + 1}) n ⊕ cell (univ : Set (X × I)) n :=
  letI := quotientCWComplex X x₀
  ((quotientHomeomorph X x₀).isClosedEmbedding.relCWComplexCellEquiv (C := univ) (D := ∅)
    (C' := univ) (D' := ∅) (quotientHomeomorph_image_univ X x₀) (image_empty _) n).trans
      (ordinaryPairQuotientCWComplexCellEquiv (hB := cylinderRelCWComplex X x₀) _ n)

private theorem map_quotientCellEquiv_symm {n : ℕ}
    (c : letI := cylinderRelCWComplex X x₀
      cell (univ : Set PUnit.{u + 1}) n ⊕ cell (univ : Set (X × I)) n) (y : Fin n → ℝ) :
    RelCWComplex.map n ((quotientCellEquiv n).symm c) y =
      letI := quotientCWComplex X x₀
      quotientHomeomorph X x₀ (RelCWComplex.map n ((ordinaryPairQuotientCWComplexCellEquiv
        (hB := cylinderRelCWComplex X x₀) (reducedSuspensionLocus X x₀) n).symm c) y) := by
  let := quotientCWComplex X x₀
  have h := congrFun ((quotientHomeomorph X x₀).isClosedEmbedding.coe_map_relCWComplex (C := univ)
    (D := ∅) (C' := univ) (D' := ∅) (quotientHomeomorph_image_univ X x₀) (image_empty _) n
    (((quotientHomeomorph X x₀).isClosedEmbedding.relCWComplexCellEquiv (C := univ) (D := ∅)
      (C' := univ) (D' := ∅) (quotientHomeomorph_image_univ X x₀) (image_empty _) n).symm
        ((ordinaryPairQuotientCWComplexCellEquiv (hB := cylinderRelCWComplex X x₀) _ n).symm c))) y
  rw [Equiv.apply_symm_apply] at h
  -- `cwComplex` and `quotientCellEquiv` are by definition the structure and the equivalence in `h`.
  exact h

variable (X x₀) in
/-- **The cells of the reduced suspension.** The `(n + 1)`-cells of `ΣX` are the `n`-cells of
`X` whose open cell does not contain the basepoint, that is, all `n`-cells of `X` except the
`0`-cell at the basepoint. -/
def cellEquiv (n : ℕ) :
    cell (univ : Set (ReducedSuspension X x₀)) (n + 1) ≃
      {c : cell (univ : Set X) n // x₀ ∉ openCell n c} :=
  letI := cylinderRelCWComplex X x₀
  ((quotientCellEquiv (n + 1)).trans (Equiv.emptySum _ _)).trans (cylinderCellEquiv X x₀ n)

/-- The cell of the reduced suspension over an `n`-cell `c` of `X` comes from the cell of the
relative cylinder over `c`. -/
private theorem cellEquiv_symm_apply {n : ℕ}
    (c : {c : cell (univ : Set X) n // x₀ ∉ openCell n c}) :
    (cellEquiv X x₀ n).symm c = (quotientCellEquiv (n + 1)).symm
      (.inr (letI := cylinderRelCWComplex X x₀; (cylinderCellEquiv X x₀ n).symm c)) := by
  rw [Equiv.symm_apply_eq]
  simp [cellEquiv]

/-- On the closed unit ball, the characteristic map of the cell of the reduced suspension over an
`n`-cell `c` of `X` is that of the cell of the relative cylinder over `c`, followed by the
projection onto the reduced suspension. -/
private theorem cwComplex_map_cellEquiv_symm_eq {n : ℕ}
    (c : {c : cell (univ : Set X) n // x₀ ∉ openCell n c}) {y : Fin (n + 1) → ℝ}
    (hy : y ∈ closedBall (0 : Fin (n + 1) → ℝ) 1) :
    RelCWComplex.map (n + 1) ((cellEquiv X x₀ n).symm c) y =
      mk (@RelCWComplex.map (X × I) _ _ _ (cylinderRelCWComplex X x₀) (n + 1)
        ((cylinderCellEquiv X x₀ n).symm c) y) := by
  rw [cellEquiv_symm_apply, map_quotientCellEquiv_symm]
  exact (congrArg _ (ordinaryPairQuotientCWComplex_map_inr (hB := cylinderRelCWComplex X x₀)
      ((cylinderCellEquiv X x₀ n).symm c) ⟨y, hy⟩)).trans (homeomorphOrdinaryPairQuotient_symm_π _)

/-- **The cells of the reduced suspension are suspensions.** The characteristic map of the
`(n + 1)`-cell of `ΣX` over an `n`-cell `c` of `X` with characteristic map `φ` sends `x` to
`[φ (Fin.init x), (x (Fin.last n) + 1) / 2]`. -/
@[simp]
theorem cwComplex_map_cellEquiv_symm {n : ℕ}
    (c : {c : cell (univ : Set X) n // x₀ ∉ openCell n c})
    (x : closedBall (0 : Fin (n + 1) → ℝ) 1) :
    RelCWComplex.map (n + 1) ((cellEquiv X x₀ n).symm c) x =
      mk (RelCWComplex.map n c.val (Fin.init x.val),
        projIcc 0 1 zero_le_one ((x.val (Fin.last n) + 1) / 2)) := by
  rw [cwComplex_map_cellEquiv_symm_eq c x.property, cylinderRelCWComplex_map_cylinderCellEquiv_symm]

/-- The open cell of the reduced suspension over an `n`-cell of `X` is the image of the product of
its open cell with the open interval `(0, 1)`. -/
@[simp]
theorem cwComplex_openCell_cellEquiv_symm {n : ℕ}
    (c : {c : cell (univ : Set X) n // x₀ ∉ openCell n c}) :
    openCell (n + 1) ((cellEquiv X x₀ n).symm c) = mk '' (openCell n c.val ×ˢ Ioo 0 1) := by
  let := cylinderRelCWComplex X x₀
  rw [← cylinderRelCWComplex_openCell_cylinderCellEquiv_symm c, openCell, openCell, image_image]
  exact image_congr fun y hy ↦ cwComplex_map_cellEquiv_symm_eq c (ball_subset_closedBall hy)

/-- The closed cell of the reduced suspension over an `n`-cell of `X` is the image of the product
of its closed cell with the interval. -/
@[simp]
theorem cwComplex_closedCell_cellEquiv_symm {n : ℕ}
    (c : {c : cell (univ : Set X) n // x₀ ∉ openCell n c}) :
    closedCell (n + 1) ((cellEquiv X x₀ n).symm c) = mk '' (closedCell n c.val ×ˢ univ) := by
  let := cylinderRelCWComplex X x₀
  rw [← cylinderRelCWComplex_closedCell_cylinderCellEquiv_symm c, closedCell, closedCell,
    image_image]
  exact image_congr fun y hy ↦ cwComplex_map_cellEquiv_symm_eq c hy

/-- **The only `0`-cell of the reduced suspension is the basepoint.** -/
@[simp]
theorem cwComplex_map_zero (c : cell (univ : Set (ReducedSuspension X x₀)) 0) (x : Fin 0 → ℝ) :
    RelCWComplex.map 0 c x = basepoint := by
  let := cylinderRelCWComplex X x₀
  obtain ⟨c, rfl⟩ := (quotientCellEquiv (X := X) (x₀ := x₀) 0).symm.surjective c
  rcases c with c | c
  · rw [map_quotientCellEquiv_symm]
    exact (congrArg _ (ordinaryPairQuotientCWComplex_map_inl
      (hB := cylinderRelCWComplex X x₀) c x)).trans
        homeomorphOrdinaryPairQuotient_symm_basepoint
  · exact (IsEmpty.false c).elim

/-- **The reduced suspension has exactly one `0`-cell**, whose characteristic map is the basepoint
(`TauCeti.ReducedSuspension.cwComplex_map_zero`). -/
@[instance_reducible]
def uniqueCellZero : Unique (cell (univ : Set (ReducedSuspension X x₀)) 0) where
  default :=
    letI := cylinderRelCWComplex X x₀
    (quotientCellEquiv 0).symm (.inl ⟨PUnit.unit, mem_univ _⟩)
  uniq _ := injective_map_zero _ (by simp only [cwComplex_map_zero])

attribute [instance] uniqueCellZero

/-- **The basepoint of the reduced suspension is a `0`-cell.** -/
theorem basepoint_mem_skeletonLT_one :
    (basepoint : ReducedSuspension X x₀) ∈ skeletonLT (univ : Set (ReducedSuspension X x₀)) 1 := by
  let c : cell (univ : Set (ReducedSuspension X x₀)) 0 := default
  rw [← cwComplex_map_zero c ![]]
  exact closedCell_subset_skeletonLT 0 c
    (closedCell_zero_eq_singleton.symm.subset (mem_singleton _))

instance : Fact ((basepoint : ReducedSuspension X x₀) ∈
    skeletonLT (univ : Set (ReducedSuspension X x₀)) 1) :=
  ⟨basepoint_mem_skeletonLT_one⟩

/-- The reduced suspension of a finite CW complex based at a `0`-cell is a finite CW complex. -/
instance finite_cwComplex [RelCWComplex.Finite (univ : Set X)] :
    RelCWComplex.Finite (univ : Set (ReducedSuspension X x₀)) := by
  let := quotientCWComplex X x₀
  have : RelCWComplex.Finite (univ : Set (reducedSuspensionPair X x₀).ordinaryPairQuotient) :=
    @finite_ordinaryPairQuotientCWComplex (X × I) _ _ _ (cylinderRelCWComplex X x₀)
      finite_cylinderRelCWComplex
  -- `cwComplex` is by definition the structure transported along `quotientHomeomorph`.
  exact (quotientHomeomorph X x₀).isClosedEmbedding.finite_relCWComplex (C := univ) (D := ∅)
    (C' := univ) (D' := ∅) (quotientHomeomorph_image_univ X x₀) (image_empty _)

end ReducedSuspension

end TauCeti
