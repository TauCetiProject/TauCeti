/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Image
public import TauCeti.Topology.CWComplex.Classical.Regular.Normal
public import TauCeti.Topology.CWComplex.Classical.Sigma
import TauCeti.Topology.CWComplex.Classical.ClosedCell
import TauCeti.Topology.CWComplex.Classical.Regular.Frontier
import TauCeti.Topology.Compactness.Compact

/-!
# Regular CW complexes

A CW complex is *regular* when each of its characteristic maps is injective on the closed unit
ball. In a Hausdorff space every closed cell is then an embedded closed ball
(`Topology.RelCWComplex.IsRegular.closedCellHomeomorph`) whose frontier is an embedded sphere
(`Topology.RelCWComplex.IsRegular.cellFrontierHomeomorph`).

The main result is that a regular CW complex in a Hausdorff space is normal: every closed cell is a
subcomplex (`Topology.RelCWComplex.IsRegular.isNormal`). The attaching maps of a CW complex are
only required to land in a skeleton, so this is a theorem and not part of the definition. It is what
makes the inclusion order on the closed cells of a regular complex carry its topology: the frontier
of an `(n + 1)`-cell is the union of the closed `n`-cells it contains
(`Topology.RelCWComplex.IsRegular.cellFrontier_eq_iUnion_closedCell`).

Regularity passes to subcomplexes. The image of a complex under a closed embedding, or its extension
along an embedding, is regular exactly when the complex is, and a disjoint union is regular exactly
when all its summands are.

The structure `TauCeti.RegularCellDecomposition` is a decomposition into embedded cells in which the
frontiers are unions of cells by definition.

## Main definitions

* `Topology.RelCWComplex.IsRegular`: the characteristic maps are injective on the closed unit ball.
* `Topology.RelCWComplex.IsRegular.closedCellHomeomorph`,
  `Topology.RelCWComplex.IsRegular.cellFrontierHomeomorph`: the closed cells of a regular complex
  are balls and their frontiers are spheres.

## Main results

* `Topology.RelCWComplex.IsRegular.isNormal`: regular CW complexes are normal.
* `Topology.RelCWComplex.IsRegular.exists_subcomplex_eq_closedCell`: every closed cell of a regular
  CW complex is the underlying set of a subcomplex. For a relative complex it is the union of the
  closed cell with the base
  (`Topology.RelCWComplex.IsRegular.exists_subcomplex_eq_base_union_closedCell`).
* `Topology.RelCWComplex.IsRegular.cellFrontier_eq_iUnion_closedCell`: the frontier of an
  `(n + 1)`-cell is the union of the closed `n`-cells it contains.

## References

* A. T. Lundell, S. Weingram, *The Topology of CW Complexes*, Van Nostrand Reinhold (1969),
  Chapter III.
-/

public section

noncomputable section

open Metric Set

namespace Topology

namespace RelCWComplex

section RelCWComplex

variable {X : Type*} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

variable (C) in
/-- A CW complex is **regular** if every characteristic map is injective on the closed unit
ball. -/
def IsRegular : Prop :=
  ∀ (n : ℕ) (i : cell C n), InjOn (map n i) (closedBall 0 1)

/-- The definition of regularity, as an equivalence. -/
theorem isRegular_iff :
    IsRegular C ↔ ∀ (n : ℕ) (i : cell C n), InjOn (map n i) (closedBall 0 1) :=
  Iff.rfl

namespace IsRegular

/-- The characteristic maps of a regular CW complex are injective on the closed unit ball. -/
theorem injOn_map (hC : IsRegular C) (n : ℕ) (i : cell C n) :
    InjOn (map n i) (closedBall 0 1) :=
  hC n i

variable [T2Space X]

/-- The characteristic maps of a regular CW complex in a Hausdorff space are closed embeddings of
the closed unit ball. -/
theorem isClosedEmbedding_domRestrict_map (hC : IsRegular C) (n : ℕ) (i : cell C n) :
    IsClosedEmbedding ((closedBall 0 1).domRestrict (map n i)) :=
  (isCompact_closedBall _ _).isClosedEmbedding_domRestrict (continuousOn n i) (hC.injOn_map n i)

/-- A closed `n`-cell of a regular CW complex in a Hausdorff space is homeomorphic to the closed
unit ball of `Fin n → ℝ`, through its characteristic map. -/
def closedCellHomeomorph (hC : IsRegular C) (n : ℕ) (i : cell C n) :
    closedBall (0 : Fin n → ℝ) 1 ≃ₜ closedCell n i :=
  (hC.isClosedEmbedding_domRestrict_map n i).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_domRestrict _ _))

@[simp]
theorem coe_closedCellHomeomorph_apply (hC : IsRegular C) (n : ℕ) (i : cell C n)
    (y : closedBall (0 : Fin n → ℝ) 1) : (hC.closedCellHomeomorph n i y : X) = map n i y :=
  (rfl)

/-- The frontier of an `n`-cell of a regular CW complex in a Hausdorff space is homeomorphic to the
unit sphere of `Fin n → ℝ`, through the characteristic map. -/
def cellFrontierHomeomorph (hC : IsRegular C) (n : ℕ) (i : cell C n) :
    sphere (0 : Fin n → ℝ) 1 ≃ₜ cellFrontier n i :=
  ((isCompact_sphere _ _).isClosedEmbedding_domRestrict
      ((continuousOn n i).mono sphere_subset_closedBall)
      ((hC.injOn_map n i).mono sphere_subset_closedBall)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_domRestrict _ _))

@[simp]
theorem coe_cellFrontierHomeomorph_apply (hC : IsRegular C) (n : ℕ) (i : cell C n)
    (y : sphere (0 : Fin n → ℝ) 1) : (hC.cellFrontierHomeomorph n i y : X) = map n i y :=
  (rfl)

/-- In a regular CW complex in a Hausdorff space every closed `n`-cell is homeomorphic to the closed
unit ball of `Fin n → ℝ`, and its frontier to the unit sphere. The homeomorphisms are
`Topology.RelCWComplex.IsRegular.closedCellHomeomorph` and
`Topology.RelCWComplex.IsRegular.cellFrontierHomeomorph`. -/
theorem nonempty_homeomorph_closedCell (hC : IsRegular C) (n : ℕ) (i : cell C n) :
    Nonempty (closedCell n i ≃ₜ closedBall (0 : Fin n → ℝ) 1) ∧
      Nonempty (cellFrontier n i ≃ₜ sphere (0 : Fin n → ℝ) 1) :=
  ⟨⟨(hC.closedCellHomeomorph n i).symm⟩, ⟨(hC.cellFrontierHomeomorph n i).symm⟩⟩

/-- A subcomplex of a regular CW complex is regular. -/
theorem subcomplex (hC : IsRegular C) (E : Subcomplex C) : IsRegular (E : Set X) :=
  fun n i ↦ hC n i.val

/-- **Regular CW complexes are normal.** In a Hausdorff space, the union of the base and any closed
cell of a regular relative CW complex is a subcomplex. -/
theorem isNormal (hC : IsRegular C) : IsNormal C := by
  refine isNormal_iff.2 fun n ↦ ?_
  induction n with
  | zero => exact fun i m j ↦ openCell_subset_closedCell_zero
  | succ n ih =>
    rintro i m j ⟨x, hxj, hxi⟩
    rw [← cellFrontier_union_openCell_eq_closedCell] at hxi
    rcases hxi with hxi | hxi
    · -- The point lies in a closed `n`-cell contained in the frontier.
      rcases cellFrontier_subset_base_union_iUnion_closedCell_of_injOn
        ((hC.injOn_map (n + 1) i).mono sphere_subset_closedBall) hxi with hxD | hxe
      · exact ((disjointBase m j).notMem_of_mem_left hxj hxD).elim
      · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hxe
        exact (ih e j ⟨x, hxj, hxe⟩).trans (he.trans (cellFrontier_subset_closedCell _ i))
    · cases eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨x, hxj, hxi⟩)
      exact openCell_subset_closedCell _ _

/-- In a regular relative CW complex in a Hausdorff space, the union of the base and any closed cell
is the underlying set of a subcomplex. -/
theorem exists_subcomplex_eq_base_union_closedCell (hC : IsRegular C) (n : ℕ) (i : cell C n) :
    ∃ E : Subcomplex C, (E : Set X) = D ∪ closedCell n i :=
  hC.isNormal.exists_subcomplex_eq_base_union_closedCell n i

end IsRegular

end RelCWComplex

section CWComplex

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

namespace IsRegular

/-- Every closed cell of a regular CW complex in a Hausdorff space is the underlying set of a
subcomplex. -/
theorem exists_subcomplex_eq_closedCell (hC : IsRegular C) (n : ℕ) (i : cell C n) :
    ∃ E : Subcomplex C, (E : Set X) = closedCell n i :=
  hC.isNormal.exists_subcomplex_eq_closedCell n i

/-- In a regular CW complex in a Hausdorff space, the frontier of an `(n + 1)`-cell is the union of
the closed `n`-cells it contains. -/
theorem cellFrontier_eq_iUnion_closedCell (hC : IsRegular C) (n : ℕ) (i : cell C (n + 1)) :
    cellFrontier (n + 1) i =
      ⋃ (e : cell C n) (_ : closedCell n e ⊆ cellFrontier (n + 1) i), closedCell n e := by
  refine subset_antisymm ?_ (iUnion₂_subset fun e he ↦ he)
  simpa only [empty_union] using cellFrontier_subset_base_union_iUnion_closedCell_of_injOn
    ((hC.injOn_map (n + 1) i).mono sphere_subset_closedBall)

end IsRegular

end CWComplex

end RelCWComplex

/-! ### Embeddings and disjoint unions -/

section IsEmbedding

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {C D : Set X}
  [RelCWComplex C D] {C' D' : Set Y}

/-- The extension `D' ∪ f '' C` of a relative CW complex `(C, D)` along a map `f` that embeds a
closed set containing `C` is regular exactly when `(C, D)` is. -/
@[simp]
theorem IsEmbedding.isRegular_relCWComplex_iff {S : Set X} (hf : IsEmbedding (S.domRestrict f))
    (hS : IsClosed S) (hCS : C ⊆ S) (hD' : IsClosed D') (hpre : f ⁻¹' D' ∩ C = D)
    (hcl : closure (f '' (C \ D)) ⊆ f '' S) (hC' : D' ∪ f '' C = C') :
    letI := hf.relCWComplex hS hCS hD' hpre hcl hC'
    RelCWComplex.IsRegular C' ↔ RelCWComplex.IsRegular C := by
  let := hf.relCWComplex hS hCS hD' hpre hcl hC'
  rw [RelCWComplex.isRegular_iff, RelCWComplex.isRegular_iff]
  refine forall_congr' fun n ↦
    (hf.relCWComplexCellEquiv hS hCS hD' hpre hcl hC' n).forall_congr fun i ↦ ?_
  rw [hf.coe_map_relCWComplex hS hCS hD' hpre hcl hC']
  exact ⟨fun h ↦ h.of_comp, fun h ↦ (injOn_iff_injective.2 hf.injective).comp h fun y hy ↦
    hCS (RelCWComplex.closedCell_subset_complex n _ (mem_image_of_mem _ hy))⟩

/-- The image of a CW complex under a closed embedding is regular exactly when the complex is. -/
@[simp]
theorem IsClosedEmbedding.isRegular_relCWComplex_iff (hf : IsClosedEmbedding f) (hC : f '' C = C')
    (hD : f '' D = D') :
    letI := hf.relCWComplex hC hD
    RelCWComplex.IsRegular C' ↔ RelCWComplex.IsRegular C := by
  let := hf.relCWComplex hC hD
  rw [RelCWComplex.isRegular_iff, RelCWComplex.isRegular_iff]
  refine forall_congr' fun n ↦ (hf.relCWComplexCellEquiv hC hD n).forall_congr fun i ↦ ?_
  rw [hf.coe_map_relCWComplex hC hD]
  exact ⟨fun h ↦ h.of_comp, fun h ↦ hf.injective.injOn.comp h (mapsTo_univ _ _)⟩

end IsEmbedding

section Sigma

universe u

variable {ι : Type u} {X : ι → Type u} [∀ i, TopologicalSpace (X i)] (C : ∀ i, Set (X i))

/-- A disjoint union of relative CW complexes is regular exactly when every summand is. -/
@[simp]
theorem RelCWComplex.isRegular_sigma_iff (D : ∀ i, Set (X i)) [∀ i, RelCWComplex (C i) (D i)] :
    letI := RelCWComplex.sigma C D
    IsRegular (univ.sigma C) ↔ ∀ i, IsRegular (C i) := by
  let := RelCWComplex.sigma C D
  simp only [isRegular_iff]
  rw [forall_comm]
  refine forall_congr' fun n ↦ (sigmaCellEquiv C D n).forall_congr_left.trans ?_
  rw [Sigma.forall]
  refine forall₂_congr fun i j ↦ ?_
  rw [coe_map_sigma]
  exact ⟨fun h ↦ h.of_comp, fun h ↦ sigma_mk_injective.injOn.comp h (mapsTo_univ _ _)⟩

/-- A disjoint union of CW complexes is regular exactly when every summand is. -/
@[simp]
theorem CWComplex.isRegular_sigma_iff [∀ i, CWComplex (C i)] :
    RelCWComplex.IsRegular (univ.sigma C) ↔ ∀ i, RelCWComplex.IsRegular (C i) :=
  RelCWComplex.isRegular_sigma_iff C fun _ ↦ ∅

/-- A disjoint union of spaces with CW structures is regular exactly when every summand is. -/
@[simp]
theorem CWComplex.isRegular_sigmaUniv_iff [∀ i, CWComplex (univ : Set (X i))] :
    RelCWComplex.IsRegular (univ : Set (Σ i, X i)) ↔
      ∀ i, RelCWComplex.IsRegular (univ : Set (X i)) :=
  CWComplex.isRegular_sigma_iff fun i ↦ (univ : Set (X i))

end Sigma

end Topology
