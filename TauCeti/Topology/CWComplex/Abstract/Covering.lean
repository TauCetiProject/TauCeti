/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Topology.CWComplex.Abstract.OpenCell
import TauCeti.Topology.CWComplex.Abstract.CellAttachment
import TauCeti.Topology.CWComplex.Abstract.AttachCells
import TauCeti.AlgebraicTopology.Disk
import TauCeti.Topology.Category.TopCat.Pullback
import TauCeti.Topology.Category.TopCat.RelativeCellComplex
import TauCeti.Topology.Covering.Convex

/-!
# Lifting attached cells to a covering space

Let `Y` be obtained from `X` by attaching `n`-cells, and let `p : E ⟶ Y` be a covering map with
restriction `X' ⟶ X` to `X`. Disks are simply connected, so a cell of `Y` has a unique lift to `E`
through every point over a given point of the cell. This file shows that `E` is obtained from `X'`
by attaching the lifts of the cells (`HomotopicalAlgebra.AttachCells.ofIsCoveringMap`).

The lifts are given as a family in which every lift occurs once, and not taken to be all lifts. In
this way the user chooses the characteristic maps and their index type, for instance the points of
`E` over a base point.

The map from `X'` with the lifted cells attached to `E` is bijective because every point of a cell
has exactly one preimage in each of its lifts. It is open because `Y` has the final topology for `X`
and its cells and `p` is a local homeomorphism.

For classical CW complexes in a Hausdorff space, `TauCeti.cwComplexPreimage` in
`TauCeti.Topology.CWComplex.Classical.Covering` lifts the whole cell structure at once, through the
centres of the cells. Here one stage of attaching cells to an arbitrary space is lifted.

## Main declarations

* `IsCoveringMap.existsUnique_disk_lift`: disks lift uniquely through covering maps.
* `HomotopicalAlgebra.AttachCells.ofIsCoveringMap`: a covering of a space with cells attached is
  obtained by attaching the lifted cells.
* `HomotopicalAlgebra.AttachCells.ofIsCoveringMap_cell`: its cells are the given lifts.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 1.3 and the Appendix.
-/

public section

noncomputable section

open CategoryTheory Limits Topology TopCat Set

universe u

/-- **A disk lifts uniquely through a covering map** once the lift of one of its points is
prescribed. -/
theorem IsCoveringMap.existsUnique_disk_lift {E Y : TopCat.{u}} {p : E ⟶ Y} (hp : IsCoveringMap p)
    {n : ℕ} (φ : 𝔻 n ⟶ Y) (z : 𝔻 n) (e : E) (he : p e = φ z) :
    ∃! ℓ : 𝔻 n ⟶ E, ℓ z = e ∧ ℓ ≫ p = φ := by
  -- The disk is the lift to `Type u` of the closed unit ball, which is convex.
  obtain ⟨F, ⟨hF, hpF⟩, huniq⟩ := hp.existsUnique_continuousMap_lifts_of_convex
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (φ.hom.comp ⟨ULift.up, continuous_uliftUp⟩) z.down e he
  refine ⟨ofHom (F.comp ⟨ULift.down, continuous_uliftDown⟩),
    ⟨hF, TopCat.ext fun w ↦ congrFun hpF w.down⟩, fun ℓ ⟨hℓ, hℓp⟩ ↦ TopCat.ext fun w ↦ ?_⟩
  exact ContinuousMap.congr_fun (huniq (ℓ.hom.comp ⟨ULift.up, continuous_uliftUp⟩)
    ⟨hℓ, funext fun v ↦ ConcreteCategory.congr_hom hℓp (ULift.up v)⟩) w.down

namespace HomotopicalAlgebra.AttachCells

variable {X Y X' E : TopCat.{u}} {f : X ⟶ Y} {f' : X' ⟶ E} {p' : X' ⟶ X} {p : E ⟶ Y} {n : ℕ}
  (c : AttachCells.{u} (RelativeCWComplex.basicCell n) f) {κ : Type u} {idx : κ → c.ι}
  {L : κ → (𝔻 n ⟶ E)}

/-- If every lift of every cell occurs exactly once among the `L k`, as tested at one point `z` of
the disk, then every point of `E` over a point of the `i`-th cell lies on exactly one of the lifts
of that cell. -/
private theorem existsUnique_lift_eq (hp : IsCoveringMap p) {z : 𝔻 n}
    (hL : ∀ k, L k ≫ p = c.cell (idx k))
    (hz : ∀ i e, p e = c.cell i z → ∃! k, idx k = i ∧ L k z = e)
    (i : c.ι) (w : 𝔻 n) (e : E) (he : p e = c.cell i w) : ∃! k, idx k = i ∧ L k w = e := by
  obtain ⟨ℓ, ⟨hℓ, hℓp⟩, -⟩ := hp.existsUnique_disk_lift (c.cell i) w e he
  obtain ⟨k, ⟨hk, hkz⟩, huniq⟩ := hz i (ℓ z) (ConcreteCategory.congr_hom hℓp z)
  have hLℓ {k'} (hk' : idx k' = i) {w' : 𝔻 n} (h : L k' w' = ℓ w') : L k' = ℓ :=
    (hp.existsUnique_disk_lift (c.cell i) w' (ℓ w') (ConcreteCategory.congr_hom hℓp w')).unique
      ⟨h, by rw [hL, hk']⟩ ⟨rfl, hℓp⟩
  refine ⟨k, ⟨hk, by rw [hLℓ hk hkz, hℓ]⟩, fun k' ⟨hk', hk'w⟩ ↦ huniq k' ⟨hk', ?_⟩⟩
  rw [hLℓ hk' (hk'w.trans hℓ.symm)]

/-- The space `E` of a covering of `Y` has the final topology for its subspace `X'` and the lifted
cells. Near a point of `O` the map `p` is injective on an open set `V`, and the topology of `Y`
shows that `p (O ∩ V)` is open. -/
private theorem isOpen_of_isOpen_preimage_lift (sq : IsPullback f' p' p f) (hp : IsCoveringMap p)
    (hL : ∀ k, L k ≫ p = c.cell (idx k))
    (hcell : ∀ i w e, p e = c.cell i w → ∃! k, idx k = i ∧ L k w = e) {O : Set E}
    (hO : IsOpen (f' ⁻¹' O)) (hOL : ∀ k, IsOpen (L k ⁻¹' O)) : IsOpen O := by
  refine isOpen_iff_forall_mem_open.2 fun e he ↦ ?_
  obtain ⟨ψ, heψ, hψ⟩ := hp.isLocalHomeomorph e
  have hW : IsOpen (p '' (O ∩ ψ.source)) := by
    rw [← isClosed_compl_iff, c.isClosed_iff]
    simp_rw [preimage_compl, isClosed_compl_iff]
    constructor
    · -- On `X`, the set `O` may be replaced by an open set `O'` with the same trace on `X'`.
      obtain ⟨O', hO', hOO'⟩ :=
        (sq.isEmbedding_fst c.toRelativeCWComplex.isClosedEmbedding.isEmbedding).isOpen_iff.1 hO
      convert (hp.isLocalHomeomorph.isOpenMap _ (hO'.inter ψ.open_source)).preimage
        f.hom.continuous using 1
      have hmem {x : X} {y : E} (h : p y = f x) : y ∈ O ↔ y ∈ O' := by
        obtain ⟨x', rfl, -⟩ := Types.exists_of_isPullback (sq.map (forget TopCat)) y x h
        exact (Set.ext_iff.1 hOO' x').symm
      ext x
      exact exists_congr fun y ↦ and_congr_left fun h ↦ and_congr_left fun _ ↦ hmem h
    · intro i
      convert isOpen_iUnion fun k : {k // idx k = i} ↦
        (hOL k).inter (ψ.open_source.preimage (L k).hom.continuous) using 1
      ext w
      simp only [mem_preimage, mem_image, mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨y, hy, hyw⟩
        obtain ⟨k, ⟨hk, rfl⟩, -⟩ := hcell i w y hyw
        exact ⟨k, hk, hy⟩
      · rintro ⟨k, rfl, hk⟩
        exact ⟨_, hk, ConcreteCategory.congr_hom (hL k) w⟩
  refine ⟨ψ.source ∩ p ⁻¹' (p '' (O ∩ ψ.source)), ?_,
    ψ.open_source.inter (hW.preimage p.hom.continuous), heψ, mem_image_of_mem _ ⟨he, heψ⟩⟩
  rintro y ⟨hy, y', ⟨hy'O, hy'⟩, hyy'⟩
  rw [hψ] at hyy'
  exact ψ.injOn hy' hy hyy' ▸ hy'O

variable {φ : κ → (∂𝔻 n ⟶ X')} (hφ : ∀ k, φ k ≫ f' = diskBoundaryInclusion n ≫ L k)

/-- The map induced by `X'` and the lifted cells is a bijection onto `E`. -/
private theorem bijective_cellAttachmentLift (sq : IsPullback f' p' p f)
    (hL : ∀ k, L k ≫ p = c.cell (idx k))
    (hcell : ∀ i w e, p e = c.cell i w → ∃! k, idx k = i ∧ L k w = e) :
    Function.Bijective (TauCeti.cellAttachmentLift φ f' L hφ) := by
  have hpL (k : κ) (w : 𝔻 n) : p (L k w) = c.cell (idx k) w := ConcreteCategory.congr_hom (hL k) w
  have hpf (x : X') : p (f' x) = f (p' x) := ConcreteCategory.congr_hom sq.w x
  have hf' := (sq.isEmbedding_fst c.toRelativeCWComplex.isClosedEmbedding.isEmbedding).injective
  -- A point of the interior of a cell is not in `X`.
  have hint {i : c.ι} {w : 𝔻 n} (hw : w ∉ range (diskBoundaryInclusion n)) (x : X) :
      f x ≠ c.cell i w := fun h ↦
    c.compl_range_eq_iUnion_image_cell.ge (mem_iUnion_of_mem i (mem_image_of_mem _ hw)) ⟨x, h⟩
  refine ⟨fun y y' h ↦ ?_, fun e ↦ ?_⟩
  · have hcases (y : TauCeti.cellAttachment φ) : (∃ x, TauCeti.cellAttachmentIncl φ x = y) ∨
        ∃ k, ∃ w ∉ range (diskBoundaryInclusion n), TauCeti.cellAttachmentCell φ k w = y := by
      refine or_iff_not_imp_left.2 fun hy ↦ ?_
      obtain ⟨k, w, hw, h⟩ := mem_iUnion.1 <|
        (TauCeti.cellAttachmentAttachCells φ).compl_range_eq_iUnion_image_cell.le hy
      exact ⟨k, w, hw, TauCeti.cellAttachmentAttachCells_cell φ k ▸ h⟩
    obtain ⟨x, rfl⟩ | ⟨k, w, hw, rfl⟩ := hcases y <;>
      obtain ⟨x', rfl⟩ | ⟨k', w', hw', rfl⟩ := hcases y' <;>
      simp only [← ConcreteCategory.comp_apply, TauCeti.cellAttachmentIncl_lift,
        TauCeti.cellAttachmentCell_lift] at h <;> have hpe := congrArg p h
    · rw [hf' h]
    · exact (hint hw' (p' x) (by rw [← hpf, hpe, hpL])).elim
    · exact (hint hw (p' x') (by rw [← hpf, ← hpe, hpL])).elim
    · rw [hpL, hpL] at hpe
      have hk : idx k = idx k' := by
        by_contra hne
        exact (c.disjoint_image_cell hne).ne_of_mem (mem_image_of_mem _ hw)
          (mem_image_of_mem _ hw') hpe
      rw [← hk] at hpe
      have hinj := c.isOpenEmbedding_domRestrict_cell (fun _ ↦
        (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion n).isClosed_range) (idx k)
      obtain rfl : w = w' := injOn_iff_injective.2 hinj.injective hw hw' hpe
      rw [(hcell (idx k) w (L k w) (hpL k w)).unique ⟨rfl, rfl⟩ ⟨hk.symm, h.symm⟩]
  · by_cases he : p e ∈ range f
    · obtain ⟨x, hx⟩ := he
      obtain ⟨x', rfl, -⟩ := Types.exists_of_isPullback (sq.map (forget TopCat)) e x hx.symm
      exact ⟨_, ConcreteCategory.congr_hom (TauCeti.cellAttachmentIncl_lift φ f' L hφ) x'⟩
    · obtain ⟨i, w, -, hw⟩ := mem_iUnion.1 (c.compl_range_eq_iUnion_image_cell.le he)
      obtain ⟨k, ⟨-, rfl⟩, -⟩ := hcell i w e hw.symm
      exact ⟨_, ConcreteCategory.congr_hom (TauCeti.cellAttachmentCell_lift φ f' L hφ k) w⟩

/-- The map induced by `X'` and the lifted cells is an isomorphism onto `E`. -/
private theorem isIso_cellAttachmentLift (sq : IsPullback f' p' p f) (hp : IsCoveringMap p)
    (hL : ∀ k, L k ≫ p = c.cell (idx k))
    (hcell : ∀ i w e, p e = c.cell i w → ∃! k, idx k = i ∧ L k w = e) :
    IsIso (TauCeti.cellAttachmentLift φ f' L hφ) := by
  have hbij := c.bijective_cellAttachmentLift hφ sq hL hcell
  refine TopCat.isIso_of_bijective_of_isOpenMap _ hbij fun U hU ↦
    c.isOpen_of_isOpen_preimage_lift sq hp hL hcell ?_ fun k ↦ ?_
  · convert hU.preimage (TauCeti.cellAttachmentIncl φ).hom.continuous using 1
    rw [← preimage_image_eq U hbij.injective, ← preimage_comp, ← TopCat.coe_comp,
      TauCeti.cellAttachmentIncl_lift, preimage_image_eq U hbij.injective]
  · convert hU.preimage (TauCeti.cellAttachmentCell φ k).hom.continuous using 1
    rw [← preimage_image_eq U hbij.injective, ← preimage_comp, ← TopCat.coe_comp,
      TauCeti.cellAttachmentCell_lift, preimage_image_eq U hbij.injective]

section OfIsCoveringMap

variable (sq : IsPullback f' p' p f) (hp : IsCoveringMap p) (z : 𝔻 n) (idx L)
  (hL : ∀ k, L k ≫ p = c.cell (idx k))
  (hz : ∀ i e, p e = c.cell i z → ∃! k, idx k = i ∧ L k z = e)

/-- **Cells lift to covering spaces.** Let `Y` be obtained from `X` by attaching `n`-cells, let
`p : E ⟶ Y` be a covering map, and let `X' ⟶ E` be its base change to `X`. Then `E` is obtained
from `X'` by attaching `n`-cells, namely the lifts of the cells of `Y`.

The lifts are given as a family `L k`, where `L k` lifts the cell `idx k`. That every lift of every
cell occurs exactly once is asked at a single point `z` of the disk: every point of `E` over
`c.cell i z` is `L k z` for exactly one lift `L k` of the `i`-th cell. -/
def ofIsCoveringMap : AttachCells.{u} (RelativeCWComplex.basicCell n) f' :=
  have h (k : κ) : (diskBoundaryInclusion n ≫ L k) ≫ p =
      (c.cofan₁.inj (idx k) ≫ c.g₁) ≫ f := by
    rw [Category.assoc, hL, Category.assoc, c.inj_g₁_comp]
  have hφ (k : κ) := sq.lift_fst _ _ (h k)
  have := c.isIso_cellAttachmentLift hφ sq hp hL (c.existsUnique_lift_eq hp hL hz)
  (TauCeti.cellAttachmentAttachCells fun k ↦ sq.lift _ _ (h k)).ofArrowIso <|
    Arrow.isoMk (Iso.refl _) (asIso (TauCeti.cellAttachmentLift _ f' L hφ))
      ((Category.id_comp _).trans (TauCeti.cellAttachmentIncl_lift _ f' L hφ).symm)

/-- The cells of `ofIsCoveringMap` are indexed by the given family of lifts. -/
def ofIsCoveringMapEquiv : (c.ofIsCoveringMap idx L sq hp z hL hz).ι ≃ κ :=
  Equiv.refl κ

/-- The cells of `ofIsCoveringMap` are the given lifts. -/
@[simp]
lemma ofIsCoveringMap_cell (k : κ) :
    (c.ofIsCoveringMap idx L sq hp z hL hz).cell
      ((c.ofIsCoveringMapEquiv idx L sq hp z hL hz).symm k) = L k := by
  -- By definition, `ofArrowIso` composes the cells of `cellAttachmentAttachCells` with the right
  -- component of the isomorphism, which is the map induced by the lifts.
  refine (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (TauCeti.cellAttachmentAttachCells_cell _ k)).trans ?_
  exact TauCeti.cellAttachmentCell_lift ..

end OfIsCoveringMap

end HomotopicalAlgebra.AttachCells
