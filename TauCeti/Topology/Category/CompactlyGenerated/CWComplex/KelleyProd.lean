/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.Topology.Category.CompactlyGenerated.CWComplex
public import TauCeti.Topology.CWComplex.Classical.Map

/-!
# Subcomplexes, maps and locally compact factors of the Kelley product

For CW complexes `C` in a Hausdorff space `X` and `D` in a Hausdorff space `Y`, the product
`C ×ˢ D` in the compactly generated product `k(X × Y)` is a CW complex, the Kelley product
`TauCeti.kelleyProd C D` with the product cells (`TauCeti.cwComplexKelleyProd`). This file supplies
three facts about it.

* **Subcomplexes.** For subcomplexes `A` of `C` and `B` of `D`, the product `A ×ˢ B` is a
  subcomplex of the Kelley product (`Topology.RelCWComplex.Subcomplex.kelleyProd`), whose cells are
  the product cells of a cell of `A` and a cell of `B`. For the skeleta this is the product-cell
  filtration: `skeleton C p ×ˢ skeleton D q` is a subcomplex of the `(p + q)`-skeleton of the
  Kelley product (`Topology.RelCWComplex.Subcomplex.kelleyProd_skeleton_le_skeleton`), and these
  subcomplexes with `p + q ≤ m` make up the `m`-skeleton
  (`TauCeti.skeleton_cwComplexKelleyProd`).
* **Locally compact factors.** When `C` or `D` is locally compact, `C ×ˢ D` has the same topology
  in `k(X × Y)` as in `X × Y` (`TauCeti.kelleyProdHomeomorphProd`): a subset of `C ×ˢ D` closed for
  the compactly generated topology is closed in `X × Y`
  (`TauCeti.isClosed_of_subset_prod_of_isClosed_compactlyGenerated`). The product topology is
  then itself the weak topology of the product cells
  (`TauCeti.cwComplexProdOfLocallyCompactSpace`), and the trace of the set on a closed product cell
  is the image of a compact subset of a closed ball under the characteristic map. The case of a
  locally compact first factor is reduced to that of a locally compact second factor by the swap
  `X × Y → Y × X`, which is continuous for the compactly generated topologies.
* **Products of maps.** Continuous maps `f : C → C'` and `g : D → D'` give a continuous map
  `(x, y) ↦ (f x, g y)` of Kelley products (`ContinuousMap.kelleyProdMap`), and it is cellular when
  `f` and `g` are (`TauCeti.IsCellular.kelleyProdMap`).

## Main declarations

* `Topology.RelCWComplex.Subcomplex.kelleyProd`: the Kelley product of two subcomplexes, with its
  carrier `Topology.RelCWComplex.Subcomplex.coe_kelleyProd` and cells
  `Topology.RelCWComplex.Subcomplex.kelleyProd_I`.
* `Topology.RelCWComplex.Subcomplex.kelleyProd_skeleton_le_skeleton`: the product of a
  `p`-skeleton and a `q`-skeleton lies in the `(p + q)`-skeleton.
* `TauCeti.isClosed_of_subset_prod_of_isClosed_compactlyGenerated` and
  `TauCeti.kelleyProdHomeomorphProd`: the Kelley product with a locally compact factor is the
  ordinary product.
* `ContinuousMap.kelleyProdMap`: the product of two maps of CW complexes, on Kelley products.
* `TauCeti.IsCellular.kelleyProdMap`: the product of cellular maps is cellular.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Appendix,
  Theorem A.6.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

universe u uX uY

namespace Topology.RelCWComplex.Subcomplex

variable {X : Type uX} {Y : Type uY} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  [T2Space Y] {C : Set X} {D : Set Y} [CWComplex C] [CWComplex D]

/-- The closed cell of a cell of the Kelley product, read through `TauCeti.cellKelleyProdEquiv`. -/
private theorem closedCell_kelleyProd (n : ℕ) (c : cell (TauCeti.kelleyProd.{u} C D) n) :
    closedCell n c = TauCeti.kelleyProd.{u} (closedCell _ (TauCeti.cellKelleyProdEquiv.{u} n c).2.1)
      (closedCell _ (TauCeti.cellKelleyProdEquiv.{u} n c).2.2) := by
  have h := TauCeti.closedCell_cellKelleyProdEquiv_symm.{u} (TauCeti.cellKelleyProdEquiv.{u} n c)
  rwa [Equiv.symm_apply_apply] at h

/-- The open cell of a cell of the Kelley product, read through `TauCeti.cellKelleyProdEquiv`. -/
private theorem openCell_kelleyProd (n : ℕ) (c : cell (TauCeti.kelleyProd.{u} C D) n) :
    openCell n c = TauCeti.kelleyProd.{u} (openCell _ (TauCeti.cellKelleyProdEquiv.{u} n c).2.1)
      (openCell _ (TauCeti.cellKelleyProdEquiv.{u} n c).2.2) := by
  have h := TauCeti.openCell_cellKelleyProdEquiv_symm.{u} (TauCeti.cellKelleyProdEquiv.{u} n c)
  rwa [Equiv.symm_apply_apply] at h

/-- **The Kelley product of two subcomplexes.** For subcomplexes `A` of `C` and `B` of `D`, the
product `A ×ˢ B` is a subcomplex of the Kelley product `C ×ˢ D` in `k(X × Y)`
(`TauCeti.cwComplexKelleyProd`), whose `n`-cells are the product cells of a `p`-cell of `A` and a
`q`-cell of `B` with `p + q = n`. -/
def kelleyProd (A : Subcomplex C) (B : Subcomplex D) :
    Subcomplex (TauCeti.kelleyProd.{u} C D) :=
  CWComplex.Subcomplex.mk' _ (TauCeti.kelleyProd.{u} (A : Set X) (B : Set Y))
    (fun n ↦ {c | (TauCeti.cellKelleyProdEquiv.{u} n c).2.1 ∈ A.I _ ∧
      (TauCeti.cellKelleyProdEquiv.{u} n c).2.2 ∈ B.I _})
    (fun n c p hp ↦ by
      rw [closedCell_kelleyProd, TauCeti.mem_kelleyProd] at hp
      exact TauCeti.mem_kelleyProd.2
        ⟨CWComplex.Subcomplex.closedCell_subset_of_mem A c.property.1 hp.1,
          CWComplex.Subcomplex.closedCell_subset_of_mem B c.property.2 hp.2⟩)
    (by
      ext p
      simp only [mem_iUnion, openCell_kelleyProd, TauCeti.mem_kelleyProd, Subtype.exists,
        mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨n, c, ⟨h₁, h₂⟩, hp₁, hp₂⟩
        exact ⟨CWComplex.Subcomplex.openCell_subset_of_mem A h₁ hp₁,
          CWComplex.Subcomplex.openCell_subset_of_mem B h₂ hp₂⟩
      · rintro ⟨hp₁, hp₂⟩
        rw [← CWComplex.Subcomplex.union (E := A), mem_iUnion₂] at hp₁
        rw [← CWComplex.Subcomplex.union (E := B), mem_iUnion₂] at hp₂
        obtain ⟨n₁, j₁, hp₁⟩ := hp₁
        obtain ⟨n₂, j₂, hp₂⟩ := hp₂
        refine ⟨n₁ + n₂, (TauCeti.cellKelleyProdEquiv.{u} _).symm
          ⟨⟨(n₁, n₂), Finset.mem_antidiagonal.2 rfl⟩, j₁.val, j₂.val⟩, ?_⟩
        generalize hx : TauCeti.cellKelleyProdEquiv.{u} (C := C) (D := D) (n₁ + n₂)
          ((TauCeti.cellKelleyProdEquiv.{u} _).symm
            ⟨⟨(n₁, n₂), Finset.mem_antidiagonal.2 rfl⟩, j₁.val, j₂.val⟩) = x
        rw [Equiv.apply_symm_apply] at hx
        subst hx
        exact ⟨⟨j₁.property, j₂.property⟩, hp₁, hp₂⟩)

/-- The carrier of the Kelley product of two subcomplexes is the product of their carriers. -/
@[simp]
theorem coe_kelleyProd (A : Subcomplex C) (B : Subcomplex D) :
    (A.kelleyProd.{u} B : Set (TopCat.toCompactlyGenerated.{u, max uX uY}.obj
      (TopCat.of (X × Y)))) = TauCeti.kelleyProd.{u} (A : Set X) (B : Set Y) :=
  (rfl)

/-- A point lies in the Kelley product of two subcomplexes iff its coordinates lie in them. -/
@[simp]
theorem mem_kelleyProd (A : Subcomplex C) (B : Subcomplex D)
    {p : TopCat.toCompactlyGenerated.{u, max uX uY}.obj (TopCat.of (X × Y))} :
    p ∈ A.kelleyProd.{u} B ↔ p.1 ∈ A ∧ p.2 ∈ B :=
  TauCeti.mem_kelleyProd

/-- The cells of the Kelley product of two subcomplexes are the product cells of a cell of each. -/
@[simp]
theorem kelleyProd_I (A : Subcomplex C) (B : Subcomplex D) (n : ℕ) :
    (A.kelleyProd.{u} B).I n = {c | (TauCeti.cellKelleyProdEquiv.{u} n c).2.1 ∈ A.I _ ∧
      (TauCeti.cellKelleyProdEquiv.{u} n c).2.2 ∈ B.I _} :=
  (rfl)

/-- The Kelley product of subcomplexes is monotone in both factors. -/
theorem kelleyProd_mono {A A' : Subcomplex C} {B B' : Subcomplex D} (hA : A ≤ A')
    (hB : B ≤ B') : A.kelleyProd.{u} B ≤ A'.kelleyProd.{u} B' := fun _ hp ↦
  (mem_kelleyProd A' B').2 ⟨hA ((mem_kelleyProd A B).1 hp).1, hB ((mem_kelleyProd A B).1 hp).2⟩

/-- **The product-cell filtration.** The Kelley product of the `p`-skeleton of `C` and the
`q`-skeleton of `D` lies in the `(p + q)`-skeleton of the Kelley product, and the `m`-skeleton of
the Kelley product is the union of these subcomplexes with `p + q ≤ m`
(`TauCeti.skeleton_cwComplexKelleyProd`). -/
theorem kelleyProd_skeleton_le_skeleton (p q : ℕ) :
    (skeleton C p).kelleyProd.{u} (skeleton D q) ≤
      skeleton (TauCeti.kelleyProd.{u} C D) ((p + q : ℕ) : ℕ∞) := by
  intro z hz
  -- Membership in a subcomplex is membership in its carrier, which the skeleton lemma describes.
  change z ∈ (skeleton (TauCeti.kelleyProd.{u} C D) ((p + q : ℕ) : ℕ∞) : Set _)
  rw [TauCeti.skeleton_cwComplexKelleyProd]
  exact mem_iUnion₂.2 ⟨p, q, mem_iUnion.2 ⟨le_rfl, hz⟩⟩

end Topology.RelCWComplex.Subcomplex

namespace TauCeti

variable {X : Type uX} {Y : Type uY} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  [T2Space Y] {C : Set X} {D : Set Y} [CWComplex C] [CWComplex D]

section Right

variable [LocallyCompactSpace D]

attribute [local instance] cwComplexProdOfLocallyCompactSpace

/-- `TauCeti.isClosed_of_subset_prod_of_isClosed_compactlyGenerated` for a locally compact second
factor, where the product topology on `C ×ˢ D` is the weak topology of the product cells. -/
private theorem isClosed_of_subset_prod_of_isClosed_compactlyGenerated_right
    {S : Set (X × Y)} (hSC : S ⊆ C ×ˢ D)
    (hS : IsClosed[TopologicalSpace.compactlyGenerated.{u} (X × Y)] S) : IsClosed S := by
  refine (CWComplex.closed (C ×ˢ D) S hSC).2 fun n c ↦ ?_
  set x := cellProdEquivOfLocallyCompactSpace (C := C) (D := D) n c
  set c' := (cellKelleyProdEquiv.{u} (C := C) (D := D) n).symm x
  have h₁ : closedCell n c = closedCell _ x.2.1 ×ˢ closedCell _ x.2.2 := by
    have h := closedCell_cellProdEquivOfLocallyCompactSpace_symm (C := C) (D := D) x
    rwa [Equiv.symm_apply_apply] at h
  have h₂ := closedCell_cellKelleyProdEquiv_symm.{u} (C := C) (D := D) x
  -- The trace of `S` on the closed cell is the image of a compact subset of the closed ball.
  have hK : IsCompact (closedBall (0 : Fin n → ℝ) 1 ∩ map n c' ⁻¹' S) :=
    (isCompact_closedBall 0 1).of_isClosed_subset
      ((continuousOn n c').preimage_isClosed_of_isClosed isClosed_closedBall hS) inter_subset_left
  -- The closed cell of `c` in `X × Y` is the closed cell of `c'` in `k(X × Y)`.
  have hc' (p : X × Y) :
      p ∈ closedCell n c ↔ ∃ y ∈ closedBall (0 : Fin n → ℝ) 1, map n c' y = p := by
    rw [h₁, mem_prod]
    exact (mem_kelleyProd.{u} (C := closedCell _ x.2.1) (D := closedCell _ x.2.2)
      (p := p)).symm.trans ((Set.ext_iff.1 h₂ p).symm.trans Iff.rfl)
  have he : S ∩ closedCell n c =
      map n c' '' (closedBall (0 : Fin n → ℝ) 1 ∩ map n c' ⁻¹' S) := by
    ext p
    refine (and_congr_right fun _ ↦ hc' p).trans ⟨?_, ?_⟩
    · rintro ⟨hp, y, hy, rfl⟩
      exact ⟨y, ⟨hy, hp⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyS⟩, rfl⟩
      exact ⟨hyS, y, hy, rfl⟩
  rw [he]
  exact (hK.image_of_continuousOn ((continuousOn n c').mono_rng
    (TopologicalSpace.compactlyGenerated_le.{u} (X × Y)) |>.mono inter_subset_left)).isClosed

end Right

omit [T2Space X] [T2Space Y] in
/-- The swap `Y × X → X × Y` is continuous for the compactly generated topologies. -/
private theorem continuous_swap_compactlyGenerated :
    Continuous[TopologicalSpace.compactlyGenerated.{u} (Y × X),
      TopologicalSpace.compactlyGenerated.{u} (X × Y)] Prod.swap :=
  continuous_from_compactlyGenerated (t := TopologicalSpace.compactlyGenerated.{u} (X × Y)) _
    fun _ g ↦
    TopologicalSpace.continuous_to_compactlyGenerated_of_uCompactlyGeneratedSpace.{u}
      (continuous_swap.comp g.continuous)

/-- **Closed sets of the Kelley product with a locally compact factor.** When `C` or `D` is locally
compact, a subset of `C ×ˢ D` that is closed for the compactly generated topology of `X × Y` is
closed in `X × Y`. -/
theorem isClosed_of_subset_prod_of_isClosed_compactlyGenerated
    (h : LocallyCompactSpace C ∨ LocallyCompactSpace D) {S : Set (X × Y)} (hSC : S ⊆ C ×ˢ D)
    (hS : IsClosed[TopologicalSpace.compactlyGenerated.{u} (X × Y)] S) : IsClosed S := by
  rcases h with hC | hD
  · -- Swap the factors, so that the locally compact one comes second.
    have hT := isClosed_of_subset_prod_of_isClosed_compactlyGenerated_right.{u} (C := D) (D := C)
      (S := Prod.swap ⁻¹' S) (fun p hp ↦ ⟨(hSC hp).2, (hSC hp).1⟩)
      (@IsClosed.preimage _ _ (TopologicalSpace.compactlyGenerated.{u} (Y × X))
        (TopologicalSpace.compactlyGenerated.{u} (X × Y)) _ continuous_swap_compactlyGenerated _ hS)
    simpa [preimage_preimage] using hT.preimage continuous_swap
  · exact isClosed_of_subset_prod_of_isClosed_compactlyGenerated_right hSC hS

/-- **The Kelley product of a CW complex with a locally compact one is their product.** When `C` or
`D` is locally compact, the identity of `X × Y` restricts to a homeomorphism from `C ×ˢ D` in the
compactly generated product `k(X × Y)` (`TauCeti.kelleyProd C D`) onto `C ×ˢ D` in `X × Y`. -/
def kelleyProdHomeomorphProd (h : LocallyCompactSpace C ∨ LocallyCompactSpace D) :
    kelleyProd.{u} C D ≃ₜ (C ×ˢ D : Set (X × Y)) where
  toFun p := ⟨p.val, mem_kelleyProd.1 p.property⟩
  invFun p := ⟨p.val, mem_kelleyProd.2 p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    -- The topology of `k(X × Y)` is finer than the product topology.
    have h : Continuous[_, TopologicalSpace.compactlyGenerated.{u} (X × Y)]
        fun p : kelleyProd.{u} C D ↦ (p.val : X × Y) :=
      continuous_induced_dom
    exact (continuous_le_rng (TopologicalSpace.compactlyGenerated_le.{u} (X × Y)) h).subtype_mk _
  continuous_invFun := by
    refine continuous_iff_isClosed.2 fun F hF ↦ ?_
    obtain ⟨F', hF', rfl⟩ := isClosed_induced_iff.1 hF
    refine isClosed_induced_iff.2 ⟨_, isClosed_of_subset_prod_of_isClosed_compactlyGenerated.{u} h
      (S := F' ∩ kelleyProd.{u} C D) (fun p hp ↦ mem_kelleyProd.1 hp.2)
      (hF'.inter (RelCWComplex.isClosed (C := kelleyProd.{u} C D))), ?_⟩
    ext p
    exact ⟨fun hp ↦ hp.1, fun hp ↦ ⟨hp, mem_kelleyProd.2 p.property⟩⟩

/-- The homeomorphism `TauCeti.kelleyProdHomeomorphProd` is the identity on points. -/
@[simp]
theorem coe_kelleyProdHomeomorphProd_apply (h : LocallyCompactSpace C ∨ LocallyCompactSpace D)
    (p : kelleyProd.{u} C D) :
    (kelleyProdHomeomorphProd h p : X × Y) = p.val :=
  (rfl)

/-- The inverse of `TauCeti.kelleyProdHomeomorphProd` is the identity on points. -/
@[simp]
theorem kelleyProdHomeomorphProd_symm_apply (h : LocallyCompactSpace C ∨ LocallyCompactSpace D)
    (p : (C ×ˢ D : Set (X × Y))) :
    (kelleyProdHomeomorphProd.{u} h).symm p = ⟨p.val, mem_kelleyProd.2 p.property⟩ :=
  (rfl)

end TauCeti

/-! ### Products of maps -/

namespace ContinuousMap

variable {X X' : Type uX} {Y Y' : Type uY} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y'] [T2Space X] [T2Space Y]
  {C : Set X} {D : Set Y} {C' : Set X'} {D' : Set Y'} [CWComplex C] [CWComplex D]

/-- **The product of two maps of CW complexes, on the Kelley products.** Continuous maps
`f : C → C'` and `g : D → D'` give the map `(x, y) ↦ (f x, g y)` from `C ×ˢ D` in `k(X × Y)` to
`C' ×ˢ D'` in `k(X' × Y')`. -/
def kelleyProdMap (f : C(C, C')) (g : C(D, D')) :
    C(TauCeti.kelleyProd.{u} C D, TauCeti.kelleyProd.{u} C' D') where
  toFun p := ⟨((f ⟨p.val.1, (TauCeti.mem_kelleyProd.1 p.property).1⟩ : X'),
      (g ⟨p.val.2, (TauCeti.mem_kelleyProd.1 p.property).2⟩ : Y')),
    TauCeti.mem_kelleyProd.2 ⟨(f _).property, (g _).property⟩⟩
  continuous_toFun := by
    -- `C ×ˢ D` is a CW complex in `k(X × Y)`, hence compactly generated, and from a compact
    -- Hausdorff space a map into `k(X' × Y')` is continuous when it is so into `X' × Y'`.
    refine continuous_from_uCompactlyGeneratedSpace.{u} _ fun S s ↦ ?_
    -- The coordinates of a compact family of points of `C ×ˢ D` are continuous.
    have hv : Continuous[_, TopologicalSpace.compactlyGenerated.{u} (X × Y)]
        fun p : TauCeti.kelleyProd.{u} C D ↦ (p.val : X × Y) :=
      continuous_induced_dom
    have hs := (continuous_le_rng (TopologicalSpace.compactlyGenerated_le.{u} (X × Y)) hv).comp
      s.continuous
    have h : Continuous fun t ↦
        ((f ⟨(s t).val.1, (TauCeti.mem_kelleyProd.1 (s t).property).1⟩ : X'),
          (g ⟨(s t).val.2, (TauCeti.mem_kelleyProd.1 (s t).property).2⟩ : Y')) :=
      (continuous_subtypeVal.comp (f.continuous.comp ((continuous_fst.comp hs).subtype_mk
        fun t ↦ (TauCeti.mem_kelleyProd.1 (s t).property).1))).prodMk
      (continuous_subtypeVal.comp (g.continuous.comp ((continuous_snd.comp hs).subtype_mk
        fun t ↦ (TauCeti.mem_kelleyProd.1 (s t).property).2)))
    have h' : Continuous[_, TopologicalSpace.compactlyGenerated.{u} (X' × Y')] fun t ↦
        ((f ⟨(s t).val.1, (TauCeti.mem_kelleyProd.1 (s t).property).1⟩ : X'),
          (g ⟨(s t).val.2, (TauCeti.mem_kelleyProd.1 (s t).property).2⟩ : Y')) :=
      TopologicalSpace.continuous_to_compactlyGenerated_of_uCompactlyGeneratedSpace.{u} h
    exact continuous_induced_rng.2 h'

/-- The product of two maps of CW complexes on the Kelley products is `(x, y) ↦ (f x, g y)`. -/
@[simp]
theorem coe_kelleyProdMap_apply (f : C(C, C')) (g : C(D, D')) (p : TauCeti.kelleyProd.{u} C D) :
    (f.kelleyProdMap g p).val =
      ((f ⟨p.val.1, (TauCeti.mem_kelleyProd.1 p.property).1⟩ : X'),
        (g ⟨p.val.2, (TauCeti.mem_kelleyProd.1 p.property).2⟩ : Y')) :=
  (rfl)

/-- The product of the identity maps is the identity of the Kelley product. -/
@[simp]
theorem kelleyProdMap_id :
    (ContinuousMap.id C).kelleyProdMap.{u} (ContinuousMap.id D) = ContinuousMap.id _ :=
  (rfl)

/-- The product of composites is the composite of the products. -/
theorem kelleyProdMap_comp {X'' : Type uX} {Y'' : Type uY} [TopologicalSpace X'']
    [TopologicalSpace Y''] [T2Space X'] [T2Space Y'] {C'' : Set X''} {D'' : Set Y''}
    [CWComplex C'] [CWComplex D'] (f : C(C, C')) (g : C(D, D')) (f' : C(C', C''))
    (g' : C(D', D'')) :
    (f'.comp f).kelleyProdMap.{u} (g'.comp g) =
      (f'.kelleyProdMap.{u} g').comp (f.kelleyProdMap.{u} g) :=
  (rfl)

end ContinuousMap

namespace TauCeti

variable {X X' : Type uX} {Y Y' : Type uY} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y'] [T2Space X] [T2Space Y] [T2Space X'] [T2Space Y']
  {C : Set X} {D : Set Y} {C' : Set X'} {D' : Set Y'} [CWComplex C] [CWComplex D]
  [CWComplex C'] [CWComplex D']

/-- A cellular map sends the `p`-skeleton into the `p`-skeleton. -/
private theorem mem_skeleton_of_isCellular {f : TopCat.of C ⟶ TopCat.of C'}
    (hf : IsCellular C C' f) (p : ℕ) {x : C} (hx : x.val ∈ skeleton C p) :
    (f x).val ∈ skeleton C' p := by
  simpa [skeleton] using hf (p + 1) (x := x) (by simpa [skeleton] using hx)

/-- **The product of cellular maps is cellular on the Kelley products.** If `f : C → C'` and
`g : D → D'` are cellular, so is `(x, y) ↦ (f x, g y)` from `C ×ˢ D` in `k(X × Y)` to `C' ×ˢ D'` in
`k(X' × Y')` (`ContinuousMap.kelleyProdMap`). -/
theorem IsCellular.kelleyProdMap {f : TopCat.of C ⟶ TopCat.of C'}
    {g : TopCat.of D ⟶ TopCat.of D'} (hf : IsCellular C C' f) (hg : IsCellular D D' g) :
    IsCellular (kelleyProd.{u} C D) (kelleyProd.{u} C' D')
      (TopCat.ofHom (f.hom.kelleyProdMap.{u} g.hom)) := by
  -- It sends `skeleton C p ×ˢ skeleton D q` into `skeleton C' p ×ˢ skeleton D' q`, and these
  -- products make up the skeleta of the Kelley products. Membership in a skeleton is membership in
  -- its carrier, the set that `TauCeti.skeletonLT_cwComplexKelleyProd` describes.
  intro n z hz
  have hz' : (z.val : TopCat.toCompactlyGenerated.{u, max uX uY}.obj (TopCat.of (X × Y))) ∈
      (skeletonLT (kelleyProd.{u} C D) n : Set _) := hz
  rw [skeletonLT_cwComplexKelleyProd] at hz'
  simp only [mem_iUnion] at hz'
  obtain ⟨p, q, hpq, hz'⟩ := hz'
  have hz'' := mem_kelleyProd.1 hz'
  change ((f.hom.kelleyProdMap.{u} g.hom z).val :
      TopCat.toCompactlyGenerated.{u, max uX uY}.obj (TopCat.of (X' × Y'))) ∈
    (skeletonLT (kelleyProd.{u} C' D') n : Set _)
  rw [skeletonLT_cwComplexKelleyProd]
  exact mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨hpq, mem_kelleyProd.2
    ⟨mem_skeleton_of_isCellular hf p hz''.1, mem_skeleton_of_isCellular hg q hz''.2⟩⟩⟩⟩

end TauCeti
