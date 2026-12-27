/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.Topology.Category.CompactlyGenerated.CWComplex
public import TauCeti.Topology.CWComplex.Classical.Map
public import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Subcomplexes, maps and locally compact factors of the Kelley product

For CW complexes `C` in a Hausdorff space `X` and `D` in a Hausdorff space `Y`, the product
`C ×ˢ D` in the compactly generated product `k(X × Y)` is a CW complex, the Kelley product
`TauCeti.kelleyProd C D` with the product cells (`TauCeti.cwComplexKelleyProd`). This file supplies
three facts about it.

* **Subcomplexes.** For subcomplexes `A` of `C` and `B` of `D`, the product `A ×ˢ B` is a
  subcomplex of the Kelley product (`Topology.RelCWComplex.Subcomplex.kelleyProd`), whose cells are
  the product cells of a cell of `A` and a cell of `B`. For the skeleta this is the product-cell
  filtration: the `m`-skeleton of the Kelley product is the least subcomplex containing the
  subcomplexes `skeleton C p ×ˢ skeleton D q` with `p + q ≤ m`
  (`Topology.RelCWComplex.Subcomplex.isLUB_kelleyProd_skeleton`), so in particular
  `skeleton C p ×ˢ skeleton D q` is a subcomplex of the `(p + q)`-skeleton
  (`Topology.RelCWComplex.Subcomplex.kelleyProd_skeleton_le_skeleton`).
* **Locally compact factors.** When `C` or `D` is locally compact, `C ×ˢ D` has the same topology
  in `k(X × Y)` as in `X × Y` (`TauCeti.kelleyProdHomeomorphProd`): CW complexes are compactly
  generated, hence so is their product with the product topology when one factor is locally
  compact. Consequently a subset of `C ×ˢ D` closed for the compactly generated topology is closed
  in `X × Y` (`TauCeti.isClosed_of_subset_prod_of_isClosed_compactlyGenerated`).
* **Products of maps.** Continuous maps `f : C → C'` and `g : D → D'` give a continuous map
  `(x, y) ↦ (f x, g y)` of Kelley products (`ContinuousMap.kelleyProdMap`), and it is cellular when
  `f` and `g` are (`TauCeti.IsCellular.kelleyProdMap`).

## Main declarations

* `Topology.RelCWComplex.Subcomplex.kelleyProd`: the Kelley product of two subcomplexes, with its
  carrier `Topology.RelCWComplex.Subcomplex.coe_kelleyProd`, cells
  `Topology.RelCWComplex.Subcomplex.kelleyProd_I`, and its compatibility with `⊓` and `⊤`
  (`Topology.RelCWComplex.Subcomplex.kelleyProd_inf_kelleyProd`,
  `Topology.RelCWComplex.Subcomplex.top_kelleyProd_top`).
* `Topology.RelCWComplex.Subcomplex.isLUB_kelleyProd_skeleton`: the `m`-skeleton of the Kelley
  product is the join of the products of a `p`-skeleton and a `q`-skeleton with `p + q ≤ m`.
* `Topology.RelCWComplex.Subcomplex.kelleyProd_skeleton_le_skeleton`: the product of a
  `p`-skeleton and a `q`-skeleton lies in the `(p + q)`-skeleton.
* `TauCeti.kelleyProdHomeomorphProd` and
  `TauCeti.isClosed_of_subset_prod_of_isClosed_compactlyGenerated`: the Kelley product with a
  locally compact factor is the ordinary product.
* `ContinuousMap.kelleyProdMap`: the product of two maps of CW complexes, on Kelley products.
* `TauCeti.IsCellular.kelleyProdMap`: the product of cellular maps is cellular.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Appendix,
  Theorem A.6.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

universe u uX uY uX' uY' uX'' uY''

namespace Topology.RelCWComplex.Subcomplex

variable {X : Type uX} {Y : Type uY} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  [T2Space Y] {C : Set X} {D : Set Y} [CWComplex C] [CWComplex D]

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
      rw [TauCeti.closedCell_kelleyProd, TauCeti.mem_kelleyProd] at hp
      exact TauCeti.mem_kelleyProd.2
        ⟨CWComplex.Subcomplex.closedCell_subset_of_mem A c.property.1 hp.1,
          CWComplex.Subcomplex.closedCell_subset_of_mem B c.property.2 hp.2⟩)
    (by
      ext p
      simp only [mem_iUnion, TauCeti.openCell_kelleyProd, TauCeti.mem_kelleyProd, Subtype.exists,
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
        rw [Equiv.apply_symm_apply]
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
@[gcongr]
theorem kelleyProd_mono {A A' : Subcomplex C} {B B' : Subcomplex D} (hA : A ≤ A')
    (hB : B ≤ B') : A.kelleyProd.{u} B ≤ A'.kelleyProd.{u} B' := fun _ hp ↦
  (mem_kelleyProd A' B').2 ⟨hA ((mem_kelleyProd A B).1 hp).1, hB ((mem_kelleyProd A B).1 hp).2⟩

/-- The intersection of two Kelley products of subcomplexes is the Kelley product of the
intersections. -/
@[simp]
theorem kelleyProd_inf_kelleyProd (A A' : Subcomplex C) (B B' : Subcomplex D) :
    A.kelleyProd.{u} B ⊓ A'.kelleyProd.{u} B' = (A ⊓ A').kelleyProd.{u} (B ⊓ B') :=
  SetLike.ext fun _ ↦ by simp only [mem_inf, mem_kelleyProd, and_and_and_comm]

/-- The Kelley product of the whole complexes `C` and `D` is the whole Kelley product. -/
@[simp]
theorem top_kelleyProd_top :
    (⊤ : Subcomplex C).kelleyProd.{u} (⊤ : Subcomplex D) = ⊤ :=
  SetLike.ext fun _ ↦ by simp only [mem_kelleyProd, mem_top, TauCeti.mem_kelleyProd]

/-- **The product-cell filtration.** The `m`-skeleton of the Kelley product is the least subcomplex
containing the Kelley products of the `p`-skeleton of `C` and the `q`-skeleton of `D` with
`p + q ≤ m`. -/
theorem isLUB_kelleyProd_skeleton (m : ℕ∞) :
    IsLUB {E | ∃ p q : ℕ, ((p + q : ℕ) : ℕ∞) ≤ m ∧
        (skeleton C p).kelleyProd.{u} (skeleton D q) = E}
      (skeleton (TauCeti.kelleyProd.{u} C D) m) := by
  -- Both halves read the carrier of the skeleton off `TauCeti.skeleton_cwComplexKelleyProd`.
  refine ⟨?_, fun E hE z hz ↦ ?_⟩
  · rintro _ ⟨p, q, hpq, rfl⟩ z hz
    rw [← SetLike.mem_coe, TauCeti.skeleton_cwComplexKelleyProd]
    exact mem_iUnion₂.2 ⟨p, q, mem_iUnion.2 ⟨hpq, hz⟩⟩
  · rw [← SetLike.mem_coe, TauCeti.skeleton_cwComplexKelleyProd] at hz
    obtain ⟨p, q, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨hpq, hz⟩ := mem_iUnion.1 hz
    exact hE ⟨p, q, hpq, rfl⟩ hz

/-- The Kelley product of the `p`-skeleton of `C` and the `q`-skeleton of `D` lies in the
`(p + q)`-skeleton of the Kelley product. -/
theorem kelleyProd_skeleton_le_skeleton (p q : ℕ) :
    (skeleton C p).kelleyProd.{u} (skeleton D q) ≤
      skeleton (TauCeti.kelleyProd.{u} C D) ((p + q : ℕ) : ℕ∞) :=
  (isLUB_kelleyProd_skeleton _).1 ⟨p, q, le_rfl, rfl⟩

end Topology.RelCWComplex.Subcomplex

namespace TauCeti

variable {X : Type uX} {Y : Type uY} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  [T2Space Y] {C : Set X} {D : Set Y} [CWComplex C] [CWComplex D]

/-- **The Kelley product of a CW complex with a locally compact one is their product.** When `C` or
`D` is locally compact, the identity of `X × Y` restricts to a homeomorphism from `C ×ˢ D` in the
compactly generated product `k(X × Y)` (`TauCeti.kelleyProd C D`) onto `C ×ˢ D` in `X × Y`. -/
def kelleyProdHomeomorphProd (h : LocallyCompactSpace C ∨ LocallyCompactSpace D) :
    kelleyProd.{u} C D ≃ₜ (C ×ˢ D : Set (X × Y)) where
  toFun p := ⟨p.val, mem_kelleyProd.1 p.property⟩
  invFun p := ⟨p.val, mem_kelleyProd.2 p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal_kelleyProd.{u}.subtype_mk _
  continuous_invFun := by
    -- CW complexes are compactly generated, so with a locally compact factor the product `C × D`
    -- is too, and so is `C ×ˢ D`, which is homeomorphic to it.
    have : UCompactlyGeneratedSpace.{u} (C × D) := by
      rcases h with h | h <;> infer_instance
    have := uCompactlyGeneratedSpace_of_coinduced (Homeomorph.Set.prod C D).symm.continuous
      (Homeomorph.Set.prod C D).symm.coinduced_eq.symm
    -- From a compactly generated space, a map continuous into `X × Y` is continuous into
    -- `k(X × Y)`, whose carrier is `X × Y` with the topology `compactlyGenerated (X × Y)`.
    exact continuous_induced_rng.2
      (TopologicalSpace.continuous_to_compactlyGenerated_of_uCompactlyGeneratedSpace.{u}
        (Y := X × Y) continuous_subtypeVal)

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

/-- **Closed sets of the Kelley product with a locally compact factor.** When `C` or `D` is locally
compact, a subset of `C ×ˢ D` that is closed for the compactly generated topology of `X × Y` is
closed in `X × Y`. -/
theorem isClosed_of_subset_prod_of_isClosed_compactlyGenerated
    (h : LocallyCompactSpace C ∨ LocallyCompactSpace D) {S : Set (X × Y)} (hSC : S ⊆ C ×ˢ D)
    (hS : IsClosed[TopologicalSpace.compactlyGenerated.{u} (X × Y)] S) : IsClosed S := by
  -- `S` is closed in `C ×ˢ D` for the topology of `k(X × Y)`, hence, through
  -- `TauCeti.kelleyProdHomeomorphProd`, whose inverse is the identity on points, for the product
  -- topology; and `C ×ˢ D` is closed in `X × Y`.
  have hk : IsClosed ((Subtype.val : kelleyProd.{u} C D → _) ⁻¹' S) :=
    isClosed_induced_iff.2 ⟨S, hS, rfl⟩
  have hS' : IsClosed (((↑) : (C ×ˢ D : Set (X × Y)) → X × Y) ⁻¹' S) :=
    hk.preimage (kelleyProdHomeomorphProd.{u} h).symm.continuous
  have hCD := ((RelCWComplex.isClosed (C := C)).prod
    (RelCWComplex.isClosed (C := D))).isClosedEmbedding_subtypeVal.isClosedMap _ hS'
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hSC] at hCD

end TauCeti

/-! ### Products of maps -/

namespace ContinuousMap

variable {X : Type uX} {Y : Type uY} {X' : Type uX'} {Y' : Type uY'} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y'] [T2Space X] [T2Space Y]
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
    -- Into `X' × Y'`, the map is continuous, as the inclusion of `C ×ˢ D` into `X × Y` is.
    have hv := TauCeti.continuous_subtypeVal_kelleyProd.{u} (C := C) (D := D)
    have h : Continuous fun p : TauCeti.kelleyProd.{u} C D ↦
        ((f ⟨p.val.1, (TauCeti.mem_kelleyProd.1 p.property).1⟩ : X'),
          (g ⟨p.val.2, (TauCeti.mem_kelleyProd.1 p.property).2⟩ : Y')) :=
      (continuous_subtypeVal.comp (f.continuous.comp ((continuous_fst.comp hv).subtype_mk
        fun p ↦ (TauCeti.mem_kelleyProd.1 p.property).1))).prodMk
      (continuous_subtypeVal.comp (g.continuous.comp ((continuous_snd.comp hv).subtype_mk
        fun p ↦ (TauCeti.mem_kelleyProd.1 p.property).2)))
    -- `C ×ˢ D` is a CW complex in `k(X × Y)`, hence compactly generated, and from such a space
    -- a map into `k(X' × Y')` is continuous when it is so into `X' × Y'`.
    exact continuous_induced_rng.2
      (TopologicalSpace.continuous_to_compactlyGenerated_of_uCompactlyGeneratedSpace.{u}
        (Y := X' × Y') h)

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
theorem kelleyProdMap_comp {X'' : Type uX''} {Y'' : Type uY''} [TopologicalSpace X'']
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

/-- **The product of cellular maps is cellular on the Kelley products.** If `f : C → C'` and
`g : D → D'` are cellular, so is `(x, y) ↦ (f x, g y)` from `C ×ˢ D` in `k(X × Y)` to `C' ×ˢ D'` in
`k(X' × Y')` (`ContinuousMap.kelleyProdMap`). -/
theorem IsCellular.kelleyProdMap {f : TopCat.of C ⟶ TopCat.of C'}
    {g : TopCat.of D ⟶ TopCat.of D'} (hf : IsCellular C C' f) (hg : IsCellular D D' g) :
    IsCellular (kelleyProd.{u} C D) (kelleyProd.{u} C' D')
      (TopCat.ofHom (f.hom.kelleyProdMap.{u} g.hom)) := by
  -- It sends `skeleton C p ×ˢ skeleton D q` into `skeleton C' p ×ˢ skeleton D' q`, and these
  -- products make up the skeleta of the Kelley products (`TauCeti.skeletonLT_cwComplexKelleyProd`).
  intro n z hz
  simp only [mem_ofPred_eq, ← SetLike.mem_coe, skeletonLT_cwComplexKelleyProd, mem_iUnion,
    mem_kelleyProd, TopCat.hom_ofHom, ContinuousMap.coe_kelleyProdMap_apply] at hz ⊢
  obtain ⟨p, q, hpq, hz₁, hz₂⟩ := hz
  exact ⟨p, q, hpq, hf.mapsTo_skeleton p hz₁, hg.mapsTo_skeleton q hz₂⟩

end TauCeti
