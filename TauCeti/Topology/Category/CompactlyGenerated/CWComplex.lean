/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
public import TauCeti.Topology.CWComplex.Classical.Map
public import TauCeti.Topology.CWComplex.Classical.Product
public import TauCeti.Topology.Category.CompactlyGenerated.Coreflection
import TauCeti.Topology.CWComplex.Classical.CompactSupport

/-!
# CW complexes and the `CompactlyGenerated` coreflection

Every Hausdorff CW complex is delta-generated (`TauCeti.instDeltaGeneratedSpaceCWComplex`), hence
`u`-compactly generated for every test universe `u`. Consequently, the counit `kX ⟶ X` of the
coreflection `CompactlyGenerated.adj : compactlyGeneratedToTop ⊣ TopCat.toCompactlyGenerated` is an
isomorphism in `TopCat` on every Hausdorff CW complex.

The product of two Hausdorff CW complexes `C ⊆ X` and `D ⊆ Y` is a CW complex in the compactly
generated product `k(X × Y)`, the carrier of their product in `CompactlyGenerated`, with the
product cells (Hatcher, Theorem A.6). Its cells and characteristic maps are those of the product of
finite complexes (`TauCeti.cwComplexProd`). Its open and closed cells are the products of those of
the factors, the frontier of the cell of `(e, e')` is `∂e × ē' ∪ ē × ∂e'`, and its `(< n)`-skeleton
is the union of the products `skeleton C p ×ˢ skeleton D q` with `p + q < n`. The ordinary product
topology on `C ×ˢ D` can be strictly coarser than the weak topology of the product cells when
neither factor is locally compact; the compactly generated topology is the weak topology. A subset
of `C ×ˢ D` meeting every closed product cell in a closed set is closed in `k(X × Y)`: the image of
a compact Hausdorff space in `X × Y` lies, over `C ×ˢ D`, in finitely many closed product cells,
since its projections meet only finitely many cells of `C` and of `D`
(`TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact`). The characteristic maps remain
continuous for the finer topology because closed balls are compact Hausdorff.

The diagonal `x ↦ (x, x)` of a compactly generated subset `C`, in particular of a Hausdorff CW
complex, is continuous as a map `C → k(C × C)` (`TauCeti.kelleyProdDiag`). It is in general not
cellular, but by the cellular approximation theorem (`TauCeti.exists_isCellular_homotopic`) it is
homotopic to a cellular map. A cellular map into the Kelley product sends the `(< n)`-skeleton of
its domain into the product-cell filtration `⋃_{p + q < n} skeleton C p ×ˢ skeleton D q`
(`TauCeti.IsCellular.mapsTo_iUnion_kelleyProd_skeletonLT`), and its `m`-skeleton into
`⋃_{p + q ≤ m} skeleton C p ×ˢ skeleton D q`
(`TauCeti.IsCellular.mapsTo_iUnion_kelleyProd_skeleton`).

## Main declarations

* `CompactlyGenerated.isIso_counit_app_of_cwComplex`: the coreflection counit `kC ⟶ C` is an
  isomorphism for every Hausdorff CW complex `C : Set X`.
* `CompactlyGenerated.isIso_counit_app_of_cwComplex_univ`: the coreflection counit `kX ⟶ X` is an
  isomorphism for every Hausdorff space `X` carrying a CW structure on `Set.univ`.
* `TauCeti.kelleyProd`: the product `C ×ˢ D` as a subset of `k(X × Y)`, whose inclusion into
  `X × Y` is continuous (`TauCeti.continuous_subtypeVal_kelleyProd`).
* `TauCeti.kelleyProdDiag`: the diagonal of `C` as a map into the Kelley product `k(C × C)`.
* `TauCeti.cwComplexKelleyProd`: **the Kelley product of two CW complexes**, the product CW
  structure on `TauCeti.kelleyProd C D`, an instance, with cells `TauCeti.cellKelleyProdEquiv` and
  the descriptions `TauCeti.map_cellKelleyProdEquiv_symm_apply`,
  `TauCeti.openCell_cellKelleyProdEquiv_symm`, `TauCeti.closedCell_cellKelleyProdEquiv_symm` and
  `TauCeti.cellFrontier_cellKelleyProdEquiv_symm` of its characteristic maps, open cells, closed
  cells and cell frontiers; read forwards, `TauCeti.openCell_kelleyProd` and
  `TauCeti.closedCell_kelleyProd`.
* `TauCeti.skeletonLT_cwComplexKelleyProd`, `TauCeti.skeleton_cwComplexKelleyProd`: the skeleta of
  the Kelley product are the unions of the products `skeleton C p ×ˢ skeleton D q` with `p + q < n`
  (`p + q ≤ m`).
* `TauCeti.IsCellular.mapsTo_iUnion_kelleyProd_skeletonLT`: a cellular map into a Kelley product
  sends the `(< n)`-skeleton into the union of the products of skeleta of dimensions summing to
  less than `n`, and `TauCeti.IsCellular.mapsTo_iUnion_kelleyProd_skeleton` sends the
  `m`-skeleton into the union of those with `p + q ≤ m`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Appendix,
  Proposition A.2 and Theorem A.6.
-/

public section

open CategoryTheory Topology

universe u w

namespace CompactlyGenerated

/-- On any Hausdorff CW complex `C : Set X`, the counit `kC ⟶ C` is an isomorphism in `TopCat` for
every test universe `u`. -/
theorem isIso_counit_app_of_cwComplex {X : Type w} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] : IsIso (adj.{u, w}.counit.app (TopCat.of C)) := inferInstance

/-- On any Hausdorff space carrying a CW structure on `Set.univ`, the counit `kX ⟶ X` is an
isomorphism in `TopCat` for every test universe `u`. -/
theorem isIso_counit_app_of_cwComplex_univ (X : Type w) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] : IsIso (adj.{u, w}.counit.app (TopCat.of X)) := inferInstance

end CompactlyGenerated

/-! ### The Kelley product of two CW complexes -/

noncomputable section

namespace TauCeti

open Metric Set Topology.RelCWComplex

universe uX uY

variable {X : Type uX} {Y : Type uY} [TopologicalSpace X] [TopologicalSpace Y]
  {C : Set X} {D : Set Y} [CWComplex C] [CWComplex D]

variable [T2Space X] [T2Space Y]

/-- **The weak topology of the Kelley product.** A subset `A` of `C ×ˢ D` in the compactly generated
product `k(X × Y)` meeting every closed product cell in a closed set is closed. A compact Hausdorff
test space maps into finitely many closed cells of each factor, so its preimage of `A` is that of
the trace of `A` on finitely many closed product cells. -/
private theorem isClosed_kelleyProd_of_forall_isClosed_inter_prodCellMap
    (A : Set (TopCat.toCompactlyGenerated.{u, max uX uY}.obj (TopCat.of (X × Y))))
    (hA : A ⊆ C ×ˢ D)
    (h : ∀ n (c : ProdCell C D n), IsClosed (A ∩ prodCellMap c '' closedBall 0 1)) :
    IsClosed A := by
  refine UCompactlyGeneratedSpace.isClosed.{u} fun S f ↦ ?_
  -- The image of the test space is compact for the coarser product topology.
  have hcont : Continuous[_, instTopologicalSpaceProd] fun s ↦ (f s : X × Y) :=
    continuous_le_rng (TopologicalSpace.compactlyGenerated_le.{u} (X × Y)) f.continuous
  obtain ⟨I, hI, hIC⟩ := exists_finite_inter_subset_union_iUnion_closedCell_of_isCompact
    (C := C) (D := ∅) ((isCompact_range hcont).image continuous_fst)
  obtain ⟨J, hJ, hJD⟩ := exists_finite_inter_subset_union_iUnion_closedCell_of_isCompact
    (C := D) (D := ∅) ((isCompact_range hcont).image continuous_snd)
  -- The pairs of a cell of `I` and a cell of `J`, as product cells.
  let mk : (Σ n, cell C n) × (Σ m, cell D m) → Σ n, ProdCell C D n :=
    fun a ↦ ⟨a.1.1 + a.2.1, ⟨⟨(a.1.1, a.2.1), Finset.mem_antidiagonal.2 rfl⟩, a.1.2, a.2.2⟩⟩
  have hE : IsClosed (⋃ a ∈ I ×ˢ J, A ∩ prodCellMap (mk a).2 '' closedBall 0 1) :=
    (hI.prod hJ).isClosed_biUnion fun a _ ↦ h _ _
  convert hE.preimage f.continuous using 1
  ext s
  simp only [mem_preimage, mem_iUnion, mem_prod, exists_prop]
  refine ⟨fun hs ↦ ?_, fun ⟨_, _, hs, _⟩ ↦ hs⟩
  obtain ⟨a, ha, hsa⟩ := mem_iUnion₂.1 ((hIC ⟨mem_image_of_mem _ (mem_range_self s),
    (hA hs).1⟩).resolve_left (notMem_empty _))
  obtain ⟨b, hb, hsb⟩ := mem_iUnion₂.1 ((hJD ⟨mem_image_of_mem _ (mem_range_self s),
    (hA hs).2⟩).resolve_left (notMem_empty _))
  exact ⟨(a, b), ⟨ha, hb⟩, hs,
    (image_closedBall_prodCellMap (mk (a, b)).2).symm.subset (mem_prod.2 ⟨hsa, hsb⟩)⟩

/-- The product `C ×ˢ D` of subsets `C ⊆ X` and `D ⊆ Y`, as a subset of the Kelley product
`k(X × Y)`, the carrier of the product of `X` and `Y` in `CompactlyGenerated`. It carries the
product CW structure `TauCeti.cwComplexKelleyProd`. Naming it lets instance search find that
structure: the term `C ×ˢ D` has type `Set (X × Y)`, which is `Set k(X × Y)` only after unfolding
`TopCat.toCompactlyGenerated`. -/
def kelleyProd (C : Set X) (D : Set Y) :
    Set (TopCat.toCompactlyGenerated.{u, max uX uY}.obj (TopCat.of (X × Y))) :=
  C ×ˢ D

omit [CWComplex C] [CWComplex D] [T2Space X] [T2Space Y] in
/-- A point of `k(X × Y)` lies in `TauCeti.kelleyProd C D` iff its coordinates lie in `C` and
`D`. -/
@[simp]
theorem mem_kelleyProd {p : TopCat.toCompactlyGenerated.{u, max uX uY}.obj (TopCat.of (X × Y))} :
    p ∈ kelleyProd.{u} C D ↔ p.1 ∈ C ∧ p.2 ∈ D :=
  Iff.rfl

omit [CWComplex C] [CWComplex D] [T2Space X] [T2Space Y] in
/-- The inclusion of `TauCeti.kelleyProd C D` into `X × Y` is continuous for the product topology,
which is coarser than the topology of `k(X × Y)`. -/
theorem continuous_subtypeVal_kelleyProd :
    Continuous (X := kelleyProd.{u} C D) (Y := X × Y) Subtype.val :=
  -- The carrier of `k(X × Y)` is `X × Y` with the topology `compactlyGenerated (X × Y)`.
  continuous_le_rng (TopologicalSpace.compactlyGenerated_le.{u} (X × Y)) continuous_induced_dom

omit [T2Space X] in
/-- The diagonal `x ↦ (x, x)` of a subset `C` of `X`, as a map into the product `C ×ˢ C` in the
compactly generated product `k(X × X)` (`TauCeti.kelleyProd`). It is continuous for the finer
topology of `k(X × X)` because `C` is compactly generated, as every Hausdorff CW complex is.

For a CW complex `C`, the product carries the product CW structure `TauCeti.cwComplexKelleyProd`,
and the diagonal is in general not cellular: it carries an open `n`-cell `e` with `n ≥ 1` into the
open `2n`-cell `e × e`, which does not meet the `n`-skeleton. By the cellular approximation theorem
`TauCeti.exists_isCellular_homotopic`, applied to `TopCat.ofHom (kelleyProdDiag C)`, it is
homotopic to a cellular map `D`, which respects the product-cell filtration
(`TauCeti.IsCellular.mapsTo_iUnion_kelleyProd_skeleton`). -/
def kelleyProdDiag (C : Set X) [UCompactlyGeneratedSpace.{u} C] : C(C, kelleyProd.{u} C C) where
  toFun x := ⟨((x : X), (x : X)), mem_kelleyProd.2 ⟨x.property, x.property⟩⟩
  continuous_toFun := by
    -- The carrier of `k(X × X)` is `X × X` with the topology `compactlyGenerated (X × X)`.
    have h : Continuous[_, TopologicalSpace.compactlyGenerated.{u} (X × X)]
        fun x : C ↦ ((x : X), (x : X)) :=
      TopologicalSpace.continuous_to_compactlyGenerated_of_uCompactlyGeneratedSpace.{u}
        (by fun_prop)
    exact continuous_induced_rng.2 h

omit [T2Space X] in
/-- The diagonal sends `x` to `(x, x)`. -/
@[simp]
theorem coe_kelleyProdDiag_apply (C : Set X) [UCompactlyGeneratedSpace.{u} C] (x : C) :
    (kelleyProdDiag.{u} C x).val = ((x : X), (x : X)) :=
  (rfl)

/-- **The Kelley product of two CW complexes** (Hatcher, Theorem A.6). For CW complexes `C` in a
Hausdorff space `X` and `D` in a Hausdorff space `Y`, the product `C ×ˢ D` in the compactly
generated product `k(X × Y)` (`TauCeti.kelleyProd`) is a CW complex whose `n`-cells are the pairs of
a `p`-cell of `C` and a `q`-cell of `D` with `p + q = n` (`TauCeti.cellKelleyProdEquiv`), with the
products of the characteristic maps of the factors as characteristic maps, the coordinates of `C`
first. No finiteness or local compactness is assumed: the topology of `k(X × Y)` is the weak
topology of the product cells. -/
@[instance_reducible]
def cwComplexKelleyProd : CWComplex (kelleyProd.{u} C D) where
  cell := ProdCell C D
  map _ c := prodCellMap c
  source_eq _ := source_prodCellMap
  continuousOn n c := by
    -- Closed balls are compact Hausdorff, so continuity on them survives the finer topology.
    have h : Continuous[_, TopologicalSpace.compactlyGenerated.{u} (X × Y)]
        ((closedBall (0 : Fin n → ℝ) 1).domRestrict (prodCellMap c)) :=
      TopologicalSpace.continuous_to_compactlyGenerated_of_uCompactlyGeneratedSpace.{u}
        (continuousOn_iff_continuous_domRestrict.1 (continuousOn_prodCellMap c))
    -- The carrier of `k(X × Y)` is `X × Y` with the topology `compactlyGenerated (X × Y)`.
    exact continuousOn_iff_continuous_domRestrict.2 h
  continuousOn_symm _ c :=
    (continuousOn_symm_prodCellMap c).mono_dom (TopologicalSpace.compactlyGenerated_le.{u} _)
  pairwiseDisjoint' := pairwiseDisjoint_prodCellMap
  mapsTo' := exists_finset_mapsTo_prodCellMap
  closed' := isClosed_kelleyProd_of_forall_isClosed_inter_prodCellMap
  union' := iUnion_prodCellMap

attribute [instance] cwComplexKelleyProd

/-- The `n`-cells of `TauCeti.kelleyProd C D` are the pairs of a `p`-cell of `C` and a `q`-cell of
`D` with `p + q = n`. -/
def cellKelleyProdEquiv (n : ℕ) :
    cell (kelleyProd.{u} C D) n ≃ Σ pq : Finset.antidiagonal n, cell C pq.val.1 × cell D pq.val.2 :=
  Equiv.refl _

variable {n : ℕ} (c : Σ pq : Finset.antidiagonal n, cell C pq.val.1 × cell D pq.val.2)

/-- The characteristic maps of `TauCeti.cwComplexKelleyProd` are by definition the maps
`TauCeti.prodCellMap`, and `TauCeti.cellKelleyProdEquiv` is the identity, so this holds by `rfl`
once the carrier `k(X × Y)` of the Kelley product unfolds to `X × Y`. -/
private theorem map_cellKelleyProdEquiv_symm_eq_prodCellMap :
    map n ((cellKelleyProdEquiv.{u} n).symm c) = prodCellMap c :=
  (rfl)

/-- The characteristic map of a product cell of the Kelley product is the product of the
characteristic maps of its factors, after splitting the coordinates of `Fin n → ℝ` into
`(Fin p → ℝ) × (Fin q → ℝ)`. -/
@[simp]
theorem map_cellKelleyProdEquiv_symm_apply (x : Fin n → ℝ) :
    map n ((cellKelleyProdEquiv.{u} n).symm c) x =
      (map _ c.2.1 ((Fin.appendIsometryOfEq (Finset.mem_antidiagonal.1 c.1.property)).symm x).1,
        map _ c.2.2 ((Fin.appendIsometryOfEq (Finset.mem_antidiagonal.1 c.1.property)).symm x).2)
            := by
  rw [map_cellKelleyProdEquiv_symm_eq_prodCellMap, prodCellMap_apply, Prod.map_apply]

/-- The open product cell of the Kelley product is the product of the open cells of its factors. -/
@[simp]
theorem openCell_cellKelleyProdEquiv_symm :
    openCell n ((cellKelleyProdEquiv.{u} n).symm c) =
      kelleyProd.{u} (openCell _ c.2.1) (openCell _ c.2.2) := by
  rw [openCell, map_cellKelleyProdEquiv_symm_eq_prodCellMap]
  exact image_ball_prodCellMap c

/-- The closed product cell of the Kelley product is the product of the closed cells of its
factors. -/
@[simp]
theorem closedCell_cellKelleyProdEquiv_symm :
    closedCell n ((cellKelleyProdEquiv.{u} n).symm c) =
      kelleyProd.{u} (closedCell _ c.2.1) (closedCell _ c.2.2) := by
  rw [closedCell, map_cellKelleyProdEquiv_symm_eq_prodCellMap]
  exact image_closedBall_prodCellMap c

/-- The cell frontier of a product cell of the Kelley product is the union of each factor's cell
frontier times the other factor's closed cell. -/
@[simp]
theorem cellFrontier_cellKelleyProdEquiv_symm :
    cellFrontier n ((cellKelleyProdEquiv.{u} n).symm c) =
      kelleyProd.{u} (cellFrontier _ c.2.1) (closedCell _ c.2.2) ∪
        kelleyProd.{u} (closedCell _ c.2.1) (cellFrontier _ c.2.2) := by
  rw [cellFrontier, map_cellKelleyProdEquiv_symm_eq_prodCellMap]
  exact cellFrontier_prodCellMap c

omit c in
/-- The open cell of a cell of the Kelley product is the product of the open cells of its factors,
read through `TauCeti.cellKelleyProdEquiv`. -/
theorem openCell_kelleyProd (c : cell (kelleyProd.{u} C D) n) :
    openCell n c = kelleyProd.{u} (openCell _ (cellKelleyProdEquiv.{u} n c).2.1)
      (openCell _ (cellKelleyProdEquiv.{u} n c).2.2) := by
  rw [← openCell_cellKelleyProdEquiv_symm, Equiv.symm_apply_apply]

omit c in
/-- The closed cell of a cell of the Kelley product is the product of the closed cells of its
factors, read through `TauCeti.cellKelleyProdEquiv`. -/
theorem closedCell_kelleyProd (c : cell (kelleyProd.{u} C D) n) :
    closedCell n c = kelleyProd.{u} (closedCell _ (cellKelleyProdEquiv.{u} n c).2.1)
      (closedCell _ (cellKelleyProdEquiv.{u} n c).2.2) := by
  rw [← closedCell_cellKelleyProdEquiv_symm, Equiv.symm_apply_apply]

omit c in
/-- The skeleta of the Kelley product are the product-cell skeleta: a point lies in the
`(< n)`-skeleton of `C ×ˢ D` iff it lies in `skeleton C p ×ˢ skeleton D q` for some `p + q < n`. -/
theorem skeletonLT_cwComplexKelleyProd (n : ℕ∞) :
    (skeletonLT (kelleyProd.{u} C D) n :
        Set (TopCat.toCompactlyGenerated.{u, max uX uY}.obj (TopCat.of (X × Y)))) =
      ⋃ (p : ℕ) (q : ℕ) (_ : ((p + q : ℕ) : ℕ∞) < n),
        kelleyProd.{u} (skeleton C p : Set X) (skeleton D q : Set Y) :=
  skeletonLT_prod (t := TopologicalSpace.compactlyGenerated.{u} (X × Y))
    (ht := TopologicalSpace.t2Space_compactlyGenerated.{u} (X × Y))
    (hCD := cwComplexKelleyProd.{u}) cellKelleyProdEquiv.{u}
    (fun _ ↦ openCell_cellKelleyProdEquiv_symm) n

omit c in
/-- The skeleta of the Kelley product are the product-cell skeleta: a point lies in the
`m`-skeleton of `C ×ˢ D` iff it lies in `skeleton C p ×ˢ skeleton D q` for some `p + q ≤ m`. -/
theorem skeleton_cwComplexKelleyProd (m : ℕ∞) :
    (skeleton (kelleyProd.{u} C D) m :
        Set (TopCat.toCompactlyGenerated.{u, max uX uY}.obj (TopCat.of (X × Y)))) =
      ⋃ (p : ℕ) (q : ℕ) (_ : ((p + q : ℕ) : ℕ∞) ≤ m),
        kelleyProd.{u} (skeleton C p : Set X) (skeleton D q : Set Y) := by
  simp_rw [skeleton, skeletonLT_cwComplexKelleyProd, ENat.natCast_lt_add_one_iff]

end TauCeti

namespace TauCeti

open Set Topology.RelCWComplex

variable {X : Type w} [TopologicalSpace X] [T2Space X]

/-- **A cellular map into a Kelley product respects the product-cell filtration.** Let `g` be a
cellular map from a relative CW complex `C` to the Kelley product `k(C₁ × C₂)` of two CW complexes,
with its product CW structure. Then `g` sends the `(< n)`-skeleton of `C` into the union of the
products `skeleton C₁ p ×ˢ skeleton C₂ q` with `p + q < n`. -/
theorem IsCellular.mapsTo_iUnion_kelleyProd_skeletonLT {D C : Set X} [RelCWComplex C D]
    {Y Z : Type w} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] {C₁ : Set Y}
    {C₂ : Set Z} [CWComplex C₁] [CWComplex C₂] {g : TopCat.of C ⟶ TopCat.of (kelleyProd.{u} C₁ C₂)}
    (hg : IsCellular C (kelleyProd.{u} C₁ C₂) g) (n : ℕ) :
    MapsTo g {x : C | (x : X) ∈ skeletonLT C n}
      {y : kelleyProd.{u} C₁ C₂ | y.val ∈ ⋃ (p : ℕ) (q : ℕ) (_ : p + q < n),
        kelleyProd.{u} (skeleton C₁ p : Set Y) (skeleton C₂ q : Set Z)} := by
  intro x hx
  have h : (g x).val ∈ (skeletonLT (kelleyProd.{u} C₁ C₂) n : Set _) := hg n hx
  rw [skeletonLT_cwComplexKelleyProd] at h
  simp only [Nat.cast_lt] at h
  exact h

/-- **A cellular map into a Kelley product respects the product-cell filtration**, `m`-skeleton
form. Let `g` be a cellular map from a relative CW complex `C` to the Kelley product `k(C₁ × C₂)` of
two CW complexes, with its product CW structure. Then `g` sends the `m`-skeleton of `C` into the
union of the products `skeleton C₁ p ×ˢ skeleton C₂ q` with `p + q ≤ m`. -/
theorem IsCellular.mapsTo_iUnion_kelleyProd_skeleton {D C : Set X} [RelCWComplex C D]
    {Y Z : Type w} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] {C₁ : Set Y}
    {C₂ : Set Z} [CWComplex C₁] [CWComplex C₂]
    {g : TopCat.of C ⟶ TopCat.of (kelleyProd.{u} C₁ C₂)}
    (hg : IsCellular C (kelleyProd.{u} C₁ C₂) g) (m : ℕ) :
    MapsTo g {x : C | (x : X) ∈ skeleton C m}
      {y : kelleyProd.{u} C₁ C₂ | y.val ∈ ⋃ (p : ℕ) (q : ℕ) (_ : p + q ≤ m),
        kelleyProd.{u} (skeleton C₁ p : Set Y) (skeleton C₂ q : Set Z)} := by
  intro x hx
  have h : (g x).val ∈ (skeleton (kelleyProd.{u} C₁ C₂) m : Set _) := hg.mapsTo_skeleton m hx
  rw [skeleton_cwComplexKelleyProd] at h
  simp only [Nat.cast_le] at h
  exact h

end TauCeti

end

end
