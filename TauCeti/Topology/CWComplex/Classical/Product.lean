/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Topology.MetricSpace.Isometry
public import TauCeti.Topology.CWComplex.Classical.Finite
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
public import TauCeti.Topology.PiCurry
import TauCeti.Topology.CWComplex.Classical.Image
import TauCeti.Topology.CWComplex.Classical.Quotient
import TauCeti.Topology.MetricSpace.Isometry.Basic

/-!
# Products of CW complexes

For finite CW complexes `C` in `X` and `D` in `Y`, the product `C ×ˢ D` in `X × Y` is a finite CW
complex whose `n`-cells are the pairs of a `p`-cell of `C` and a `q`-cell of `D` with `p + q = n`
(`TauCeti.cwComplexProd`, `TauCeti.cellProdEquiv`).  Mathlib's classical CW complexes parametrise
an `n`-cell by the unit ball of `Fin n → ℝ` in the sup norm, and appending coordinates
`Fin.appendIsometryOfEq : (Fin p → ℝ) × (Fin q → ℝ) ≃ᵢ (Fin n → ℝ)` is an isometry, so it
identifies the product of the unit balls of the factors with the unit ball, and similarly for
closed balls.  The characteristic map of a product cell is the product of the characteristic maps
of its factors after this isometry.  The unit sphere of a product is
`(sphere × closedBall) ∪ (closedBall × sphere)`, so the boundary of a product cell lies in
products of cells of smaller total dimension.  With finitely many cells the weak topology
condition is automatic (`Topology.CWComplex.mkFinite`).

## Main declarations

* `TauCeti.ProdCell`, `TauCeti.prodCellMap`: the product cells and their characteristic maps, with
  their open cells, closed cells and boundaries (`TauCeti.image_ball_prodCellMap`,
  `TauCeti.image_closedBall_prodCellMap`, `TauCeti.cellFrontier_prodCellMap`). These are the cells
  of every product CW structure below and of the Kelley product `TauCeti.cwComplexKelleyProd`, and
  `TauCeti.skeletonLT_prod` computes the skeleta of any of them, for any Hausdorff topology on
  `X × Y`.
* `TauCeti.cwComplexProd`: the product CW structure on `C ×ˢ D`, an instance, which is finite
  (`TauCeti.finite_cwComplexProd`).
* `TauCeti.cellProdEquiv`: the `n`-cells of `C ×ˢ D` are the pairs of a `p`-cell of `C` and a
  `q`-cell of `D` with `p + q = n`.  The characteristic map, open cell, closed cell and boundary
  of a product cell are described by `TauCeti.map_cellProdEquiv_symm_apply`,
  `TauCeti.openCell_cellProdEquiv_symm`, `TauCeti.closedCell_cellProdEquiv_symm` and
  `TauCeti.cellFrontier_cellProdEquiv_symm`.
* `TauCeti.skeletonLT_cwComplexProd`, `TauCeti.skeleton_cwComplexProd`: the `(< n)`-skeleton
  (`m`-skeleton) of `C ×ˢ D` is the union of the products `skeleton C p ×ˢ skeleton D q` with
  `p + q < n` (`p + q ≤ m`).
* `TauCeti.nat_card_cell_prod`: `C ×ˢ D` has `∑_{p + q = n} #(p-cells of C) · #(q-cells of D)`
  cells of dimension `n`.
* `TauCeti.cwComplexProdOfLocallyCompactSpace`: the product CW structure on `C ×ˢ D` for `D`
  locally compact, with its cells `TauCeti.cellProdEquivOfLocallyCompactSpace` and the same
  descriptions of characteristic maps, open cells, closed cells, boundaries and skeleta
  (`TauCeti.skeletonLT_cwComplexProdOfLocallyCompactSpace`,
  `TauCeti.skeleton_cwComplexProdOfLocallyCompactSpace`). It is not an instance, since it
  agrees with `TauCeti.cwComplexProd` on finite complexes only up to unfolding
  (`TauCeti.cwComplexProdOfLocallyCompactSpace_eq_cwComplexProd`).
* `TauCeti.nonempty_cwComplex_pi`: a finite product of locally compact Hausdorff CW complexes
  admits a CW structure, by the induction of `TauCeti.FiniteCWType.pi`.
* `TauCeti.exists_finite_cwComplex_pi`: a finite product of finite CW complexes is a finite CW
  complex.
* `TauCeti.FiniteCWType.prod`: a product of two spaces of finite CW type has finite CW type.
* `TauCeti.FiniteCWType.pi`: a finite product of spaces of finite CW type has finite CW type.

For infinite complexes the product topology can be strictly coarser than the weak topology of the
product cells. The two agree when one factor is locally compact (Hatcher, Theorem A.6): for a CW
complex `C` in a Hausdorff space and a locally compact CW complex `D` in a Hausdorff space, the same
cells and characteristic maps make `C ×ˢ D` a CW complex
(`TauCeti.cwComplexProdOfLocallyCompactSpace`). A subset of `C ×ˢ D` meeting each product of closed
cells in a closed set is closed because products with a locally compact space preserve the quotient
map from the closed cells onto a CW complex (`TauCeti.continuous_prod_complex_iff`), applied once
with `D` and once with a closed ball as the locally compact factor. A finite CW complex in a
Hausdorff space is compact, hence locally compact, so this applies to the product of an arbitrary
CW complex with a finite one. With no hypothesis on the factors, the product cells form a CW
complex in the compactly generated product `k(X × Y)` (`TauCeti.cwComplexKelleyProd`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, products of CW complexes, and Appendix, Theorem A.6.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

universe u v

namespace TauCeti

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {C : Set X} {D : Set Y}
  [CWComplex C] [CWComplex D]

variable (C D) in
/-- The `n`-cells of the product of two CW complexes: a `p`-cell of `C` and a `q`-cell of `D`
with `p + q = n`. -/
abbrev ProdCell (n : ℕ) : Type (max u v) :=
  Σ pq : Finset.antidiagonal n, cell C pq.val.1 × cell D pq.val.2

/-- The identification of `Fin n → ℝ` with `(Fin p → ℝ) × (Fin q → ℝ)` used to parametrise the
product cell indexed by `c`. -/
abbrev prodCellIsometry {n : ℕ} (c : ProdCell C D n) :
    (Fin n → ℝ) ≃ᵢ (Fin c.1.val.1 → ℝ) × (Fin c.1.val.2 → ℝ) :=
  (Fin.appendIsometryOfEq (Finset.mem_antidiagonal.1 c.1.property)).symm

/-- The characteristic map of a product cell: the product of the characteristic maps of the two
factors, after splitting the coordinates. -/
def prodCellMap {n : ℕ} (c : ProdCell C D n) : PartialEquiv (Fin n → ℝ) (X × Y) :=
  (prodCellIsometry c).toEquiv.transPartialEquiv ((map _ c.2.1).prod (map _ c.2.2))

/-- The characteristic map of a product cell is the product of the characteristic maps of its
factors, after splitting the coordinates. -/
theorem prodCellMap_apply {n : ℕ} (c : ProdCell C D n) (x : Fin n → ℝ) :
    prodCellMap c x = Prod.map (map _ c.2.1) (map _ c.2.2) (prodCellIsometry c x) :=
  (rfl)

private theorem image_prodCellMap {n : ℕ} (c : ProdCell C D n) (s : Set (Fin n → ℝ)) :
    prodCellMap c '' s = Prod.map (map _ c.2.1) (map _ c.2.2) '' (prodCellIsometry c '' s) := by
  rw [image_image]
  exact image_congr fun x _ ↦ prodCellMap_apply c x

/-- The open product cell is the product of the open cells of its factors. -/
theorem image_ball_prodCellMap {n : ℕ} (c : ProdCell C D n) :
    prodCellMap c '' ball 0 1 = openCell _ c.2.1 ×ˢ openCell _ c.2.2 := by
  rw [image_prodCellMap, Fin.image_ball_appendIsometryOfEq_symm, prodMap_image_prod, openCell,
    openCell]

/-- The closed product cell is the product of the closed cells of its factors. -/
theorem image_closedBall_prodCellMap {n : ℕ} (c : ProdCell C D n) :
    prodCellMap c '' closedBall 0 1 = closedCell _ c.2.1 ×ˢ closedCell _ c.2.2 := by
  rw [image_prodCellMap, Fin.image_closedBall_appendIsometryOfEq_symm, prodMap_image_prod,
    closedCell, closedCell]

/-- The characteristic map of a product cell is defined on the open unit ball. -/
theorem source_prodCellMap {n : ℕ} (c : ProdCell C D n) :
    (prodCellMap c).source = ball 0 1 := by
  rw [prodCellMap, Equiv.transPartialEquiv_source, PartialEquiv.prod_source, source_eq, source_eq]
  ext x
  rw [mem_preimage, mem_prod]
  exact (Fin.mem_ball_iff_appendIsometryOfEq_symm (Finset.mem_antidiagonal.1 c.1.property)).symm

/-- The characteristic map of a product cell is continuous on the closed unit ball. -/
theorem continuousOn_prodCellMap {n : ℕ} (c : ProdCell C D n) :
    ContinuousOn (prodCellMap c) (closedBall 0 1) :=
  ((continuousOn _ c.2.1).prodMap (continuousOn _ c.2.2)).comp
    (prodCellIsometry c).continuous.continuousOn fun _ hx ↦ by
      rw [← Fin.image_closedBall_appendIsometryOfEq_symm (Finset.mem_antidiagonal.1 c.1.property)]
      exact mem_image_of_mem _ hx

/-- The inverse of the characteristic map of a product cell is continuous on the open product
cell. -/
theorem continuousOn_symm_prodCellMap {n : ℕ} (c : ProdCell C D n) :
    ContinuousOn (prodCellMap c).symm (prodCellMap c).target :=
  (prodCellIsometry c).symm.continuous.comp_continuousOn
    ((continuousOn_symm _ c.2.1).prodMap (continuousOn_symm _ c.2.2))

/-- The product cells of a given dimension form a finite type when `C` and `D` have finitely
many cells in every dimension. -/
private theorem finite_prodCell [RelCWComplex.Finite C] [RelCWComplex.Finite D] (n : ℕ) :
    _root_.Finite (ProdCell C D n) :=
  have (p : ℕ) : _root_.Finite (cell C p) := FiniteType.finite_cell p
  have (q : ℕ) : _root_.Finite (cell D q) := FiniteType.finite_cell q
  inferInstance

/-- There are no product cells in dimensions where every splitting has an empty factor. -/
private theorem eventually_isEmpty_prodCell [RelCWComplex.Finite C] [RelCWComplex.Finite D] :
    ∀ᶠ n in Filter.atTop, IsEmpty (ProdCell C D n) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅)).and
      (FiniteDimensional.eventually_isEmpty_cell (C := D) (D := ∅)))
  refine Filter.eventually_atTop.2 ⟨N + N, fun n hn ↦ ⟨fun ⟨⟨⟨p, q⟩, hpq⟩, i, j⟩ ↦ ?_⟩⟩
  rw [Finset.mem_antidiagonal] at hpq
  rcases le_total N p with hp | hp
  · exact (hN p hp).1.false i
  · exact (hN q (by omega)).2.false j

/-- The image of the unit sphere under the characteristic map of a product cell. -/
theorem cellFrontier_prodCellMap {n : ℕ} (c : ProdCell C D n) :
    prodCellMap c '' sphere 0 1 =
      cellFrontier _ c.2.1 ×ˢ closedCell _ c.2.2 ∪ closedCell _ c.2.1 ×ˢ cellFrontier _ c.2.2 := by
  rw [image_prodCellMap, Fin.image_sphere_appendIsometryOfEq_symm, image_union, prodMap_image_prod,
    prodMap_image_prod, cellFrontier, cellFrontier, closedCell, closedCell]

/-- Two product cells with intersecting open cells are equal. -/
theorem pairwiseDisjoint_prodCellMap :
    (univ : Set (Σ n, ProdCell C D n)).PairwiseDisjoint
      (fun c ↦ prodCellMap c.2 '' ball 0 1) := by
  rintro ⟨n, ⟨⟨p, q⟩, hpq⟩, i, j⟩ - ⟨n', ⟨⟨p', q'⟩, hpq'⟩, i', j'⟩ - hne
  simp only [Function.onFun, image_ball_prodCellMap]
  refine disjoint_prod.2 (by_contra fun h ↦ hne ?_)
  rw [not_or] at h
  obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 (not_not.1 (mt disjoint_openCell_of_ne h.1))
  obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 (not_not.1 (mt disjoint_openCell_of_ne h.2))
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hj
  obtain rfl := (Finset.mem_antidiagonal.1 hpq).symm.trans (Finset.mem_antidiagonal.1 hpq')
  rfl

/-- The boundary of a product cell lies in finitely many product cells of smaller dimension: the
products of the cells meeting the boundary of the first factor with the second factor, and of the
first factor with the cells meeting the boundary of the second. -/
theorem exists_finset_mapsTo_prodCellMap (n : ℕ) (c : ProdCell C D n) :
    ∃ I : Π m, Finset (ProdCell C D m), MapsTo (prodCellMap c) (sphere 0 1)
      (⋃ (m < n) (c' ∈ I m), prodCellMap c' '' closedBall 0 1) := by
  obtain ⟨⟨⟨p, q⟩, hpq⟩, i, j⟩ := c
  rw [Finset.mem_antidiagonal] at hpq
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell p i
  obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_closedCell q j
  -- The product of a cell of `C` and a cell of `D`, as a cell of `C ×ˢ D`.
  let mk : (Σ a, cell C a) × (Σ b, cell D b) → Σ m, ProdCell C D m :=
    fun x ↦ ⟨x.1.1 + x.2.1, ⟨⟨(x.1.1, x.2.1), Finset.mem_antidiagonal.2 rfl⟩, x.1.2, x.2.2⟩⟩
  have hF : (mk '' (↑((Finset.range p).sigma I) ×ˢ {⟨q, j⟩} ∪
      {⟨p, i⟩} ×ˢ ↑((Finset.range q).sigma J))).Finite :=
    ((Finset.finite_toSet _).prod (finite_singleton _) |>.union
      ((finite_singleton _).prod (Finset.finite_toSet _))).image mk
  refine ⟨fun m ↦ hF.toFinset.preimage (Sigma.mk m) sigma_mk_injective.injOn, fun x hx ↦ ?_⟩
  rw [prodCellMap_apply]
  set y := prodCellIsometry ⟨⟨(p, q), _⟩, i, j⟩ x
  have hx' : y ∈ sphere 0 1 ×ˢ closedBall 0 1 ∪ closedBall 0 1 ×ˢ sphere 0 1 := by
    rw [← Fin.image_sphere_appendIsometryOfEq_symm hpq]
    exact mem_image_of_mem _ hx
  rcases hx' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · -- The first coordinate lies on the boundary of the `p`-cell of `C`.
    obtain ⟨m, hm, k, hk, hyk⟩ := by simpa using hI (mem_image_of_mem _ h₁)
    refine mem_iUnion₂.2 ⟨m + q, by omega, mem_iUnion₂.2 ⟨⟨⟨(m, q), by simp⟩, k, j⟩, ?_, ?_⟩⟩
    · exact Finset.mem_preimage.2 (hF.mem_toFinset.2 ⟨(⟨m, k⟩, ⟨q, j⟩), Or.inl
        ⟨Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_range.2 hm, hk⟩), rfl⟩, rfl⟩)
    · rw [image_closedBall_prodCellMap]
      exact ⟨hyk, y.2, h₂, rfl⟩
  · -- The second coordinate lies on the boundary of the `q`-cell of `D`.
    obtain ⟨m, hm, k, hk, hyk⟩ := by simpa using hJ (mem_image_of_mem _ h₂)
    refine mem_iUnion₂.2 ⟨p + m, by omega, mem_iUnion₂.2 ⟨⟨⟨(p, m), by simp⟩, i, k⟩, ?_, ?_⟩⟩
    · exact Finset.mem_preimage.2 (hF.mem_toFinset.2 ⟨(⟨p, i⟩, ⟨m, k⟩), Or.inr
        ⟨rfl, Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_range.2 hm, hk⟩)⟩, rfl⟩)
    · rw [image_closedBall_prodCellMap]
      exact ⟨⟨y.1, h₁, rfl⟩, hyk⟩

/-- The boundary of a product cell lies in the product cells of smaller dimension. -/
private theorem mapsTo_prodCellMap (n : ℕ) (c : ProdCell C D n) :
    MapsTo (prodCellMap c) (sphere 0 1)
      (⋃ (m < n) (c' : ProdCell C D m), prodCellMap c' '' closedBall 0 1) := by
  obtain ⟨I, hI⟩ := exists_finset_mapsTo_prodCellMap n c
  exact hI.mono_right (iUnion₂_mono fun m _ ↦ iUnion₂_subset fun c' _ ↦
    subset_iUnion (fun c' : ProdCell C D m ↦ prodCellMap c' '' closedBall 0 1) c')

/-- The closed product cells cover `C ×ˢ D`. -/
theorem iUnion_prodCellMap :
    ⋃ (n : ℕ) (c : ProdCell C D n), prodCellMap c '' closedBall 0 1 = C ×ˢ D := by
  simp_rw [image_closedBall_prodCellMap]
  conv_rhs => rw [← CWComplex.union (C := C), ← CWComplex.union (C := D)]
  ext ⟨x, y⟩
  simp only [mem_iUnion, mem_prod]
  constructor
  · rintro ⟨n, ⟨⟨⟨p, q⟩, _⟩, i, j⟩, hx, hy⟩
    exact ⟨⟨p, i, hx⟩, q, j, hy⟩
  · rintro ⟨⟨p, i, hx⟩, q, j, hy⟩
    exact ⟨p + q, ⟨⟨(p, q), Finset.mem_antidiagonal.2 rfl⟩, i, j⟩, hx, hy⟩

/-- The skeleta of a CW structure on `C ×ˢ D` whose open cells are the products of the open cells
of `C` and `D`, indexed as in `ProdCell`, are the unions of the products of the skeleta of `C` and
`D` of total dimension below `n`. The topology `t` of `X × Y` is arbitrary (Hausdorff), so this
applies both to the product topology and to its compactly generated refinement. -/
theorem skeletonLT_prod [T2Space X] [T2Space Y] [t : TopologicalSpace (X × Y)]
    [ht : T2Space (X × Y)] [hCD : CWComplex (C ×ˢ D)]
    (e : ∀ m, cell (C ×ˢ D) m ≃ ProdCell C D m)
    (he : ∀ m (c : ProdCell C D m),
      openCell m ((e m).symm c) = openCell _ c.2.1 ×ˢ openCell _ c.2.2) (n : ℕ∞) :
    (skeletonLT (C ×ˢ D) n : Set (X × Y)) =
      ⋃ (p : ℕ) (q : ℕ) (_ : ((p + q : ℕ) : ℕ∞) < n),
        (skeleton C p : Set X) ×ˢ (skeleton D q : Set Y) := by
  ext ⟨x, y⟩
  simp only [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff, mem_iUnion, mem_prod, exists_prop]
  constructor
  · rintro ⟨m, hm, j, hj⟩
    obtain ⟨⟨⟨⟨p, q⟩, hpq⟩, i, k⟩, rfl⟩ := (e m).symm.surjective j
    rw [he, mem_prod] at hj
    rw [Finset.mem_antidiagonal] at hpq
    subst hpq
    exact ⟨p, q, hm, ⟨p, by norm_cast; omega, i, hj.1⟩, q, by norm_cast; omega, k, hj.2⟩
  · rintro ⟨p, q, hpq, ⟨a, ha, i, hi⟩, b, hb, k, hk⟩
    have hab : ((a + b : ℕ) : ℕ∞) ≤ ((p + q : ℕ) : ℕ∞) := by
      norm_cast at ha hb ⊢
      omega
    refine ⟨a + b, hab.trans_lt hpq, (e _).symm ⟨⟨(a, b), Finset.mem_antidiagonal.2 rfl⟩, i, k⟩, ?_⟩
    rw [he]
    exact ⟨hi, hk⟩

section

variable [RelCWComplex.Finite C] [RelCWComplex.Finite D]

/-- **The product of two finite CW complexes.**  The `n`-cells of `C ×ˢ D` are the pairs of a
`p`-cell of `C` and a `q`-cell of `D` with `p + q = n` (`TauCeti.cellProdEquiv`), and the
characteristic map of such a pair is the product of the characteristic maps after the isometry
`Fin.appendIsometryOfEq : (Fin p → ℝ) × (Fin q → ℝ) ≃ᵢ (Fin n → ℝ)`. -/
@[instance_reducible]
def cwComplexProd : CWComplex (C ×ˢ D) :=
  CWComplex.mkFinite (C ×ˢ D) (ProdCell C D) (fun _ c ↦ prodCellMap c)
    eventually_isEmpty_prodCell finite_prodCell (fun _ ↦ source_prodCellMap)
    (fun _ ↦ continuousOn_prodCellMap) (fun _ ↦ continuousOn_symm_prodCellMap)
    pairwiseDisjoint_prodCellMap mapsTo_prodCellMap iUnion_prodCellMap

attribute [instance] cwComplexProd

/-- The product of two finite CW complexes is finite. -/
instance finite_cwComplexProd : RelCWComplex.Finite (C ×ˢ D) where
  eventually_isEmpty_cell := eventually_isEmpty_prodCell
  finite_cell := finite_prodCell

/-- The `n`-cells of `C ×ˢ D` are the pairs of a `p`-cell of `C` and a `q`-cell of `D` with
`p + q = n`. -/
def cellProdEquiv (n : ℕ) :
    cell (C ×ˢ D) n ≃ Σ pq : Finset.antidiagonal n, cell C pq.val.1 × cell D pq.val.2 :=
  Equiv.refl _

variable {n : ℕ} (c : Σ pq : Finset.antidiagonal n, cell C pq.val.1 × cell D pq.val.2)

/-- The characteristic maps of `TauCeti.cwComplexProd` are the maps `prodCellMap`, by
construction (`Topology.CWComplex.mkFinite` takes the supplied family as its `map` field). -/
private theorem map_cellProdEquiv_symm_eq_prodCellMap :
    map n ((cellProdEquiv n).symm c) = prodCellMap c :=
  (rfl)

/-- The characteristic map of a product cell is the product of the characteristic maps of its
factors, after splitting the coordinates of `Fin n → ℝ` into `(Fin p → ℝ) × (Fin q → ℝ)`. -/
@[simp]
theorem map_cellProdEquiv_symm_apply (x : Fin n → ℝ) :
    map n ((cellProdEquiv n).symm c) x =
      (map _ c.2.1 ((Fin.appendIsometryOfEq (Finset.mem_antidiagonal.1 c.1.property)).symm x).1,
        map _ c.2.2 ((Fin.appendIsometryOfEq (Finset.mem_antidiagonal.1 c.1.property)).symm x).2)
            := by
  rw [map_cellProdEquiv_symm_eq_prodCellMap, prodCellMap_apply, Prod.map_apply]

/-- The open product cell is the product of the open cells of its factors. -/
@[simp]
theorem openCell_cellProdEquiv_symm :
    openCell n ((cellProdEquiv n).symm c) = openCell _ c.2.1 ×ˢ openCell _ c.2.2 :=
  image_ball_prodCellMap c

/-- The closed product cell is the product of the closed cells of its factors. -/
@[simp]
theorem closedCell_cellProdEquiv_symm :
    closedCell n ((cellProdEquiv n).symm c) = closedCell _ c.2.1 ×ˢ closedCell _ c.2.2 :=
  image_closedBall_prodCellMap c

/-- The cell frontier of a product cell is the union of each factor's cell frontier times the
other factor's closed cell. -/
@[simp]
theorem cellFrontier_cellProdEquiv_symm :
    cellFrontier n ((cellProdEquiv n).symm c) =
      cellFrontier _ c.2.1 ×ˢ closedCell _ c.2.2 ∪ closedCell _ c.2.1 ×ˢ cellFrontier _ c.2.2 := by
  rw [cellFrontier, map_cellProdEquiv_symm_eq_prodCellMap, cellFrontier_prodCellMap]

omit c in
variable [T2Space X] [T2Space Y] in
/-- The skeleta of `TauCeti.cwComplexProd` are the product-cell skeleta: a point lies in the
`(< n)`-skeleton of `C ×ˢ D` iff it lies in `skeleton C p ×ˢ skeleton D q` for some `p + q < n`. -/
theorem skeletonLT_cwComplexProd (n : ℕ∞) :
    (skeletonLT (C ×ˢ D) n : Set (X × Y)) =
      ⋃ (p : ℕ) (q : ℕ) (_ : ((p + q : ℕ) : ℕ∞) < n),
        (skeleton C p : Set X) ×ˢ (skeleton D q : Set Y) :=
  skeletonLT_prod cellProdEquiv (fun _ ↦ openCell_cellProdEquiv_symm) n

omit c in
variable [T2Space X] [T2Space Y] in
/-- The skeleta of `TauCeti.cwComplexProd` are the product-cell skeleta: a point lies in the
`m`-skeleton of `C ×ˢ D` iff it lies in `skeleton C p ×ˢ skeleton D q` for some `p + q ≤ m`. -/
theorem skeleton_cwComplexProd (m : ℕ∞) :
    (skeleton (C ×ˢ D) m : Set (X × Y)) =
      ⋃ (p : ℕ) (q : ℕ) (_ : ((p + q : ℕ) : ℕ∞) ≤ m),
        (skeleton C p : Set X) ×ˢ (skeleton D q : Set Y) := by
  simp_rw [skeleton, skeletonLT_cwComplexProd, ENat.natCast_lt_add_one_iff]

omit c in
/-- The number of `n`-cells of `C ×ˢ D` is `∑_{p + q = n} #(p-cells of C) · #(q-cells of D)`. -/
theorem nat_card_cell_prod (n : ℕ) :
    Nat.card (cell (C ×ˢ D) n) =
      ∑ pq ∈ Finset.antidiagonal n, Nat.card (cell C pq.1) * Nat.card (cell D pq.2) := by
  have (p : ℕ) : _root_.Finite (cell C p) := FiniteType.finite_cell p
  have (q : ℕ) : _root_.Finite (cell D q) := FiniteType.finite_cell q
  rw [Nat.card_congr (cellProdEquiv n), Nat.card_sigma]
  simp only [Nat.card_prod]
  exact Finset.sum_coe_sort (Finset.antidiagonal n)
    fun pq ↦ Nat.card (cell C pq.1) * Nat.card (cell D pq.2)

end

section LocallyCompact

variable [T2Space X] [T2Space Y] [LocallyCompactSpace D]

/-- **The weak topology of a product with a locally compact CW complex.** A subset of `C ×ˢ D`
meeting every product of a closed cell of `C` and a closed cell of `D` in a closed set is closed.
Products with a locally compact space preserve the quotient map from the closed cells, which is
applied once with `D` and once with a closed ball as the locally compact factor. -/
private theorem isClosed_of_forall_isClosed_inter_prodCellMap (A : Set (X × Y))
    (hA : A ⊆ C ×ˢ D)
    (h : ∀ n (c : ProdCell C D n), IsClosed (A ∩ prodCellMap c '' closedBall 0 1)) :
    IsClosed A := by
  -- The pairs of points of two closed balls that the characteristic maps send into `A`.
  have hball (n : ℕ) (j : cell C n) (m : ℕ) (k : cell D m) :
      IsClosed {q : closedBall (0 : Fin n → ℝ) 1 × closedBall (0 : Fin m → ℝ) 1 |
        (map n j q.1, map m k q.2) ∈ A} := by
    have hc := h (n + m) ⟨⟨(n, m), Finset.mem_antidiagonal.2 rfl⟩, j, k⟩
    rw [image_closedBall_prodCellMap] at hc
    convert hc.preimage (((continuousOn n j).comp_continuous (continuous_subtypeVal.comp
      continuous_fst) fun q ↦ q.1.property).prodMk ((continuousOn m k).comp_continuous
        (continuous_subtypeVal.comp continuous_snd) fun q ↦ q.2.property)) using 1
    ext q
    exact ⟨fun hq ↦ ⟨hq, ⟨q.1, q.1.property, rfl⟩, ⟨q.2, q.2.property, rfl⟩⟩, fun hq ↦ hq.1⟩
  -- `A` is the image of its trace on `C × D`, under a closed embedding into `X × Y`.
  have he : IsClosedEmbedding (Prod.map ((↑) : C → X) ((↑) : D → Y)) :=
    (RelCWComplex.isClosed (C := C)).isClosedEmbedding_subtypeVal.prodMap
      (RelCWComplex.isClosed (C := D)).isClosedEmbedding_subtypeVal
  rw [he.isClosed_iff_preimage_isClosed (by rwa [range_prodMap, Subtype.range_coe,
    Subtype.range_coe])]
  -- The trace has open complement: the indicator of the complement is continuous on the product
  -- of `D` with every closed cell of `C`, hence on the product of two closed balls.
  rw [← isOpen_compl_iff, isOpen_iff_continuous_mem,
    ← (Homeomorph.prodComm D C).comp_continuous_iff', continuous_prod_complex_iff]
  refine ⟨fun n j ↦ ?_, continuous_iff_continuousAt.2 fun p ↦ (notMem_empty _ p.2.property).elim⟩
  rw [← (Homeomorph.prodComm _ _).comp_continuous_iff', continuous_prod_complex_iff]
  -- After the two swaps, the indicator on a product of closed balls is `q ↦ q ∉ hball`'s set.
  refine ⟨fun m k ↦ ?_, continuous_iff_continuousAt.2 fun p ↦ (notMem_empty _ p.2.property).elim⟩
  convert isOpen_iff_continuous_mem.1 (hball n j m k).isOpen_compl using 2
  simp only [Function.comp_apply, Homeomorph.coe_prodComm, Prod.swap_prod_mk, mem_preimage,
    mem_compl_iff, Prod.map_apply, mem_ofPred_eq]

/-- **The product of a CW complex with a locally compact CW complex** (Hatcher, Theorem A.6).
When `D` is locally compact, for instance when it is finite (`Topology.CWComplex.compactSpace`),
`C ×ˢ D` with the product topology is a CW complex whose `n`-cells are the pairs of a `p`-cell of
`C` and a `q`-cell of `D` with `p + q = n` (`TauCeti.cellProdEquivOfLocallyCompactSpace`), with the
products of the characteristic maps of the factors as characteristic maps. When `C` is finite as
well, this is `TauCeti.cwComplexProd`
(`TauCeti.cwComplexProdOfLocallyCompactSpace_eq_cwComplexProd`). -/
@[instance_reducible]
def cwComplexProdOfLocallyCompactSpace : CWComplex (C ×ˢ D) where
  cell := ProdCell C D
  map _ c := prodCellMap c
  source_eq _ := source_prodCellMap
  continuousOn _ := continuousOn_prodCellMap
  continuousOn_symm _ := continuousOn_symm_prodCellMap
  pairwiseDisjoint' := pairwiseDisjoint_prodCellMap
  mapsTo' := exists_finset_mapsTo_prodCellMap
  closed' := isClosed_of_forall_isClosed_inter_prodCellMap
  union' := iUnion_prodCellMap

attribute [local instance] cwComplexProdOfLocallyCompactSpace

/-- The `n`-cells of `C ×ˢ D`, for `D` locally compact, are the pairs of a `p`-cell of `C` and a
`q`-cell of `D` with `p + q = n`. -/
def cellProdEquivOfLocallyCompactSpace (n : ℕ) :
    cell (C ×ˢ D) n ≃ Σ pq : Finset.antidiagonal n, cell C pq.val.1 × cell D pq.val.2 :=
  Equiv.refl _

variable {n : ℕ} (c : Σ pq : Finset.antidiagonal n, cell C pq.val.1 × cell D pq.val.2)

/-- The characteristic maps of `TauCeti.cwComplexProdOfLocallyCompactSpace` are the maps
`prodCellMap`, by construction (its `map` field is `prodCellMap`). -/
private theorem map_cellProdEquivOfLocallyCompactSpace_symm_eq_prodCellMap :
    map n ((cellProdEquivOfLocallyCompactSpace n).symm c) = prodCellMap c :=
  (rfl)

/-- The characteristic map of a product cell is the product of the characteristic maps of its
factors, after splitting the coordinates of `Fin n → ℝ` into `(Fin p → ℝ) × (Fin q → ℝ)`. -/
@[simp]
theorem map_cellProdEquivOfLocallyCompactSpace_symm_apply (x : Fin n → ℝ) :
    map n ((cellProdEquivOfLocallyCompactSpace n).symm c) x =
      (map _ c.2.1 ((Fin.appendIsometryOfEq (Finset.mem_antidiagonal.1 c.1.property)).symm x).1,
        map _ c.2.2 ((Fin.appendIsometryOfEq (Finset.mem_antidiagonal.1 c.1.property)).symm x).2)
            := by
  rw [map_cellProdEquivOfLocallyCompactSpace_symm_eq_prodCellMap, prodCellMap_apply,
    Prod.map_apply]

/-- The open product cell is the product of the open cells of its factors. -/
@[simp]
theorem openCell_cellProdEquivOfLocallyCompactSpace_symm :
    openCell n ((cellProdEquivOfLocallyCompactSpace n).symm c) =
      openCell _ c.2.1 ×ˢ openCell _ c.2.2 := by
  rw [openCell, map_cellProdEquivOfLocallyCompactSpace_symm_eq_prodCellMap, image_ball_prodCellMap]

/-- The closed product cell is the product of the closed cells of its factors. -/
@[simp]
theorem closedCell_cellProdEquivOfLocallyCompactSpace_symm :
    closedCell n ((cellProdEquivOfLocallyCompactSpace n).symm c) =
      closedCell _ c.2.1 ×ˢ closedCell _ c.2.2 := by
  rw [closedCell, map_cellProdEquivOfLocallyCompactSpace_symm_eq_prodCellMap,
    image_closedBall_prodCellMap]

/-- The cell frontier of a product cell is the union of each factor's cell frontier times the
other factor's closed cell. -/
@[simp]
theorem cellFrontier_cellProdEquivOfLocallyCompactSpace_symm :
    cellFrontier n ((cellProdEquivOfLocallyCompactSpace n).symm c) =
      cellFrontier _ c.2.1 ×ˢ closedCell _ c.2.2 ∪ closedCell _ c.2.1 ×ˢ cellFrontier _ c.2.2 := by
  rw [cellFrontier, map_cellProdEquivOfLocallyCompactSpace_symm_eq_prodCellMap,
    cellFrontier_prodCellMap]

omit c in
/-- The skeleta of `TauCeti.cwComplexProdOfLocallyCompactSpace` are the product-cell skeleta: a
point lies in the `(< n)`-skeleton of `C ×ˢ D` iff it lies in `skeleton C p ×ˢ skeleton D q` for
some `p + q < n`. -/
theorem skeletonLT_cwComplexProdOfLocallyCompactSpace (n : ℕ∞) :
    (skeletonLT (C ×ˢ D) n : Set (X × Y)) =
      ⋃ (p : ℕ) (q : ℕ) (_ : ((p + q : ℕ) : ℕ∞) < n),
        (skeleton C p : Set X) ×ˢ (skeleton D q : Set Y) :=
  skeletonLT_prod cellProdEquivOfLocallyCompactSpace
    (fun _ ↦ openCell_cellProdEquivOfLocallyCompactSpace_symm) n

omit c in
/-- The skeleta of `TauCeti.cwComplexProdOfLocallyCompactSpace` are the product-cell skeleta: a
point lies in the `m`-skeleton of `C ×ˢ D` iff it lies in `skeleton C p ×ˢ skeleton D q` for some
`p + q ≤ m`. -/
theorem skeleton_cwComplexProdOfLocallyCompactSpace (m : ℕ∞) :
    (skeleton (C ×ˢ D) m : Set (X × Y)) =
      ⋃ (p : ℕ) (q : ℕ) (_ : ((p + q : ℕ) : ℕ∞) ≤ m),
        (skeleton C p : Set X) ×ˢ (skeleton D q : Set Y) := by
  simp_rw [skeleton, skeletonLT_cwComplexProdOfLocallyCompactSpace, ENat.natCast_lt_add_one_iff]

end LocallyCompact

section

variable [T2Space X] [T2Space Y] [RelCWComplex.Finite C] [RelCWComplex.Finite D]

/-- On two finite CW complexes, `TauCeti.cwComplexProdOfLocallyCompactSpace` is the instance
`TauCeti.cwComplexProd`: both have `ProdCell` and `prodCellMap` as their `cell` and `map` fields,
and the remaining fields are propositions. -/
theorem cwComplexProdOfLocallyCompactSpace_eq_cwComplexProd :
    cwComplexProdOfLocallyCompactSpace = cwComplexProd (C := C) (D := D) :=
  (rfl)

end

/-- A finite product of locally compact Hausdorff CW complexes admits a CW structure
in the product topology. -/
theorem nonempty_cwComplex_pi {ι : Type v} [Finite ι] (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, LocallyCompactSpace (X i)]
    [∀ i, CWComplex (univ : Set (X i))] :
    Nonempty (CWComplex (univ : Set (∀ i, X i))) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨_⟩ := ih (fun i ↦ X (e i))
    exact ⟨(Homeomorph.piCongrLeft (Y := X) e).cwComplex⟩
  | h_empty => exact ⟨inferInstance⟩
  | @h_option α _ ih =>
    obtain ⟨_⟩ := ih (fun i ↦ X (some i))
    have : LocallyCompactSpace (univ : Set (∀ i : α, X (some i))) :=
      isClosed_univ.locallyCompactSpace
    have h := cwComplexProdOfLocallyCompactSpace (C := (univ : Set (X none)))
      (D := (univ : Set (∀ i : α, X (some i))))
    rw [univ_prod_univ] at h
    exact ⟨(piOptionEquivProdHomeomorph X).symm.cwComplex⟩

/-- **A finite product of finite CW complexes is a finite CW complex.** If each `X i` is a
finite CW complex, then so is `∀ i, X i` over a finite index type, for some CW structure. For
instance every finite torus is one, by `TauCeti.addCircleCWComplex`. -/
theorem exists_finite_cwComplex_pi {ι : Type v} [Finite ι] (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, CWComplex (univ : Set (X i))]
    [∀ i, RelCWComplex.Finite (univ : Set (X i))] :
    ∃ _ : CWComplex (univ : Set (∀ i, X i)), RelCWComplex.Finite (univ : Set (∀ i, X i)) := by
  -- A CW structure on a whole space is carried along a homeomorphism.
  have transport {Y Z : Type (max u v)} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z)
      (h : ∃ _ : CWComplex (univ : Set Y), RelCWComplex.Finite (univ : Set Y)) :
      ∃ _ : CWComplex (univ : Set Z), RelCWComplex.Finite (univ : Set Z) := by
    obtain ⟨_, _⟩ := h
    exact ⟨e.cwComplex, e.finite_cwComplex⟩
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih => exact transport (Homeomorph.piCongrLeft (Y := X) e) (ih fun i ↦ X (e i))
  | h_empty => exact ⟨inferInstance, inferInstance⟩
  | h_option ih =>
    obtain ⟨_, _⟩ := ih fun i ↦ X (some i)
    refine transport (piOptionEquivProdHomeomorph X).symm ?_
    rw [← univ_prod_univ]
    exact ⟨inferInstance, inferInstance⟩

/-- A product of two spaces of finite CW type has finite CW type: it is homotopy equivalent to the
product of finite CW complexes modelling the factors. -/
instance FiniteCWType.prod [hX : FiniteCWType X] [hY : FiniteCWType Y] :
    FiniteCWType (X × Y) := by
  obtain ⟨X', _, _, C, _, _, ⟨e⟩⟩ := hX.exists_homotopyEquiv
  obtain ⟨Y', _, _, D, _, _, ⟨f⟩⟩ := hY.exists_homotopyEquiv
  exact ((e.prodCongr f).trans (Homeomorph.Set.prod C D).symm.toHomotopyEquiv).finiteCWType

/-- A finite product of spaces of finite CW type has finite CW type. -/
instance FiniteCWType.pi {ι : Type v} [Finite ι] (X : ι → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, FiniteCWType (X i)] : FiniteCWType (∀ i, X i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih => exact (Homeomorph.piCongrLeft (Y := X) e).symm.finiteCWType
  | h_empty => infer_instance
  | h_option ih => exact (piOptionEquivProdHomeomorph X).finiteCWType

end TauCeti
