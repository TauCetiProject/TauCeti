/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.OpenSetCondition
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Midpoint

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Hutchinson
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.HausdorffDimension

/-!
# The dimensions of the Sierpiński simplex

Let `v : ι → P` be a finite affinely independent family of points of a real normed affine space
`P`. The Sierpiński simplex with vertices `v i` is the nonempty compact set `K ⊆ P` equal to the
union of its images under the maps `x ↦ midpoint ℝ (v i) x`. For two vertices it is the segment
joining them, for three the Sierpiński triangle and for four the Sierpiński tetrahedron. This file
proves that such a set exists and is unique, and that its Hausdorff dimension and both of its
box-counting dimensions equal `log N / log 2`, where `N` is the number of vertices.

## Main statements

* `TauCeti.openSetCondition_midpointIFS`: for an affine basis `b`, the midpoint system with the
  points of `b` satisfies the open set condition, and `TauCeti.sum_midpointIFS_ratio_rpow`:
  `log N / log 2` solves the Moran equation of the midpoint system with `N` maps.
* `TauCeti.existsUnique_sierpinskiSimplex`: for every finite nonempty family `v` of points of a
  real normed affine space, there is exactly one nonempty compact set `K` with
  `⋃ i, midpoint ℝ (v i) '' K = K`. Neither completeness of the space nor affine independence of
  the points is needed.
* `TauCeti.dimH_sierpinskiSimplex`, `TauCeti.upperBoxDim_sierpinskiSimplex`,
  `TauCeti.lowerBoxDim_sierpinskiSimplex`: for affinely independent `v`, the three dimensions of
  such a set are `log (Fintype.card ι) / log 2`.
* `TauCeti.dimH_sierpinskiTriangle`: the Sierpiński triangle has Hausdorff dimension
  `log 3 / log 2`.

## Implementation notes

The maps `x ↦ midpoint ℝ (a i) x` form a similarity system with every ratio `1/2` on every real
normed affine space (`TauCeti.midpointIFS`), and `log N / log 2` solves its Moran equation
`N · 2 ^ (-s) = 1`. The space `P` may be infinite-dimensional, so the theorem of Moran and
Hutchinson (`TauCeti.IFS.IsAttractor.dimH_eq_of_openSetCondition`) is applied in the vector span
`W = vectorSpan ℝ (range v)` instead. Fix a vertex `v i₀`. The isometry `x ↦ x +ᵥ v i₀` from `W`
to `P` sends the points `v i -ᵥ v i₀` of `W` to the vertices and intertwines the two midpoint
systems, so it maps the attractor of the system on the complete space `W` onto an attractor in
`P`, which is `K` by uniqueness (`TauCeti.IFS.IsAttractor.image`,
`TauCeti.IFS.IsAttractor.unique`); this also gives existence in `P`. When `v` is affinely
independent, the points `v i -ᵥ v i₀` form an affine basis of `W`, since there are
`finrank ℝ W + 1` of them. With respect to an affine basis `b`, the barycentric coordinates
transform as `b.coord j (midpoint ℝ (b i) x) = (δᵢⱼ + b.coord j x) / 2`. Hence the set of points
with all barycentric coordinates positive is an open set sent into itself by each map, and its
image under the `i`-th map is where the `i`-th coordinate exceeds `1/2`; two such images are
disjoint because the coordinates sum to `1`. This is the open set condition. The Hausdorff
dimension computed in `W` is that in `P` (`Isometry.dimH_image`), and the box-counting dimensions
follow from the upper bound `TauCeti.IFS.IsAttractor.upperBoxDim_le`, which holds in `P` itself.
The open set condition is stated for an affine basis of an affine space, so openness and
nonemptiness of the set of points with positive coordinates come from the continuity of the
coordinates and the centroid, rather than from Mathlib's `AffineBasis.interior_convexHull`, which
is stated only for vector spaces.

## References

* W. Sierpiński, *Sur une courbe dont tout point est un point de ramification*, C. R. Acad. Sci.
  Paris 160 (1915), 302–305.
* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  5.3(1).
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Theorem 2.2.2.
-/

public section

open Set

namespace TauCeti

variable {ι V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### The midpoint system -/

/-- The exponent `log N / log 2` solves the Moran equation `N · 2 ^ (-s) = 1` of the midpoint
system with `N` maps. -/
theorem sum_midpointIFS_ratio_rpow [Fintype ι] [Nonempty ι] (a : ι → P) :
    ∑ i, (midpointIFS a).ratio i ^ (Real.log (Fintype.card ι) / Real.log 2) = 1 := by
  rw [NNReal.sum_rpow_eq_one_iff_of_forall_eq (c := 2⁻¹) (by norm_num) (by norm_num)
    (midpointIFS_ratio a)]
  simp

/-- For an affine basis `b` of a real normed affine space, the midpoint system with the points of
`b` satisfies the open set condition, with the set of points all of whose barycentric coordinates
are positive. -/
theorem openSetCondition_midpointIFS [Finite ι] (b : AffineBasis ι ℝ P) :
    (midpointIFS b).OpenSetCondition := by
  classical
  have := Fintype.ofFinite ι
  have := b.finiteDimensional
  -- The barycentric coordinates of `midpoint ℝ (b i) x` average those of `b i` and of `x`.
  have coord_midpoint (i j : ι) (x : P) :
      b.coord j (midpoint ℝ (b i) x) = ((if j = i then 1 else 0) + b.coord j x) / 2 := by
    rw [(b.coord j).map_midpoint, b.coord_apply, midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
    ring
  have hmaps (i : ι) :
      MapsTo (midpointIFS b i) {x | ∀ j, 0 < b.coord j x} {x | ∀ j, 0 < b.coord j x} :=
    fun x hx j ↦ by
      rw [midpointIFS_apply, coord_midpoint]
      have := hx j
      split_ifs <;> linarith
  refine IFS.openSetCondition_iff.2 ⟨{x | ∀ j, 0 < b.coord j x}, ?_, ?_, hmaps, ?_⟩
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const (continuous_barycentric_coord b j)
  · refine ⟨Finset.univ.centroid ℝ b, fun j ↦ ?_⟩
    rw [b.coord_apply_centroid (Finset.mem_univ j)]
    exact inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨j, Finset.mem_univ j⟩))
  · -- The image under the `i`-th map is where the `i`-th coordinate exceeds `1/2`, and the
    -- coordinates of a point sum to `1`.
    refine fun i j hij ↦ disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hpos := hmaps i hx
    have hi : 1 / 2 < b.coord i (midpointIFS b i x) := by
      simp only [midpointIFS_apply, coord_midpoint, ↓reduceIte]
      linarith [hx i]
    have hj : 1 / 2 < b.coord j (midpointIFS b i x) := by
      simp only [← hxy, midpointIFS_apply, coord_midpoint, ↓reduceIte]
      linarith [hy j]
    have hle := Finset.add_le_sum (f := fun k ↦ b.coord k (midpointIFS b i x))
      (fun k _ ↦ (hpos k).le) (Finset.mem_univ i) (Finset.mem_univ j) hij
    linarith [b.sum_coord_apply_eq_one (midpointIFS b i x)]

/-! ### Transfer to the vector span -/

variable (v : ι → P) (i₀ : ι)

/-- The vector `v i -ᵥ v i₀` from the vertex `v i₀` to the vertex `v i`, as a point of the vector
span of the vertices. -/
private def spanVertex (i : ι) : vectorSpan ℝ (range v) :=
  ⟨v i -ᵥ v i₀, vsub_mem_vectorSpan ℝ (mem_range_self i) (mem_range_self i₀)⟩

/-- The isometric affine embedding `x ↦ x +ᵥ v i₀` of the vector span of the vertices into
`P`. -/
private noncomputable def spanEmbed : vectorSpan ℝ (range v) →ᵃⁱ[ℝ] P :=
  (AffineIsometryEquiv.vaddConst ℝ (v i₀)).toAffineIsometry.comp
    (vectorSpan ℝ (range v)).subtypeₗᵢ.toAffineIsometry

private theorem spanEmbed_apply (x : vectorSpan ℝ (range v)) :
    spanEmbed v i₀ x = (x : V) +ᵥ v i₀ :=
  rfl

private theorem spanEmbed_spanVertex (i : ι) : spanEmbed v i₀ (spanVertex v i₀ i) = v i := by
  simp [spanEmbed_apply, spanVertex]

/-- The embedding of the vector span intertwines the two midpoint systems. -/
private theorem semiconj_spanEmbed (i : ι) :
    Function.Semiconj (spanEmbed v i₀) (midpointIFS (spanVertex v i₀) i) (midpointIFS v i) :=
  fun x ↦ by
    rw [midpointIFS_apply, midpointIFS_apply, ← spanEmbed_spanVertex v i₀ i]
    exact (spanEmbed v i₀).toAffineMap.map_midpoint _ _

/-- The attractor of the midpoint system on the complete vector span is sent by the embedding to
an attractor of the midpoint system with vertices `v` on `P`. -/
private theorem exists_isAttractor_spanVertex [Finite ι] :
    ∃ A, (midpointIFS (spanVertex v i₀)).IsAttractor A ∧
      (midpointIFS v).IsAttractor (spanEmbed v i₀ '' A) := by
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨A, hA, -⟩ := (midpointIFS (spanVertex v i₀)).existsUnique_isAttractor
  exact ⟨A, hA, hA.image (spanEmbed v i₀).isometry.continuous.continuousOn Function.surjective_id
    (semiconj_spanEmbed v i₀)⟩

variable {v} in
/-- For affinely independent vertices, the translated vertices form an affine basis of their
vector span. -/
private noncomputable def spanBasis [Fintype ι] (hv : AffineIndependent ℝ v) :
    AffineBasis ι ℝ (vectorSpan ℝ (range v)) :=
  have hp : AffineIndependent ℝ (spanVertex v i₀) :=
    .of_comp (spanEmbed v i₀).toAffineMap (by
      rwa [AffineIsometry.coe_toAffineMap, show spanEmbed v i₀ ∘ spanVertex v i₀ = v from
        funext (spanEmbed_spanVertex v i₀)])
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  ⟨spanVertex v i₀, hp, hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 <| by
    rw [hv.finrank_vectorSpan (n := Fintype.card ι - 1) (by omega)]
    omega⟩

private theorem coe_spanBasis [Fintype ι] {v : ι → P} (hv : AffineIndependent ℝ v) :
    ⇑(spanBasis i₀ hv) = spanVertex v i₀ :=
  rfl

/-- For affinely independent vertices, every attractor of the midpoint system has Hausdorff
dimension `log N / log 2`. -/
private theorem dimH_eq_of_isAttractor [Fintype ι] {v : ι → P} (hv : AffineIndependent ℝ v)
    {K : Set P} (hK : (midpointIFS v).IsAttractor K) :
    dimH K = ENNReal.ofReal (Real.log (Fintype.card ι) / Real.log 2) := by
  obtain ⟨i₀⟩ := hK.nonempty_index
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨A, hA, hAK⟩ := exists_isAttractor_spanVertex v i₀
  rw [hK.unique hAK, (spanEmbed v i₀).isometry.dimH_image]
  have hosc := openSetCondition_midpointIFS (spanBasis i₀ hv)
  rw [coe_spanBasis] at hosc
  exact hA.dimH_eq_of_openSetCondition (isSimilarity_midpointIFS _) hosc
    (sum_midpointIFS_ratio_rpow _)

/-! ### The Sierpiński simplex -/

/-- **The Sierpiński simplex exists and is unique.** For a finite nonempty family `v` of points of
a real normed affine space, there is exactly one nonempty compact set `K` equal to the union of
its images under the maps `x ↦ midpoint ℝ (v i) x`. -/
theorem existsUnique_sierpinskiSimplex [Finite ι] [Nonempty ι] (v : ι → P) :
    ∃! K : Set P, IsCompact K ∧ K.Nonempty ∧ ⋃ i, midpoint ℝ (v i) '' K = K := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨A, -, hAK⟩ := exists_isAttractor_spanVertex v i₀
  refine ⟨_, by simpa only [IFS.isAttractor_iff, midpointIFS_apply] using hAK, fun K hK ↦ ?_⟩
  have hK' : (midpointIFS v).IsAttractor K :=
    IFS.isAttractor_iff.2 (by simpa only [midpointIFS_apply] using hK)
  exact hK'.unique hAK

/-- **The Hausdorff dimension of the Sierpiński simplex.** Let `v : ι → P` be a finite affinely
independent family of points of a real normed affine space, and `K` a nonempty compact set equal
to the union of its images under the maps `x ↦ midpoint ℝ (v i) x`. Then `K` has Hausdorff
dimension `log N / log 2`, where `N = Fintype.card ι` is the number of points. -/
theorem dimH_sierpinskiSimplex [Fintype ι] {v : ι → P} (hv : AffineIndependent ℝ v) {K : Set P}
    (hK : IsCompact K) (hne : K.Nonempty) (hinv : ⋃ i, midpoint ℝ (v i) '' K = K) :
    dimH K = ENNReal.ofReal (Real.log (Fintype.card ι) / Real.log 2) :=
  dimH_eq_of_isAttractor hv
    (IFS.isAttractor_iff.2 ⟨hK, hne, by simpa only [midpointIFS_apply] using hinv⟩)

/-- **The upper box-counting dimension of the Sierpiński simplex.** Let `v : ι → P` be a finite
affinely independent family of points of a real normed affine space, and `K` a nonempty compact
set equal to the union of its images under the maps `x ↦ midpoint ℝ (v i) x`. Then `K` has upper
box-counting dimension `log N / log 2`, where `N = Fintype.card ι`. -/
theorem upperBoxDim_sierpinskiSimplex [Fintype ι] {v : ι → P} (hv : AffineIndependent ℝ v)
    {K : Set P} (hK : IsCompact K) (hne : K.Nonempty) (hinv : ⋃ i, midpoint ℝ (v i) '' K = K) :
    upperBoxDim K = ENNReal.ofReal (Real.log (Fintype.card ι) / Real.log 2) := by
  have hA : (midpointIFS v).IsAttractor K :=
    IFS.isAttractor_iff.2 ⟨hK, hne, by simpa only [midpointIFS_apply] using hinv⟩
  have := hA.nonempty_index
  exact (hA.upperBoxDim_le (sum_midpointIFS_ratio_rpow v)).antisymm
    ((dimH_eq_of_isAttractor hv hA).symm.trans_le (dimH_le_upperBoxDim K))

/-- **The lower box-counting dimension of the Sierpiński simplex.** Let `v : ι → P` be a finite
affinely independent family of points of a real normed affine space, and `K` a nonempty compact
set equal to the union of its images under the maps `x ↦ midpoint ℝ (v i) x`. Then `K` has lower
box-counting dimension `log N / log 2`, where `N = Fintype.card ι`. -/
theorem lowerBoxDim_sierpinskiSimplex [Fintype ι] {v : ι → P} (hv : AffineIndependent ℝ v)
    {K : Set P} (hK : IsCompact K) (hne : K.Nonempty) (hinv : ⋃ i, midpoint ℝ (v i) '' K = K) :
    lowerBoxDim K = ENNReal.ofReal (Real.log (Fintype.card ι) / Real.log 2) :=
  (lowerBoxDim_le_upperBoxDim.trans (upperBoxDim_sierpinskiSimplex hv hK hne hinv).le).antisymm
    ((dimH_sierpinskiSimplex hv hK hne hinv).symm.trans_le (dimH_le_lowerBoxDim K))

/-- **The Hausdorff dimension of the Sierpiński triangle.** For three affinely independent points
`v 0`, `v 1`, `v 2` of a real normed affine space, a nonempty compact set equal to the union of
its images under the three maps `x ↦ midpoint ℝ (v i) x` has Hausdorff dimension
`log 3 / log 2`. -/
theorem dimH_sierpinskiTriangle {v : Fin 3 → P} (hv : AffineIndependent ℝ v) {K : Set P}
    (hK : IsCompact K) (hne : K.Nonempty) (hinv : ⋃ i, midpoint ℝ (v i) '' K = K) :
    dimH K = ENNReal.ofReal (Real.log 3 / Real.log 2) := by
  simpa using dimH_sierpinskiSimplex hv hK hne hinv

end TauCeti
