/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.BoxCountingDimension

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.MidpointZero
import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Hutchinson
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.HausdorffDimension

/-!
# The dimensions of the Sierpiński simplex

Let `v : ι → E` be a finite affinely independent family of points of a real normed space `E`. The
Sierpiński simplex with vertices `v i` is the nonempty compact set `K ⊆ E` equal to the union of
its images under the maps `x ↦ midpoint ℝ (v i) x`. For two vertices it is the segment joining
them, for three the Sierpiński triangle and for four the Sierpiński tetrahedron. This file proves
that such a set exists and is unique, and that its Hausdorff dimension and both of its
box-counting dimensions equal `log N / log 2`, where `N` is the number of vertices.

## Main statements

* `TauCeti.existsUnique_sierpinskiSimplex`: for every finite nonempty family `v` of points of a
  real normed space, there is exactly one nonempty compact set `K` with
  `⋃ i, midpoint ℝ (v i) '' K = K`. Neither completeness of the space nor affine independence of
  the points is needed.
* `TauCeti.dimH_sierpinskiSimplex`, `TauCeti.upperBoxDim_sierpinskiSimplex`,
  `TauCeti.lowerBoxDim_sierpinskiSimplex`: for affinely independent `v`, the three dimensions of
  such a set are `log (Fintype.card ι) / log 2`.
* `TauCeti.dimH_sierpinskiTriangle`: the Sierpiński triangle has Hausdorff dimension
  `log 3 / log 2`.

## Implementation notes

The maps `x ↦ midpoint ℝ (a i) x` form a similarity system with every ratio `1/2` on every real
normed space, and `log N / log 2` solves its Moran equation `N · 2 ^ (-s) = 1`. The space `E` may
be infinite-dimensional, so the theorem of Moran and Hutchinson
(`TauCeti.IFS.IsAttractor.dimH_eq_of_openSetCondition`) is applied in the vector span
`V = vectorSpan ℝ (range v)` instead. Fix a vertex `v i₀`. The isometry `x ↦ x + v i₀` from `V`
to `E` sends the points `v i - v i₀` of `V` to the vertices and intertwines the two midpoint
systems, so it maps the attractor of the system on the complete space `V` onto an attractor in
`E`, which is `K` by uniqueness (`TauCeti.IFS.IsAttractor.image`,
`TauCeti.IFS.IsAttractor.unique`); this also gives existence in `E`. When `v` is affinely
independent, the points `v i - v i₀` form an affine basis of `V`, since there are
`finrank ℝ V + 1` of them. With respect to an affine basis `b`, the barycentric coordinates
transform as `b.coord j (midpoint ℝ (b i) x) = (δᵢⱼ + b.coord j x) / 2`. Hence the set of points
with all barycentric coordinates positive is an open set sent into itself by each map, and its
image under the `i`-th map is where the `i`-th coordinate exceeds `1/2`; two such images are
disjoint because the coordinates sum to `1`. This is the open set condition. The Hausdorff
dimension computed in `V` is that in `E` (`Isometry.dimH_image`), and the box-counting dimensions
follow from the upper bound `TauCeti.IFS.IsAttractor.upperBoxDim_le`, which holds in `E` itself.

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

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The midpoint system -/

/-- The similarity system of the maps `x ↦ midpoint ℝ (a i) x`, with every ratio `1/2`. -/
private noncomputable def midpointIFS (a : ι → E) : IFS ι E where
  toFun i := midpoint ℝ (a i)
  ratio _ := 2⁻¹
  ratio_pos _ := by norm_num
  ratio_lt_one _ := by norm_num
  lipschitz i := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [← homothety_one_half, ← homothety_one_half, dist_homothety]
    norm_num

private theorem midpointIFS_apply (a : ι → E) (i : ι) (x : E) :
    midpointIFS a i x = midpoint ℝ (a i) x :=
  rfl

private theorem midpointIFS_ratio (a : ι → E) (i : ι) : (midpointIFS a).ratio i = 2⁻¹ :=
  rfl

private theorem isSimilarity_midpointIFS (a : ι → E) : (midpointIFS a).IsSimilarity where
  dist_image i x y := by
    rw [midpointIFS_apply, midpointIFS_apply, midpointIFS_ratio, ← homothety_one_half,
      ← homothety_one_half, dist_homothety]
    norm_num

private theorem isAttractor_midpointIFS_iff {a : ι → E} {K : Set E} :
    (midpointIFS a).IsAttractor K ↔ IsCompact K ∧ K.Nonempty ∧ ⋃ i, midpoint ℝ (a i) '' K = K :=
  IFS.isAttractor_iff

/-- The exponent `log N / log 2` solves the Moran equation `N · 2 ^ (-s) = 1` of the midpoint
system with `N` maps. -/
private theorem sum_midpointIFS_ratio_rpow [Fintype ι] [Nonempty ι] (a : ι → E) :
    ∑ i, (midpointIFS a).ratio i ^ (Real.log (Fintype.card ι) / Real.log 2) = 1 := by
  rw [NNReal.sum_rpow_eq_one_iff_of_forall_eq (c := 2⁻¹) (by norm_num) (by norm_num)
    (midpointIFS_ratio a)]
  simp

/-- For an affine basis `b` of a finite-dimensional real normed space, the midpoint system with
the points of `b` satisfies the open set condition, with the set of points all of whose barycentric
coordinates are positive. -/
private theorem openSetCondition_midpointIFS [Finite ι] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (b : AffineBasis ι ℝ V) :
    (midpointIFS b).OpenSetCondition := by
  classical
  have := Fintype.ofFinite ι
  -- The barycentric coordinates of `midpoint ℝ (b i) x` average those of `b i` and of `x`.
  have coord_midpoint (i j : ι) (x : V) :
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
  · rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const (continuous_barycentric_coord b j)
  · have := b.nonempty
    refine ⟨Finset.univ.centroid ℝ b, fun j ↦ ?_⟩
    rw [b.coord_apply_centroid (Finset.mem_univ j)]
    exact inv_pos.2 (Nat.cast_pos.2 Finset.univ_nonempty.card_pos)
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
    have hle : b.coord i (midpointIFS b i x) + b.coord j (midpointIFS b i x) ≤
        ∑ k, b.coord k (midpointIFS b i x) := by
      rw [← Finset.sum_pair hij (f := fun k ↦ b.coord k (midpointIFS b i x))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ ↦ (hpos k).le
    linarith [b.sum_coord_apply_eq_one (midpointIFS b i x)]

/-! ### Transfer to the vector span -/

variable (v : ι → E) (i₀ : ι)

/-- The vertex `v i`, translated by `-v i₀`, as a point of the vector span of the vertices. -/
private def spanVertex (i : ι) : vectorSpan ℝ (range v) :=
  ⟨v i -ᵥ v i₀, vsub_mem_vectorSpan ℝ (mem_range_self i) (mem_range_self i₀)⟩

/-- The isometric affine embedding `x ↦ x + v i₀` of the vector span of the vertices into `E`. -/
private def spanEmbed : vectorSpan ℝ (range v) →ᵃ[ℝ] E where
  toFun x := (x : E) + v i₀
  linear := (vectorSpan ℝ (range v)).subtype
  map_vadd' x y := by simp [add_assoc]

private theorem spanEmbed_apply (x : vectorSpan ℝ (range v)) :
    spanEmbed v i₀ x = (x : E) + v i₀ :=
  rfl

private theorem spanEmbed_spanVertex (i : ι) : spanEmbed v i₀ (spanVertex v i₀ i) = v i := by
  simp [spanEmbed_apply, spanVertex]

private theorem isometry_spanEmbed : Isometry (spanEmbed v i₀) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [spanEmbed_apply, spanEmbed_apply, dist_add_right]
    exact (Subtype.dist_eq x y).symm

/-- The embedding of the vector span intertwines the two midpoint systems. -/
private theorem semiconj_spanEmbed (i : ι) :
    Function.Semiconj (spanEmbed v i₀) (midpointIFS (spanVertex v i₀) i) (midpointIFS v i) :=
  fun x ↦ by
    rw [midpointIFS_apply, midpointIFS_apply, (spanEmbed v i₀).map_midpoint, spanEmbed_spanVertex]

/-- The attractor of the midpoint system on the complete vector span is sent by the embedding to
an attractor of the midpoint system on `E`. -/
private theorem exists_isAttractor_spanVertex [Finite ι] :
    ∃ A, (midpointIFS (spanVertex v i₀)).IsAttractor A ∧
      (midpointIFS v).IsAttractor (spanEmbed v i₀ '' A) := by
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨A, hA, -⟩ := (midpointIFS (spanVertex v i₀)).existsUnique_isAttractor
  exact ⟨A, hA, hA.image (isometry_spanEmbed v i₀).continuous (semiconj_spanEmbed v i₀)⟩

variable {v} in
/-- For affinely independent vertices, the translated vertices form an affine basis of their
vector span. -/
private noncomputable def spanBasis [Fintype ι] (hv : AffineIndependent ℝ v) :
    AffineBasis ι ℝ (vectorSpan ℝ (range v)) :=
  have hp : AffineIndependent ℝ (spanVertex v i₀) :=
    .of_comp (spanEmbed v i₀) (by rwa [show spanEmbed v i₀ ∘ spanVertex v i₀ = v from
      funext (spanEmbed_spanVertex v i₀)])
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  ⟨spanVertex v i₀, hp, hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 <| by
    rw [hv.finrank_vectorSpan (n := Fintype.card ι - 1) (by omega)]
    omega⟩

private theorem coe_spanBasis [Fintype ι] {v : ι → E} (hv : AffineIndependent ℝ v) :
    ⇑(spanBasis i₀ hv) = spanVertex v i₀ :=
  rfl

/-- For affinely independent vertices, every attractor of the midpoint system has Hausdorff
dimension `log N / log 2`. -/
private theorem dimH_eq_of_isAttractor [Fintype ι] {v : ι → E} (hv : AffineIndependent ℝ v)
    {K : Set E} (hK : (midpointIFS v).IsAttractor K) :
    dimH K = ENNReal.ofReal (Real.log (Fintype.card ι) / Real.log 2) := by
  obtain ⟨i₀⟩ := hK.nonempty_index
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨A, hA, hAK⟩ := exists_isAttractor_spanVertex v i₀
  rw [hK.unique hAK, (isometry_spanEmbed v i₀).dimH_image]
  have hosc := openSetCondition_midpointIFS (spanBasis i₀ hv)
  rw [coe_spanBasis] at hosc
  exact hA.dimH_eq_of_openSetCondition (isSimilarity_midpointIFS _) hosc
    (sum_midpointIFS_ratio_rpow _)

/-! ### The Sierpiński simplex -/

/-- **The Sierpiński simplex exists and is unique.** For a finite nonempty family `v` of points of
a real normed space, there is exactly one nonempty compact set `K` equal to the union of its images
under the maps `x ↦ midpoint ℝ (v i) x`. -/
theorem existsUnique_sierpinskiSimplex [Finite ι] [Nonempty ι] (v : ι → E) :
    ∃! K : Set E, IsCompact K ∧ K.Nonempty ∧ ⋃ i, midpoint ℝ (v i) '' K = K := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨A, -, hAK⟩ := exists_isAttractor_spanVertex v i₀
  exact ⟨_, isAttractor_midpointIFS_iff.1 hAK, fun K hK ↦
    (isAttractor_midpointIFS_iff.2 hK).unique hAK⟩

/-- **The Hausdorff dimension of the Sierpiński simplex.** Let `v : ι → E` be a finite affinely
independent family of points of a real normed space, and `K` a nonempty compact set equal to the
union of its images under the maps `x ↦ midpoint ℝ (v i) x`. Then `K` has Hausdorff dimension
`log N / log 2`, where `N = Fintype.card ι` is the number of points. -/
theorem dimH_sierpinskiSimplex [Fintype ι] {v : ι → E} (hv : AffineIndependent ℝ v) {K : Set E}
    (hK : IsCompact K) (hne : K.Nonempty) (hinv : ⋃ i, midpoint ℝ (v i) '' K = K) :
    dimH K = ENNReal.ofReal (Real.log (Fintype.card ι) / Real.log 2) :=
  dimH_eq_of_isAttractor hv (isAttractor_midpointIFS_iff.2 ⟨hK, hne, hinv⟩)

/-- **The upper box-counting dimension of the Sierpiński simplex.** Let `v : ι → E` be a finite
affinely independent family of points of a real normed space, and `K` a nonempty compact set equal
to the union of its images under the maps `x ↦ midpoint ℝ (v i) x`. Then `K` has upper
box-counting dimension `log N / log 2`, where `N = Fintype.card ι`. -/
theorem upperBoxDim_sierpinskiSimplex [Fintype ι] {v : ι → E} (hv : AffineIndependent ℝ v)
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (hinv : ⋃ i, midpoint ℝ (v i) '' K = K) :
    upperBoxDim K = ENNReal.ofReal (Real.log (Fintype.card ι) / Real.log 2) := by
  have hA := isAttractor_midpointIFS_iff.2 ⟨hK, hne, hinv⟩
  have := hA.nonempty_index
  exact (hA.upperBoxDim_le (sum_midpointIFS_ratio_rpow v)).antisymm
    ((dimH_eq_of_isAttractor hv hA).symm.trans_le (dimH_le_upperBoxDim K))

/-- **The lower box-counting dimension of the Sierpiński simplex.** Let `v : ι → E` be a finite
affinely independent family of points of a real normed space, and `K` a nonempty compact set equal
to the union of its images under the maps `x ↦ midpoint ℝ (v i) x`. Then `K` has lower
box-counting dimension `log N / log 2`, where `N = Fintype.card ι`. -/
theorem lowerBoxDim_sierpinskiSimplex [Fintype ι] {v : ι → E} (hv : AffineIndependent ℝ v)
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (hinv : ⋃ i, midpoint ℝ (v i) '' K = K) :
    lowerBoxDim K = ENNReal.ofReal (Real.log (Fintype.card ι) / Real.log 2) :=
  (lowerBoxDim_le_upperBoxDim.trans (upperBoxDim_sierpinskiSimplex hv hK hne hinv).le).antisymm
    ((dimH_sierpinskiSimplex hv hK hne hinv).symm.trans_le (dimH_le_lowerBoxDim K))

/-- **The Hausdorff dimension of the Sierpiński triangle.** For three affinely independent points
`v 0`, `v 1`, `v 2` of a real normed space, a nonempty compact set equal to the union of its images
under the three maps `x ↦ midpoint ℝ (v i) x` has Hausdorff dimension `log 3 / log 2`. -/
theorem dimH_sierpinskiTriangle {v : Fin 3 → E} (hv : AffineIndependent ℝ v) {K : Set E}
    (hK : IsCompact K) (hne : K.Nonempty) (hinv : ⋃ i, midpoint ℝ (v i) '' K = K) :
    dimH K = ENNReal.ofReal (Real.log 3 / Real.log 2) := by
  simpa using dimH_sierpinskiSimplex hv hK hne hinv

end TauCeti
