/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Stratification.CellLike
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Topology.ContinuousOn.Extension
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.Boundary.Model
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart

/-!
# Dimensions of the strata of a cell-like stratification

In a cell-like stratification `σ : X → S` with dimension function `dim` (`TauCeti.IsCellLike`,
Pardon, Definition 6.1.2), every closed stratum `X^≤s` is a topological manifold of dimension
`dim s` whose boundary is the union `X^<s` of the strata below `s`. This file derives, by
invariance of domain, how the dimensions of the strata containing a point compare, and what the
boundary of a closed stratum looks like near a point of a stratum of codimension one in it. These
are the local facts about compactified moduli spaces with corners that the incidences of their
codimension-one faces rest on.

The statements come from two facts about a manifold with boundary `(Y₂, B₂)` of dimension `n₂` in
a space `X` (`TauCeti.IsManifoldBoundaryPair`), when the interior `Y₁ \ B₁` of a manifold with
boundary `(Y₁, B₁)` of dimension `n₁` lies in the boundary `B₂` and `x ∈ Y₁ \ B₁`.

* **Dimension.** Then `n₁ < n₂`
  (`TauCeti.IsManifoldBoundaryPair.lt_of_diff_subset`): near `x` the boundary `B₂` is read by a
  boundary chart of `(Y₂, B₂)` as an open subset of the hyperplane `ℝ^(n₂ - 1)`
  (`TauCeti.IsManifoldBoundaryPair.exists_isOpen_continuousOn_injOn_of_mem`), while a continuous
  injection from a nonempty open subset of `ℝ^n₁` into `Y₁ \ B₁` passes through `x`
  (`TauCeti.IsManifoldBoundaryPair.exists_isOpen_continuousOn_injOn_mapsTo`), read through a chart
  whose source misses `B₁`
  (`TauCeti.IsManifoldBoundaryPair.exists_openPartialHomeomorph_of_notMem`; a boundary chart at `x`
  restricts to one on the open half `0 < x₀`), and a continuous
  injection of a nonempty open subset of `ℝ^n₁` into `ℝ^(n₂ - 1)` forces `n₁ ≤ n₂ - 1`
  (`IsOpen.finrank_le_of_continuousOn_of_injOn`).
* **Codimension one.** If moreover `n₁ + 1 = n₂`, the image in the hyperplane of the open subset
  of `ℝ^n₁` under this continuous injection is open, by invariance of domain, so near `x` every
  point of `B₂` lies in `Y₁ \ B₁`
  (`TauCeti.IsManifoldBoundaryPair.exists_isOpen_inter_subset_diff`).

For a cell-like stratification, on a part `U` of `X` (`TauCeti.IsCellLikeOn`), the interior of the
closed stratum of `s = σ x` lies in the boundary `X^<t` of the closed stratum of every `t > s`.
Hence:

* **Strict monotonicity.** The dimension increases strictly along the strata above a point:
  `σ x < t` implies `dim (σ x) < dim t` (`TauCeti.IsCellLikeOn.dim_lt_of_lt`), and so
  `σ x ≤ t` implies `dim (σ x) ≤ dim t` (`TauCeti.IsCellLikeOn.dim_le_of_le`). This sharpens
  `TauCeti.IsCellLikeOn.one_le_of_lt`.
* **Top dimension.** A point of the closed stratum of `t` whose own stratum has dimension at least
  `dim t` lies in the open stratum `X^t` (`TauCeti.IsCellLikeOn.eq_of_le_of_dim_le`). So, on a
  closed stratum, the points of the open stratum are exactly those whose stratum has the top
  dimension.
* **Codimension one.** If `σ x < t` and `dim t = dim (σ x) + 1`, then near `x` the boundary `X^<t`
  of the closed stratum of `t` is the stratum of `x`
  (`TauCeti.IsCellLikeOn.exists_isOpen_inter_subset_of_dim_eq_add_one`): no stratum below `t`
  other than `σ x` comes close to `x`. In a boundary chart of `X^≤t` at `x`, the stratum of `x` is
  therefore open in the hyperplane; this is the local structure along which a codimension-one face
  is incident to the strata above it.

The same statements hold for a cell-like stratification of the whole space
(`TauCeti.IsCellLike.dim_lt_of_lt` and its companions).

## Inside a manifold with boundary

When the part `U` carrying the cell-like stratification is itself a manifold with boundary
`(U, B)` of dimension `n`, as the regular locus of a thickening of an implicit atlas is, the
remaining local consequences of Pardon's Lemma 6.1.5 hold.

* **Top strata.** Every stratum above a point of `U` has dimension at most `n`
  (`TauCeti.IsCellLikeOn.dim_le_of_isManifoldBoundaryPair`). The stratum of `x ∈ U` has dimension
  `n` exactly when it is a neighbourhood of `x` in `U`
  (`TauCeti.IsCellLikeOn.dim_eq_iff_preimage_singleton_mem_nhdsWithin`), so the strata of
  dimension `n` are open in `U` (`TauCeti.IsCellLikeOn.isOpen_domRestrict_preimage_singleton`);
  they miss the boundary `B` (`TauCeti.IsCellLikeOn.notMem_of_dim_eq`).
* **Codimension-one faces.** For a stratification by a finite poset, a point `x` of a stratum of
  dimension `n - 1` lies only below strata of dimension `n`
  (`TauCeti.IsCellLikeOn.dim_eq_of_lt`): below exactly one if `x ∈ B`
  (`TauCeti.IsCellLikeOn.ncard_Ioi_eq_one`), and below exactly two if `x ∉ B`
  (`TauCeti.IsCellLikeOn.ncard_Ioi_eq_two`). These are the one incident top side of a physical
  boundary face and the two incident top sides of an interior codimension-one face. Two strata
  above such a point `x` force `x ∉ B`, and their closed strata together form a neighbourhood of
  `x` in `U`, two half-spaces glued along the stratum of `x`
  (`TauCeti.IsCellLikeOn.notMem_and_union_mem_nhdsWithin`).

They rest on four facts about manifolds with boundary in `X`, all from invariance of domain. The
interior `Y \ B` of a manifold with boundary is dense in it
(`TauCeti.IsManifoldBoundaryPair.inter_diff_nonempty`). A manifold with boundary that is a
neighbourhood of a point in another one has at least its dimension
(`TauCeti.IsManifoldBoundaryPair.le_of_mem_nhdsWithin`). Near an interior point of `Y₁`, a
manifold `Y₂` of the same dimension containing `Y₁` has no boundary point, and `Y₁ \ B₁` is a
neighbourhood of the point in `Y₂`
(`TauCeti.IsManifoldBoundaryPair.notMem_and_diff_mem_nhdsWithin`). Let `(Y₁, B₁)`, `(Y₂, B₂)` and
`(Y, B)` all have dimension `n`, with `Y₁` and `Y₂` having disjoint interiors. If `x ∈ B₁`,
`B₁ = B₂` near `x`, and `Y₁ ∪ Y₂` lies in `Y` near `x`, then `Y₁ ∪ Y₂` is a neighbourhood of `x` in
`Y` and `x ∉ B` (`TauCeti.IsManifoldBoundaryPair.notMem_and_union_mem_nhdsWithin`): the inverses of
boundary charts of `Y₁` and `Y₂` glue along the common boundary to a continuous injection of an
open subset of `ℝ^(n - 1) × ℝ` through `x`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 6.1, Definition 6.1.2 and
  Lemma 6.1.5, on cell-like stratifications and their local structure.
* A. Hatcher, *Algebraic Topology*, Theorem 2B.3 (invariance of domain).
-/

public section

open Set Module Topology
open scoped Manifold

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

namespace IsManifoldBoundaryPair

variable {Y B Y₁ B₁ Y₂ B₂ : Set X} {n n₁ n₂ : ℤ}

/-- **Interior charts at interior points.** A point `x ∈ Y \ B` of a manifold with boundary
`(Y, B)` of dimension `n` lies in the source of a chart of `Y` with values in `ℝⁿ` whose source
misses `B`. -/
theorem exists_openPartialHomeomorph_of_notMem (h : IsManifoldBoundaryPair Y B n) {x : X}
    (hx : x ∈ Y) (hxB : x ∉ B) :
    ∃ m : ℕ, (m : ℤ) = n ∧ ∃ e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin m)),
      ⟨x, hx⟩ ∈ e.source ∧ ∀ z ∈ e.source, (z : X) ∉ B := by
  rcases (isManifoldBoundaryPair_iff.1 h).2 x hx with h₀ | ⟨m, hm, e, hxe, heB⟩
  · exact h₀
  -- Follow the boundary chart by the model embedding on the open half `0 < x₀`.
  have hsrc (z : Y) : z ∈ (e.trans (𝓡∂ (m + 1)).interiorChart).source ↔
      z ∈ e.source ∧ 0 < (e z).val 0 := by
    simp [interior_range_modelWithCornersEuclideanHalfSpace]
  refine ⟨m + 1, by omega, e.trans (𝓡∂ (m + 1)).interiorChart, (hsrc _).2 ⟨hxe, ?_⟩,
    fun z hz hzB ↦ ?_⟩
  · exact lt_of_le_of_ne (e ⟨x, hx⟩).property fun h0 ↦ hxB ((heB _ hxe).2 h0.symm)
  · obtain ⟨hz, h0⟩ := (hsrc z).1 hz
    exact h0.ne' ((heB z hz).1 hzB)

/-- **Continuous injections from open subsets of `ℝⁿ` through interior points.** Let `(Y, B)` be a
manifold with boundary of dimension `n` and `x ∈ Y \ B`. Inside every open neighbourhood `O` of `x`
lies the image of an open subset `V` of `ℝⁿ` under a continuous injection avoiding `B`: a map `φ`,
continuous and injective on `V`, sending `V` into `(Y ∩ O) \ B` and a point of `V` to `x`. -/
theorem exists_isOpen_continuousOn_injOn_mapsTo (h : IsManifoldBoundaryPair Y B n) {x : X}
    (hx : x ∈ Y) (hxB : x ∉ B) {O : Set X} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ m : ℕ, (m : ℤ) = n ∧ ∃ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V ∧
      ∃ φ : EuclideanSpace ℝ (Fin m) → X, ContinuousOn φ V ∧ InjOn φ V ∧
        MapsTo φ V ((Y ∩ O) \ B) ∧ x ∈ φ '' V := by
  obtain ⟨m, hm, e, hxe, heB⟩ := h.exists_openPartialHomeomorph_of_notMem hx hxB
  -- Take the image of `e.source ∩ O` under an interior chart, and the inverse of the chart.
  refine ⟨m, hm, e '' (e.source ∩ Subtype.val ⁻¹' O),
    e.isOpen_image_source_inter (hO.preimage continuous_subtypeVal), fun v ↦ e.symm v, ?_, ?_, ?_,
    ⟨e ⟨x, hx⟩, mem_image_of_mem e ⟨hxe, hxO⟩, ?_⟩⟩
  · exact continuous_subtypeVal.comp_continuousOn
      (e.continuousOn_symm.mono (e.mapsTo.mono_left inter_subset_left).image_subset)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    simp only [e.left_inv ha.1, e.left_inv hb.1] at hab
    rw [Subtype.ext hab]
  · rintro _ ⟨a, ha, rfl⟩
    simp only [e.left_inv ha.1]
    exact ⟨⟨a.property, ha.2⟩, heB a ha.1⟩
  · simp [e.left_inv hxe]

/-- **Boundary coordinates.** Let `(Y, B)` be a manifold with boundary of dimension `n` and
`x ∈ B`. Then `n = m + 1` for a natural number `m`, and on some open neighbourhood `O` of `x` there
are coordinates `G : X → ℝᵐ` continuous on `O ∩ Y` and injective on `O ∩ B`: the coordinates of a
boundary chart at `x` along the hyperplane `x₀ = 0`. -/
theorem exists_isOpen_continuousOn_injOn_of_mem (h : IsManifoldBoundaryPair Y B n) {x : X}
    (hxB : x ∈ B) :
    ∃ m : ℕ, (m + 1 : ℤ) = n ∧ ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ∃ G : X → EuclideanSpace ℝ (Fin m), ContinuousOn G (O ∩ Y) ∧ InjOn G (O ∩ B) := by
  have hx : x ∈ Y := h.subset hxB
  -- The chart at `x` reads `B` as the hyperplane, since an interior chart misses `B`.
  rcases (isManifoldBoundaryPair_iff.1 h).2 x hx with
    ⟨m, -, e, hxe, heB⟩ | ⟨m, hm, e, hxe, heB⟩
  · exact (heB _ hxe hxB).elim
  obtain ⟨O, hO, φ, hφc, hφ, hφinj⟩ := e.continuousOn.exists_isOpen_continuousOn_eq e.open_source
  -- The coordinates along the hyperplane `x₀ = 0` of the half-space.
  refine ⟨m, hm, O, hO, (hφ x hx).2.1 hxe, fun y ↦ EuclideanHalfSpace.boundaryProj m (φ y),
    EuclideanHalfSpace.continuous_boundaryProj.comp_continuousOn hφc, ?_⟩
  intro y hy z hz hyz
  have hys := (hφ y (h.subset hy.2)).2.2 hy.1
  have hzs := (hφ z (h.subset hz.2)).2.2 hz.1
  have hy0 := (heB _ hys).1 hy.2
  have hz0 := (heB _ hzs).1 hz.2
  simp only [(hφ y (h.subset hy.2)).1, (hφ z (h.subset hz.2)).1] at hyz
  -- Two points of the hyperplane with the same coordinates along it are equal.
  have heq : e ⟨y, h.subset hy.2⟩ = e ⟨z, h.subset hz.2⟩ := by
    rw [← EuclideanHalfSpace.boundaryParam_boundaryProj hy0,
      ← EuclideanHalfSpace.boundaryParam_boundaryProj hz0]
    simpa using congrArg (EuclideanHalfSpace.boundaryParam m) hyz
  rw [← (hφ y (h.subset hy.2)).1, ← (hφ z (h.subset hz.2)).1] at heq
  exact hφinj e.injOn ⟨hy.1, h.subset hy.2⟩ ⟨hz.1, h.subset hz.2⟩ heq

/-- Let `(Y₁, B₁)` and `(Y₂, B₂)` be manifolds with boundary of dimensions `n₁` and `n₂` whose
interior `Y₁ \ B₁` lies in the boundary `B₂`, and let `x ∈ Y₁ \ B₁`. Near `x` the boundary
coordinates `G` of `(Y₂, B₂)` along the hyperplane `ℝ^(n₂ - 1)` read a continuous injection `φ` from
an open subset `V` of `ℝ^n₁` into `Y₁ \ B₁` through `x` as a continuous injection `G ∘ φ`. -/
private theorem exists_continuousOn_injOn_comp (h₁ : IsManifoldBoundaryPair Y₁ B₁ n₁)
    (h₂ : IsManifoldBoundaryPair Y₂ B₂ n₂) (hsub : Y₁ \ B₁ ⊆ B₂) {x : X} (hx : x ∈ Y₁)
    (hxB : x ∉ B₁) :
    ∃ m₁ m₂ : ℕ, (m₁ : ℤ) = n₁ ∧ (m₂ + 1 : ℤ) = n₂ ∧ ∃ O : Set X, IsOpen O ∧
      ∃ G : X → EuclideanSpace ℝ (Fin m₂), ContinuousOn G (O ∩ Y₂) ∧ InjOn G (O ∩ B₂) ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin m₁)), IsOpen V ∧ ∃ φ : EuclideanSpace ℝ (Fin m₁) → X,
        MapsTo φ V (Y₁ \ B₁) ∧ MapsTo φ V (O ∩ B₂) ∧ x ∈ φ '' V ∧
        ContinuousOn (G ∘ φ) V ∧ InjOn (G ∘ φ) V := by
  obtain ⟨m₂, hm₂, O, hO, hxO, G, hGc, hGinj⟩ :=
    h₂.exists_isOpen_continuousOn_injOn_of_mem (hsub ⟨hx, hxB⟩)
  obtain ⟨m₁, hm₁, V, hV, φ, hφc, hφinj, hφV, hxV⟩ :=
    h₁.exists_isOpen_continuousOn_injOn_mapsTo hx hxB hO hxO
  have hmaps : MapsTo φ V (O ∩ B₂) := fun v hv ↦ ⟨(hφV hv).1.2, hsub ⟨(hφV hv).1.1, (hφV hv).2⟩⟩
  exact ⟨m₁, m₂, hm₁, hm₂, O, hO, G, hGc, hGinj, V, hV, φ,
    fun v hv ↦ ⟨(hφV hv).1.1, (hφV hv).2⟩, hmaps, hxV,
    hGc.comp hφc fun v hv ↦ ⟨(hmaps hv).1, h₂.subset (hmaps hv).2⟩, hGinj.comp hφinj hmaps⟩

/-- **A manifold inside a boundary has smaller dimension.** Let `(Y₁, B₁)` and `(Y₂, B₂)` be
manifolds with boundary of dimensions `n₁` and `n₂` whose interior `Y₁ \ B₁` lies in the boundary
`B₂`. If `Y₁ \ B₁` is nonempty, then `n₁ < n₂`. -/
theorem lt_of_diff_subset (h₁ : IsManifoldBoundaryPair Y₁ B₁ n₁)
    (h₂ : IsManifoldBoundaryPair Y₂ B₂ n₂) (hsub : Y₁ \ B₁ ⊆ B₂) {x : X} (hx : x ∈ Y₁)
    (hxB : x ∉ B₁) : n₁ < n₂ := by
  obtain ⟨m₁, m₂, hm₁, hm₂, -, -, G, -, -, V, hV, φ, -, -, ⟨v₀, hv₀, -⟩, hc, hinj⟩ :=
    exists_continuousOn_injOn_comp h₁ h₂ hsub hx hxB
  -- A continuous injection `V → ℝ^m₂` forces `m₁ ≤ m₂`.
  have hle := hV.finrank_le_of_continuousOn_of_injOn ⟨v₀, hv₀⟩ hc hinj
  simp only [finrank_euclideanSpace_fin] at hle
  omega

/-- **A manifold of one dimension less inside a boundary is open in it.** Let `(Y₁, B₁)` and
`(Y₂, B₂)` be manifolds with boundary of dimensions `n₁` and `n₁ + 1` whose interior `Y₁ \ B₁`
lies in the boundary `B₂`, and let `x ∈ Y₁ \ B₁`. Then near `x` every point of `B₂` lies in
`Y₁ \ B₁`: some open neighbourhood `O` of `x` has `O ∩ B₂ ⊆ Y₁ \ B₁`. -/
theorem exists_isOpen_inter_subset_diff (h₁ : IsManifoldBoundaryPair Y₁ B₁ n₁)
    (h₂ : IsManifoldBoundaryPair Y₂ B₂ n₂) (hsub : Y₁ \ B₁ ⊆ B₂) {x : X} (hx : x ∈ Y₁)
    (hxB : x ∉ B₁) (hn : n₁ + 1 = n₂) : ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ∩ B₂ ⊆ Y₁ \ B₁ := by
  obtain ⟨m₁, m₂, rfl, hm₂, O, hO, G, hGc, hGinj, V, hV, φ, hφV, hmaps, ⟨v₀, hv₀, rfl⟩, hc,
    hinj⟩ := exists_continuousOn_injOn_comp h₁ h₂ hsub hx hxB
  obtain rfl : m₁ = m₂ := by omega
  -- By invariance of domain the image of `V` is a neighbourhood of `φ v₀` in `O ∩ B₂`.
  obtain ⟨P, hP, hxP, hPsub⟩ := mem_nhdsWithin.1
    (hV.image_mem_nhdsWithin_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin m₁))
      (F := EuclideanSpace ℝ (Fin m₁)) (hGc.mono (inter_subset_inter_right _ h₂.subset)) hGinj
      hmaps hc hinj rfl hv₀)
  exact ⟨P ∩ O, hP.inter hO, ⟨hxP, (hmaps hv₀).1⟩, fun y ⟨⟨hyP, hyO⟩, hyB⟩ ↦
    hφV.image_subset (hPsub ⟨hyP, hyO, hyB⟩)⟩

/-! ### Invariance of domain inside a manifold with boundary -/

/-- **Interior points are dense.** Every open neighbourhood `O` of a point of a manifold with
boundary `(Y, B)` contains a point of `Y \ B`. -/
theorem inter_diff_nonempty (h : IsManifoldBoundaryPair Y B n) {x : X} (hx : x ∈ Y) {O : Set X}
    (hO : IsOpen O) (hxO : x ∈ O) : ((O ∩ Y) \ B).Nonempty := by
  by_cases hxB : x ∉ B
  · exact ⟨x, ⟨hxO, hx⟩, hxB⟩
  rw [not_not] at hxB
  rcases (isManifoldBoundaryPair_iff.1 h).2 x hx with ⟨m, -, e, hxe, heB⟩ | ⟨m, -, e, hxe, heB⟩
  · exact (heB _ hxe hxB).elim
  -- The points of the half-space off the hyperplane `x₀ = 0` are dense, so one of them lies in
  -- the open set of points of the target whose preimage lies in `O`.
  have hopen := e.isOpen_inter_preimage_symm (hO.preimage continuous_subtypeVal)
  obtain ⟨p, ⟨hpt, hpO⟩, hp⟩ :=
    (ModelWithCorners.dense_interior_of_finiteDimensional (I := 𝓡∂ (m + 1))
      (M := EuclideanHalfSpace (m + 1))).inter_open_nonempty _ hopen
      ⟨e ⟨x, hx⟩, e.map_source hxe, by simpa [e.left_inv hxe] using hxO⟩
  rw [← ModelWithCorners.compl_boundary, boundary_euclideanHalfSpace] at hp
  refine ⟨e.symm p, ⟨hpO, (e.symm p).property⟩, fun hpB ↦ hp ?_⟩
  simpa [e.right_inv hpt] using (heB _ (e.map_target hpt)).1 hpB

/-- Charts of a manifold with boundary `(Y, B)` of dimension `n`, read on `X`: near every point of
`Y` there are coordinates `G : X → ℝⁿ`, continuous and injective on `O ∩ Y` for an open set `O`,
sending the points of `B` to non-interior points of the image of `O ∩ Y`. A boundary chart reads
`O ∩ Y` in the half-space and `B` in its boundary hyperplane. -/
private theorem exists_isOpen_continuousOn_injOn_notMem_interior
    (h : IsManifoldBoundaryPair Y B n) {x : X} (hx : x ∈ Y) :
    ∃ m : ℕ, (m : ℤ) = n ∧ ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ∃ G : X → EuclideanSpace ℝ (Fin m), ContinuousOn G (O ∩ Y) ∧ InjOn G (O ∩ Y) ∧
        ∀ y ∈ O ∩ B, G y ∉ interior (G '' (O ∩ Y)) := by
  rcases (isManifoldBoundaryPair_iff.1 h).2 x hx with
    ⟨m, hm, e, hxe, heB⟩ | ⟨m, hm, e, hxe, heB⟩
  · obtain ⟨O, hO, φ, hφc, hφ, hφinj⟩ :=
      e.continuousOn.exists_isOpen_continuousOn_eq e.open_source
    exact ⟨m, hm, O, hO, (hφ x hx).2.1 hxe, φ, hφc, hφinj e.injOn,
      fun y hy ↦ (heB _ ((hφ y (h.subset hy.2)).2.2 hy.1) hy.2).elim⟩
  · obtain ⟨O, hO, φ, hφc, hφ, hφinj⟩ :=
      e.continuousOn.exists_isOpen_continuousOn_eq e.open_source
    refine ⟨m + 1, by omega, O, hO, (hφ x hx).2.1 hxe, fun y ↦ (φ y).val,
      continuous_subtypeVal.comp_continuousOn hφc,
      Subtype.val_injective.comp_injOn (hφinj e.injOn), ?_⟩
    · rintro y ⟨hyO, hyB⟩ hint
      have hy := h.subset hyB
      -- The image lies in the closed half-space, whose interior is the open half `0 < x₀`.
      have hsub : (fun y ↦ (φ y).val) '' (O ∩ Y) ⊆ range (𝓡∂ (m + 1)) := by
        rintro _ ⟨z, -, rfl⟩
        exact ⟨φ z, modelWithCornersEuclideanHalfSpace_apply _⟩
      have hpos : 0 < (φ y).val 0 := by
        simpa [interior_range_modelWithCornersEuclideanHalfSpace] using interior_mono hsub hint
      rw [(hφ y hy).1] at hpos
      exact hpos.ne' ((heB _ ((hφ y hy).2.2 hyO)).1 hyB)

/-- **Invariance of domain into a chart.** Let `G` be coordinates of `(Y, B)` on `O ∩ Y` as in
`exists_isOpen_continuousOn_injOn_notMem_interior`, and let `φ` be a continuous injection of an
open subset `V` of a real normed space of the same dimension into `O ∩ Y`. Then `φ` sends `V`
off `B`, onto a neighbourhood in `Y` of each of its points. -/
private theorem notMem_and_image_mem_nhdsWithin {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} (hF : finrank ℝ F = m) {O : Set X} (hO : IsOpen O)
    {G : X → EuclideanSpace ℝ (Fin m)} (hGc : ContinuousOn G (O ∩ Y)) (hGinj : InjOn G (O ∩ Y))
    (hGB : ∀ y ∈ O ∩ B, G y ∉ interior (G '' (O ∩ Y))) {V : Set F} (hV : IsOpen V)
    {φ : F → X} (hφc : ContinuousOn φ V) (hφinj : InjOn φ V) (hφV : MapsTo φ V (O ∩ Y))
    {v : F} (hv : v ∈ V) : φ v ∉ B ∧ φ '' V ∈ 𝓝[Y] φ v := by
  -- By invariance of domain the image `W` of `V` in the chart is open, and `φ '' V` is a
  -- neighbourhood of `φ v` in `O ∩ Y`, so in `Y` since `O` is open.
  have hEF : finrank ℝ F = finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin, hF]
  have hW := hV.image_of_continuousOn_of_injOn (hGc.comp hφc hφV) (hGinj.comp hφinj hφV) hEF
  have hnhds : φ '' V ∈ 𝓝[Y] φ v := by
    rw [nhdsWithin_restrict Y (hφV hv).1 hO, inter_comm]
    exact hV.image_mem_nhdsWithin_of_continuousOn_of_injOn hGc hGinj hφV (hGc.comp hφc hφV)
      (hGinj.comp hφinj hφV) hEF hv
  have hWsub : (G ∘ φ) '' V ⊆ G '' (O ∩ Y) := by
    rw [image_comp]
    exact image_mono hφV.image_subset
  exact ⟨fun hB ↦ hGB _ ⟨(hφV hv).1, hB⟩ (interior_maximal hWsub hW ⟨v, hv, rfl⟩), hnhds⟩

/-- Let `(Y₁, B₁)` and `(Y₂, B₂)` be manifolds with boundary of dimensions `n₁` and `n₂`, and let
`x ∈ Y₁ \ B₁` be a point near which `Y₁` lies in `Y₂`. Then a continuous injection `φ` from an open
subset `V` of `ℝ^n₁` into `Y₁ \ B₁` through `x` lands in the domain `O₂ ∩ Y₂` of coordinates `G` of
`(Y₂, B₂)` as in `exists_isOpen_continuousOn_injOn_notMem_interior`. -/
private theorem exists_continuousOn_injOn_mapsTo_inter (h₁ : IsManifoldBoundaryPair Y₁ B₁ n₁)
    (h₂ : IsManifoldBoundaryPair Y₂ B₂ n₂) {x : X} (hx : x ∈ Y₁) (hxB : x ∉ B₁)
    (hY : Y₂ ∈ 𝓝[Y₁] x) :
    ∃ m₁ m₂ : ℕ, (m₁ : ℤ) = n₁ ∧ (m₂ : ℤ) = n₂ ∧ ∃ O₂ : Set X, IsOpen O₂ ∧
      ∃ G : X → EuclideanSpace ℝ (Fin m₂), ContinuousOn G (O₂ ∩ Y₂) ∧ InjOn G (O₂ ∩ Y₂) ∧
      (∀ y ∈ O₂ ∩ B₂, G y ∉ interior (G '' (O₂ ∩ Y₂))) ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin m₁)), IsOpen V ∧ ∃ φ : EuclideanSpace ℝ (Fin m₁) → X,
        ContinuousOn φ V ∧ InjOn φ V ∧ MapsTo φ V (Y₁ \ B₁) ∧ MapsTo φ V (O₂ ∩ Y₂) ∧
        x ∈ φ '' V := by
  obtain ⟨O, hO, hxO, hOY⟩ := mem_nhdsWithin.1 hY
  obtain ⟨m₂, hm₂, O₂, hO₂, hxO₂, G, hGc, hGinj, hGB⟩ :=
    exists_isOpen_continuousOn_injOn_notMem_interior h₂ (hOY ⟨hxO, hx⟩)
  obtain ⟨m₁, hm₁, V, hV, φ, hφc, hφinj, hφV, hxV⟩ :=
    h₁.exists_isOpen_continuousOn_injOn_mapsTo hx hxB (hO.inter hO₂) ⟨hxO, hxO₂⟩
  exact ⟨m₁, m₂, hm₁, hm₂, O₂, hO₂, G, hGc, hGinj, hGB, V, hV, φ, hφc, hφinj,
    fun w hw ↦ ⟨(hφV hw).1.1, (hφV hw).2⟩,
    fun w hw ↦ ⟨(hφV hw).1.2.2, hOY ⟨(hφV hw).1.2.1, (hφV hw).1.1⟩⟩, hxV⟩

/-- **Invariance of dimension for manifolds with boundary.** Let `(Y₁, B₁)` and `(Y₂, B₂)` be
manifolds with boundary of dimensions `n₁` and `n₂`. If `Y₂` is a neighbourhood in `Y₁` of a point
of `Y₁`, then `n₁ ≤ n₂`. -/
theorem le_of_mem_nhdsWithin (h₁ : IsManifoldBoundaryPair Y₁ B₁ n₁)
    (h₂ : IsManifoldBoundaryPair Y₂ B₂ n₂) {x : X} (hx : x ∈ Y₁) (hY : Y₂ ∈ 𝓝[Y₁] x) :
    n₁ ≤ n₂ := by
  obtain ⟨O, hO, hxO, hOY⟩ := mem_nhdsWithin.1 hY
  -- Read a continuous injection from an open subset of `ℝ^n₁` through an interior point `y` of
  -- `Y₁` near `x` in a chart of `Y₂` at `y`.
  obtain ⟨y, ⟨hyO, hy⟩, hyB⟩ := h₁.inter_diff_nonempty hx hO hxO
  obtain ⟨m₁, m₂, rfl, rfl, O₂, -, G, hGc, hGinj, -, V, hV, φ, hφc, hφinj, -, hmaps, ⟨v, hv, -⟩⟩ :=
    exists_continuousOn_injOn_mapsTo_inter h₁ h₂ hy hyB (mem_nhdsWithin.2 ⟨O, hO, hyO, hOY⟩)
  have hle := hV.finrank_le_of_continuousOn_of_injOn ⟨v, hv⟩ (hGc.comp hφc hmaps)
    (hGinj.comp hφinj hmaps)
  simp only [finrank_euclideanSpace_fin] at hle
  exact_mod_cast hle

/-- **Interior points of a manifold of the same dimension.** Let `(Y₁, B₁)` and `(Y₂, B₂)` be
manifolds with boundary of the same dimension `n`, and let `x ∈ Y₁ \ B₁` be a point near which `Y₁`
lies in `Y₂`. Then `x` is not a boundary point of `Y₂`, and `Y₁ \ B₁` is a neighbourhood of `x` in
`Y₂`. -/
theorem notMem_and_diff_mem_nhdsWithin (h₁ : IsManifoldBoundaryPair Y₁ B₁ n)
    (h₂ : IsManifoldBoundaryPair Y₂ B₂ n) {x : X} (hx : x ∈ Y₁) (hxB : x ∉ B₁)
    (hY : Y₂ ∈ 𝓝[Y₁] x) : x ∉ B₂ ∧ Y₁ \ B₁ ∈ 𝓝[Y₂] x := by
  obtain ⟨m₁, m₂, hm₁, hm₂, O₂, hO₂, G, hGc, hGinj, hGB, V, hV, φ, hφc, hφinj, hφV, hmaps,
    ⟨v, hv, rfl⟩⟩ := exists_continuousOn_injOn_mapsTo_inter h₁ h₂ hx hxB hY
  obtain rfl : m₁ = m₂ := by omega
  obtain ⟨hB, hnhds⟩ := notMem_and_image_mem_nhdsWithin finrank_euclideanSpace_fin hO₂ hGc
    hGinj hGB hV hφc hφinj hmaps hv
  exact ⟨hB, Filter.mem_of_superset hnhds hφV.image_subset⟩

/-- Coordinates of a boundary chart of a manifold with boundary `(Y, B)`, split into the hyperplane
`ℝᵐ` and the normal line: maps `inv : ℝᵐ × ℝ → X` and `coord : X → ℝᵐ × ℝ`, continuous on an open
set `dom` of `ℝᵐ × ℝ` and on `nbhd ∩ Y` for an open set `nbhd` of `X`, inverse to each other between
`dom ∩ {a ≥ 0}` and `nbhd ∩ Y`, and reading `B` as the points of normal coordinate `0`. On `a < 0`
the map `inv` folds the normal coordinate to `0`, so that `dom` is open in `ℝᵐ × ℝ`. -/
private structure BoundaryCoord (Y B : Set X) (m : ℕ) where
  nbhd : Set X
  isOpen_nbhd : IsOpen nbhd
  dom : Set (EuclideanSpace ℝ (Fin m) × ℝ)
  isOpen_dom : IsOpen dom
  inv : EuclideanSpace ℝ (Fin m) × ℝ → X
  coord : X → EuclideanSpace ℝ (Fin m) × ℝ
  continuousOn_inv : ContinuousOn inv dom
  mapsTo_inv : MapsTo inv dom (nbhd ∩ Y)
  continuousOn_coord : ContinuousOn coord (nbhd ∩ Y)
  coord_inv : ∀ p ∈ dom, 0 ≤ p.2 → coord (inv p) = p
  inv_coord : ∀ y ∈ nbhd ∩ Y, coord y ∈ dom ∧ inv (coord y) = y
  mem_iff : ∀ y ∈ nbhd ∩ Y, (y ∈ B ↔ (coord y).2 = 0)

/-- Every boundary point of a manifold with boundary `(Y, B)` of dimension `n` has boundary
coordinates, with `n = m + 1`. -/
private theorem exists_boundaryCoord (h : IsManifoldBoundaryPair Y B n) {x : X} (hx : x ∈ B) :
    ∃ m : ℕ, (m + 1 : ℤ) = n ∧ ∃ c : BoundaryCoord Y B m, x ∈ c.nbhd := by
  have hxY := h.subset hx
  rcases (isManifoldBoundaryPair_iff.1 h).2 x hxY with
    ⟨m, -, e, hxe, heB⟩ | ⟨m, hm, e, hxe, heB⟩
  · exact (heB _ hxe hx).elim
  obtain ⟨O, hO, φ, hφc, hφ, -⟩ := e.continuousOn.exists_isOpen_continuousOn_eq e.open_source
  -- `q (u, a)` is the point of the half-space with coordinates `u` along the hyperplane and normal
  -- coordinate `max a 0`.
  let q : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanHalfSpace (m + 1) :=
    fun p ↦ ⟨euclideanHalfSpaceBoundaryNormalEquiv m (p.1, max p.2 0), by simp⟩
  have hq : Continuous q := ((euclideanHalfSpaceBoundaryNormalEquiv m).continuous.comp
    (continuous_fst.prodMk (continuous_snd.max continuous_const))).subtype_mk _
  have hqP (z : EuclideanHalfSpace (m + 1)) :
      q ((euclideanHalfSpaceBoundaryNormalEquiv m).symm z.val) = z := by
    have hz : 0 ≤ ((euclideanHalfSpaceBoundaryNormalEquiv m).symm z.val).2 := by
      simpa using z.property
    exact Subtype.ext (by simp only [q, max_eq_left hz, Prod.mk.eta,
      ContinuousLinearEquiv.apply_symm_apply])
  refine ⟨m, hm,
    { nbhd := O
      isOpen_nbhd := hO
      dom := q ⁻¹' e.target
      isOpen_dom := e.open_target.preimage hq
      inv := fun p ↦ (e.symm (q p) : X)
      coord := fun y ↦ (euclideanHalfSpaceBoundaryNormalEquiv m).symm (φ y).val
      continuousOn_inv := continuous_subtypeVal.comp_continuousOn
        (e.continuousOn_symm.comp hq.continuousOn fun _ hp ↦ hp)
      mapsTo_inv := fun p hp ↦
        ⟨(hφ _ (e.symm (q p)).property).2.1 (e.map_target hp), (e.symm (q p)).property⟩
      continuousOn_coord :=
        (euclideanHalfSpaceBoundaryNormalEquiv m).symm.continuous.comp_continuousOn
          (continuous_subtypeVal.comp_continuousOn hφc)
      coord_inv := fun p hp hp0 ↦ by
        -- On `a ≥ 0` the fold `q` is the identity, and `φ` reads `e` back.
        dsimp only
        rw [(hφ _ (e.symm (q p)).property).1, Subtype.coe_eta, e.right_inv hp]
        simp [q, max_eq_left hp0]
      inv_coord := fun y hy ↦ by
        -- `q` undoes the splitting of a point of the half-space, and `e.symm` undoes `e`.
        have hsrc := (hφ y hy.2).2.2 hy.1
        dsimp only
        rw [(hφ y hy.2).1, mem_preimage, hqP, e.left_inv hsrc]
        exact ⟨e.map_source hsrc, rfl⟩
      mem_iff := fun y hy ↦ by
        -- `e` reads `B` as the points with `x₀ = 0`, the normal coordinate.
        dsimp only
        rw [heB _ ((hφ y hy.2).2.2 hy.1), (hφ y hy.2).1]
        simp }, (hφ x hxY).2.1 hxe⟩

namespace BoundaryCoord

variable {m : ℕ}

/-- The boundary coordinates, in the chart `c₂`, of the boundary point of `c₁` with boundary
coordinates `u`. -/
private def transition (c₁ : BoundaryCoord Y₁ B₁ m) (c₂ : BoundaryCoord Y₂ B₂ m)
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (c₂.coord (c₁.inv (u, 0))).1

/-- The boundary coordinates `u` of `c₁` whose boundary point lies in `O` and in the chart `c₂`. -/
private def transitionDomain (c₁ : BoundaryCoord Y₁ B₁ m) (c₂ : BoundaryCoord Y₂ B₂ m)
    (O : Set X) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | (u, (0 : ℝ)) ∈ c₁.dom} ∩ (fun u ↦ c₁.inv (u, 0)) ⁻¹' (O ∩ c₂.nbhd)

/-- The reflection `(u, a) ↦ (k u, -a)` of the coordinates of `c₁` into those of `c₂`, for the
transition `k` along the common boundary. -/
private def reflect (c₁ : BoundaryCoord Y₁ B₁ m) (c₂ : BoundaryCoord Y₂ B₂ m)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) : EuclideanSpace ℝ (Fin m) × ℝ :=
  (c₁.transition c₂ p.1, -p.2)

/-- The coordinates at which the two charts are glued. -/
private def glueDomain (c₁ : BoundaryCoord Y₁ B₁ m) (c₂ : BoundaryCoord Y₂ B₂ m) (O : Set X) :
    Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
  Prod.fst ⁻¹' c₁.transitionDomain c₂ O ∩ c₁.dom ∩ c₁.reflect c₂ ⁻¹' c₂.dom

/-- Membership in the transition domain: the boundary coordinates `u` lie in the domain of `c₁`,
and the boundary point of `c₁` they give lies in `O` and in the chart `c₂`. -/
private theorem mem_transitionDomain {c₁ : BoundaryCoord Y₁ B₁ m}
    {c₂ : BoundaryCoord Y₂ B₂ m} {O : Set X} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ c₁.transitionDomain c₂ O ↔
      (u, (0 : ℝ)) ∈ c₁.dom ∧ c₁.inv (u, 0) ∈ O ∧ c₁.inv (u, 0) ∈ c₂.nbhd :=
  Iff.rfl

private theorem mk_zero_mem_dom {c₁ : BoundaryCoord Y₁ B₁ m}
    {c₂ : BoundaryCoord Y₂ B₂ m} {O : Set X} {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ c₁.transitionDomain c₂ O) : (u, (0 : ℝ)) ∈ c₁.dom :=
  (mem_transitionDomain.1 hu).1

/-- Membership in the glue domain: the hyperplane coordinates lie in the transition domain, the
point lies in the domain of `c₁`, and its reflection in the domain of `c₂`. -/
private theorem mem_glueDomain {c₁ : BoundaryCoord Y₁ B₁ m}
    {c₂ : BoundaryCoord Y₂ B₂ m} {O : Set X} {p : EuclideanSpace ℝ (Fin m) × ℝ} :
    p ∈ c₁.glueDomain c₂ O ↔
      p.1 ∈ c₁.transitionDomain c₂ O ∧ p ∈ c₁.dom ∧ c₁.reflect c₂ p ∈ c₂.dom :=
  and_assoc

private theorem fst_mem_transitionDomain {c₁ : BoundaryCoord Y₁ B₁ m}
    {c₂ : BoundaryCoord Y₂ B₂ m} {O : Set X} {p : EuclideanSpace ℝ (Fin m) × ℝ}
    (hp : p ∈ c₁.glueDomain c₂ O) : p.1 ∈ c₁.transitionDomain c₂ O :=
  (mem_glueDomain.1 hp).1

private theorem mem_dom_of_mem_glueDomain {c₁ : BoundaryCoord Y₁ B₁ m}
    {c₂ : BoundaryCoord Y₂ B₂ m} {O : Set X} {p : EuclideanSpace ℝ (Fin m) × ℝ}
    (hp : p ∈ c₁.glueDomain c₂ O) : p ∈ c₁.dom :=
  (mem_glueDomain.1 hp).2.1

private theorem reflect_mem_dom {c₁ : BoundaryCoord Y₁ B₁ m}
    {c₂ : BoundaryCoord Y₂ B₂ m} {O : Set X} {p : EuclideanSpace ℝ (Fin m) × ℝ}
    (hp : p ∈ c₁.glueDomain c₂ O) : c₁.reflect c₂ p ∈ c₂.dom :=
  (mem_glueDomain.1 hp).2.2

/-- The glued map: `c₁.inv` on `a ≥ 0`, and `c₂.inv` through the reflection on `a < 0`. -/
private noncomputable def glue (c₁ : BoundaryCoord Y₁ B₁ m) (c₂ : BoundaryCoord Y₂ B₂ m)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) : X :=
  if 0 ≤ p.2 then c₁.inv p else c₂.inv (c₁.reflect c₂ p)

/-- On an open set `O` where `B₁ = B₂`, the boundary point of `c₁` with boundary coordinates
`u` lies in `B₁` and in the chart `c₂`, which reads it at `(k u, 0)`. -/
private theorem inv_transition {c₁ : BoundaryCoord Y₁ B₁ m}
    {c₂ : BoundaryCoord Y₂ B₂ m} {O : Set X} (h₂ : B₂ ⊆ Y₂) (hOB : ∀ y ∈ O, y ∈ B₁ ↔ y ∈ B₂)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ c₁.transitionDomain c₂ O) :
    c₁.inv (u, 0) ∈ B₁ ∧ c₁.inv (u, 0) ∈ c₂.nbhd ∩ Y₂ ∧
      c₂.coord (c₁.inv (u, 0)) = (c₁.transition c₂ u, 0) ∧
      c₂.inv (c₁.transition c₂ u, 0) = c₁.inv (u, 0) := by
  obtain ⟨hdom, hO, hnbhd⟩ := mem_transitionDomain.1 hu
  have hB₁ : c₁.inv (u, 0) ∈ B₁ :=
    (c₁.mem_iff _ (c₁.mapsTo_inv hdom)).2 (congrArg Prod.snd (c₁.coord_inv _ hdom le_rfl))
  have hB₂ := (hOB _ hO).1 hB₁
  have hY : c₁.inv (u, 0) ∈ c₂.nbhd ∩ Y₂ := ⟨hnbhd, h₂ hB₂⟩
  have hc : c₂.coord (c₁.inv (u, 0)) = (c₁.transition c₂ u, 0) :=
    Prod.ext rfl ((c₂.mem_iff _ hY).1 hB₂)
  exact ⟨hB₁, hY, hc, by rw [← hc]; exact (c₂.inv_coord _ hY).2⟩

private theorem continuousOn_reflect {c₁ : BoundaryCoord Y₁ B₁ m}
    {c₂ : BoundaryCoord Y₂ B₂ m} {O : Set X} (h₂ : B₂ ⊆ Y₂) (hOB : ∀ y ∈ O, y ∈ B₁ ↔ y ∈ B₂) :
    ContinuousOn (c₁.reflect c₂) (Prod.fst ⁻¹' c₁.transitionDomain c₂ O) := by
  have hi : Continuous fun u : EuclideanSpace ℝ (Fin m) ↦ (u, (0 : ℝ)) :=
    continuous_id.prodMk continuous_const
  have hk : ContinuousOn (c₁.transition c₂) (c₁.transitionDomain c₂ O) :=
    continuous_fst.comp_continuousOn (c₂.continuousOn_coord.comp
      (c₁.continuousOn_inv.comp hi.continuousOn fun _ hu ↦ mk_zero_mem_dom hu) fun _ hu ↦
        (inv_transition h₂ hOB hu).2.1)
  exact (hk.comp continuous_fst.continuousOn fun _ hp ↦ hp).prodMk continuous_snd.neg.continuousOn

private theorem isOpen_glueDomain (c₁ : BoundaryCoord Y₁ B₁ m)
    {c₂ : BoundaryCoord Y₂ B₂ m} {O : Set X} (h₂ : B₂ ⊆ Y₂) (hOB : ∀ y ∈ O, y ∈ B₁ ↔ y ∈ B₂)
    (hO : IsOpen O) : IsOpen (c₁.glueDomain c₂ O) := by
  have hi : Continuous fun u : EuclideanSpace ℝ (Fin m) ↦ (u, (0 : ℝ)) :=
    continuous_id.prodMk continuous_const
  have hD₀ : IsOpen (c₁.transitionDomain c₂ O) :=
    (c₁.continuousOn_inv.comp hi.continuousOn fun _ hu ↦ hu).isOpen_inter_preimage
      (c₁.isOpen_dom.preimage hi) (hO.inter c₂.isOpen_nbhd)
  exact ((continuousOn_reflect h₂ hOB).mono inter_subset_left).isOpen_inter_preimage
    ((hD₀.preimage continuous_fst).inter c₁.isOpen_dom) c₂.isOpen_dom

private theorem continuousOn_glue (c₁ : BoundaryCoord Y₁ B₁ m)
    {c₂ : BoundaryCoord Y₂ B₂ m} {O : Set X} (h₂ : B₂ ⊆ Y₂) (hOB : ∀ y ∈ O, y ∈ B₁ ↔ y ∈ B₂) :
    ContinuousOn (c₁.glue c₂) (c₁.glueDomain c₂ O) := by
  have hκ : ContinuousOn (c₁.reflect c₂) (c₁.glueDomain c₂ O) :=
    (continuousOn_reflect h₂ hOB).mono fun _ hp ↦ fst_mem_transitionDomain hp
  have hg : ContinuousOn (fun p ↦ c₂.inv (c₁.reflect c₂ p)) (c₁.glueDomain c₂ O) :=
    c₂.continuousOn_inv.comp hκ fun _ hp ↦ reflect_mem_dom hp
  refine ContinuousOn.if (fun p hp ↦ ?_)
    (c₁.continuousOn_inv.mono fun p hp ↦ mem_dom_of_mem_glueDomain hp.1)
    (hg.mono fun p hp ↦ hp.1)
  -- Along `a = 0` both pieces are the boundary point of `c₁`.
  obtain ⟨u, a⟩ := p
  obtain rfl : a = 0 :=
    (frontier_le_subset_eq (f := fun _ ↦ (0 : ℝ)) (g := Prod.snd) continuous_const
      continuous_snd hp.2).symm
  simp only [reflect, neg_zero]
  exact (inv_transition h₂ hOB (fst_mem_transitionDomain hp.1)).2.2.2.symm

/-- The glued map is injective: each piece is the inverse of a chart, the two pieces agree along
the common boundary, and otherwise the first takes values in `Y₁ \ B₁` or in `B₁ = B₂`, the second
in `Y₂ \ B₂`. -/
private theorem injOn_glue (c₁ : BoundaryCoord Y₁ B₁ m)
    {c₂ : BoundaryCoord Y₂ B₂ m} {O : Set X} (h₂ : B₂ ⊆ Y₂) (hOB : ∀ y ∈ O, y ∈ B₁ ↔ y ∈ B₂)
    (hdisj : Disjoint (Y₁ \ B₁) (Y₂ \ B₂)) : InjOn (c₁.glue c₂) (c₁.glueDomain c₂ O) := by
  have hreflect {p} (hp : p ∈ c₁.glueDomain c₂ O) (hp0 : ¬0 ≤ p.2) :
      c₂.coord (c₂.inv (c₁.reflect c₂ p)) = c₁.reflect c₂ p :=
    c₂.coord_inv _ (reflect_mem_dom hp) <| by
      simp only [reflect, Left.nonneg_neg_iff]
      exact (not_le.1 hp0).le
  have hmixed {p p'} (hp : p ∈ c₁.glueDomain c₂ O) (h0 : 0 ≤ p.2) (hp' : p' ∈ c₁.glueDomain c₂ O)
      (h0' : ¬0 ≤ p'.2) (he : c₁.inv p = c₂.inv (c₁.reflect c₂ p')) : False := by
    have hz₂ := c₂.mapsTo_inv (reflect_mem_dom hp')
    have hzB₂ : c₂.inv (c₁.reflect c₂ p') ∉ B₂ := fun hB ↦ h0' <| by
      have := (c₂.mem_iff _ hz₂).1 hB
      rw [hreflect hp' h0'] at this
      simp only [reflect, neg_eq_zero] at this
      exact this.ge
    have hz₁ := c₁.mapsTo_inv (mem_dom_of_mem_glueDomain hp)
    rcases h0.lt_or_eq with hpos | hzero
    · have hzB₁ : c₁.inv p ∉ B₁ := fun hB ↦ by
        have := (c₁.mem_iff _ hz₁).1 hB
        rw [c₁.coord_inv p (mem_dom_of_mem_glueDomain hp) h0] at this
        exact hpos.ne' this
      exact disjoint_left.1 hdisj ⟨hz₁.2, hzB₁⟩ (he ▸ ⟨hz₂.2, hzB₂⟩)
    · have hB₂ : c₁.inv p ∈ B₂ := by
        rw [show p = (p.1, 0) from Prod.ext rfl hzero.symm]
        have hu := fst_mem_transitionDomain hp
        exact (hOB _ (mem_transitionDomain.1 hu).2.1).1 (inv_transition h₂ hOB hu).1
      exact hzB₂ (he ▸ hB₂)
  intro p hp p' hp' hpp'
  by_cases h0 : 0 ≤ p.2 <;> by_cases h0' : 0 ≤ p'.2 <;>
    simp only [glue, h0, h0', ite_true, ite_false] at hpp'
  · rw [← c₁.coord_inv p (mem_dom_of_mem_glueDomain hp) h0,
      ← c₁.coord_inv p' (mem_dom_of_mem_glueDomain hp') h0', hpp']
  · exact (hmixed hp h0 hp' h0' hpp').elim
  · exact (hmixed hp' h0' hp h0 hpp'.symm).elim
  · -- The reflected coordinates agree, and the transition is injective, since the boundary
    -- points `c₁.inv (u, 0)` determine `u`.
    have hκ : c₁.reflect c₂ p = c₁.reflect c₂ p' := by
      rw [← hreflect hp h0, ← hreflect hp' h0', hpp']
    have hbb : c₁.inv (p.1, 0) = c₁.inv (p'.1, 0) := by
      rw [← (inv_transition h₂ hOB (fst_mem_transitionDomain hp)).2.2.2,
        ← (inv_transition h₂ hOB (fst_mem_transitionDomain hp')).2.2.2]
      exact congrArg (fun q ↦ c₂.inv (q.1, 0)) hκ
    have h1 : (p.1, (0 : ℝ)) = (p'.1, 0) := by
      rw [← c₁.coord_inv _ (mk_zero_mem_dom (fst_mem_transitionDomain hp)) le_rfl,
        ← c₁.coord_inv _ (mk_zero_mem_dom (fst_mem_transitionDomain hp')) le_rfl, hbb]
    exact Prod.ext (Prod.mk.inj h1).1 (neg_injective (congrArg Prod.snd hκ))

end BoundaryCoord

/-- **Gluing two half-spaces along their common boundary.** Let `(Y₁, B₁)` and `(Y₂, B₂)` be
manifolds with boundary of dimension `n` with disjoint interiors, and let `x ∈ B₁` be a point near
which `B₁ = B₂`. Then a continuous injection `F` from an open subset of `ℝ^(n - 1) × ℝ` into
`Y₁ ∪ Y₂` passes through `x`: on `a ≥ 0` it is the inverse of a boundary chart of `Y₁`, and on
`a < 0` that of a boundary chart of `Y₂`, matched along the common boundary. -/
private theorem exists_continuousOn_injOn_mapsTo_union (h₁ : IsManifoldBoundaryPair Y₁ B₁ n)
    (h₂ : IsManifoldBoundaryPair Y₂ B₂ n) (hdisj : Disjoint (Y₁ \ B₁) (Y₂ \ B₂)) {x : X}
    (hx : x ∈ B₁) (hB : B₁ =ᶠ[𝓝 x] B₂) :
    ∃ m : ℕ, (m + 1 : ℤ) = n ∧ ∃ D : Set (EuclideanSpace ℝ (Fin m) × ℝ), IsOpen D ∧
      ∃ F : EuclideanSpace ℝ (Fin m) × ℝ → X, ContinuousOn F D ∧ InjOn F D ∧
        MapsTo F D (Y₁ ∪ Y₂) ∧ x ∈ F '' D := by
  obtain ⟨O, hOB, hO, hxO⟩ := mem_nhds_iff.1 (Filter.eventuallyEqSet_iff.1 hB)
  have hx₂ : x ∈ B₂ := (hOB hxO).1 hx
  obtain ⟨m, hm, c₁, hxc₁⟩ := exists_boundaryCoord h₁ hx
  obtain ⟨m', hm', c₂, hxc₂⟩ := exists_boundaryCoord h₂ hx₂
  obtain rfl : m = m' := by omega
  refine ⟨m, hm, c₁.glueDomain c₂ O, c₁.isOpen_glueDomain h₂.subset hOB hO, c₁.glue c₂,
    c₁.continuousOn_glue h₂.subset hOB, c₁.injOn_glue h₂.subset hOB hdisj, fun p hp ↦ ?_, ?_⟩
  · by_cases h0 : 0 ≤ p.2
    · exact .inl (by simpa [BoundaryCoord.glue, h0] using
        (c₁.mapsTo_inv (BoundaryCoord.mem_dom_of_mem_glueDomain hp)).2)
    · exact .inr (by simpa [BoundaryCoord.glue, h0] using
        (c₂.mapsTo_inv (BoundaryCoord.reflect_mem_dom hp)).2)
  -- `x` is the image of its coordinates in `c₁`, which lie on the hyperplane.
  have hxY₁ : x ∈ c₁.nbhd ∩ Y₁ := ⟨hxc₁, h₁.subset hx⟩
  have hx0 : (c₁.coord x).2 = 0 := (c₁.mem_iff _ hxY₁).1 hx
  have hP₁x : c₁.coord x = ((c₁.coord x).1, 0) := Prod.ext rfl hx0
  have hbx : c₁.inv ((c₁.coord x).1, 0) = x := by
    rw [← hP₁x]
    exact (c₁.inv_coord x hxY₁).2
  have hu₀ : (c₁.coord x).1 ∈ c₁.transitionDomain c₂ O := by
    rw [BoundaryCoord.mem_transitionDomain, hbx, ← hP₁x]
    exact ⟨(c₁.inv_coord x hxY₁).1, hxO, hxc₂⟩
  have hκx : c₁.reflect c₂ (c₁.coord x) = c₂.coord x := calc
    c₁.reflect c₂ (c₁.coord x) = (c₁.transition c₂ (c₁.coord x).1, 0) :=
      Prod.ext rfl (by simp [BoundaryCoord.reflect, hx0])
    _ = c₂.coord (c₁.inv ((c₁.coord x).1, 0)) :=
      (BoundaryCoord.inv_transition h₂.subset hOB hu₀).2.2.1.symm
    _ = c₂.coord x := by rw [hbx]
  refine ⟨c₁.coord x, BoundaryCoord.mem_glueDomain.2 ⟨hu₀, (c₁.inv_coord x hxY₁).1, ?_⟩, ?_⟩
  · rw [hκx]
    exact (c₂.inv_coord x ⟨hxc₂, h₂.subset hx₂⟩).1
  · simp only [BoundaryCoord.glue, hx0, le_refl, ite_true]
    exact (c₁.inv_coord x hxY₁).2

/-- **Two manifolds glued along a common boundary.** Let `(Y₁, B₁)`, `(Y₂, B₂)` and `(Y, B)` be
manifolds with boundary of the same dimension `n`, where `Y₁` and `Y₂` have disjoint interiors
`Y₁ \ B₁` and `Y₂ \ B₂`, and let `x ∈ B₁` be a point near which `B₁ = B₂` and `Y₁ ∪ Y₂` lies in
`Y`. Then `x` is not a boundary point of `Y`, and `Y₁ ∪ Y₂` is a neighbourhood of `x` in `Y`. -/
theorem notMem_and_union_mem_nhdsWithin (h : IsManifoldBoundaryPair Y B n)
    (h₁ : IsManifoldBoundaryPair Y₁ B₁ n) (h₂ : IsManifoldBoundaryPair Y₂ B₂ n)
    (hdisj : Disjoint (Y₁ \ B₁) (Y₂ \ B₂)) {x : X} (hx : x ∈ B₁) (hB : B₁ =ᶠ[𝓝 x] B₂)
    (hY : Y ∈ 𝓝[Y₁ ∪ Y₂] x) : x ∉ B ∧ Y₁ ∪ Y₂ ∈ 𝓝[Y] x := by
  obtain ⟨O', hO', hxO', hO'Y⟩ := mem_nhdsWithin.1 hY
  obtain ⟨m, hm, D, hD, F, hFc, hFinj, hFD, p, hp, rfl⟩ :=
    exists_continuousOn_injOn_mapsTo_union h₁ h₂ hdisj hx hB
  obtain ⟨m', hm', O, hO, hxO, G, hGc, hGinj, hGB⟩ :=
    exists_isOpen_continuousOn_injOn_notMem_interior h (hO'Y ⟨hxO', .inl (h₁.subset hx)⟩)
  -- Restrict the glued injection to the points it sends into `O ∩ O'`, where it lands in `Y`.
  have hmaps : MapsTo F (D ∩ F ⁻¹' (O ∩ O')) (O ∩ Y) := fun q hq ↦
    ⟨hq.2.1, hO'Y ⟨hq.2.2, hFD hq.1⟩⟩
  obtain ⟨hFB, hnhds⟩ := notMem_and_image_mem_nhdsWithin
    (by rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]; omega) hO hGc
    hGinj hGB (hFc.isOpen_inter_preimage hD (hO.inter hO')) (hFc.mono inter_subset_left)
    (hFinj.mono inter_subset_left) hmaps ⟨hp, hxO, hxO'⟩
  exact ⟨hFB, Filter.mem_of_superset hnhds ((image_mono inter_subset_left).trans hFD.image_subset)⟩

end IsManifoldBoundaryPair

/-! ### Dimensions of the strata of a cell-like stratification -/

namespace IsCellLikeOn

variable {S : Type*} {σ : X → S} {U : Set X} {dim : S → ℤ} {x : X} {t : S}

section Preorder

variable [Preorder S]

omit [TopologicalSpace X] in
/-- The interior of the closed stratum of `s` lies in the boundary of the closed stratum of every
`t > s`. -/
private theorem diff_subset_of_lt {s : S} (hst : s < t) :
    (U ∩ σ ⁻¹' Iic s) \ (U ∩ σ ⁻¹' Iio s) ⊆ U ∩ σ ⁻¹' Iio t :=
  fun _ hy ↦ ⟨hy.1.1, lt_of_le_of_lt hy.1.2 hst⟩

/-- **The dimension increases strictly along the strata above a point.** In a cell-like
stratification on `U`, if `x ∈ U` and `σ x < t` then `dim (σ x) < dim t`. -/
theorem dim_lt_of_lt (h : IsCellLikeOn σ U dim) (hx : x ∈ U) (ht : σ x < t) :
    dim (σ x) < dim t :=
  (isCellLikeOn_iff.1 h (σ x)).lt_of_diff_subset (isCellLikeOn_iff.1 h t) (diff_subset_of_lt ht)
    ⟨hx, mem_Iic.2 le_rfl⟩ fun hx' ↦ lt_irrefl _ hx'.2

end Preorder

section PartialOrder

variable [PartialOrder S]

omit [TopologicalSpace X] in
/-- A point of the closed stratum of `s` off its boundary lies in the open stratum of `s`. -/
private theorem eq_of_mem_diff {s : S} {y : X} (hy : y ∈ (U ∩ σ ⁻¹' Iic s) \ (U ∩ σ ⁻¹' Iio s)) :
    σ y = s :=
  (mem_Iic.1 hy.1.2).eq_of_not_lt fun hlt ↦ hy.2 ⟨hy.1.1, hlt⟩

/-- In a cell-like stratification on `U`, if `x ∈ U` and `σ x ≤ t` then `dim (σ x) ≤ dim t`. -/
theorem dim_le_of_le (h : IsCellLikeOn σ U dim) (hx : x ∈ U) (ht : σ x ≤ t) :
    dim (σ x) ≤ dim t := by
  rcases ht.lt_or_eq with ht | rfl
  · exact (h.dim_lt_of_lt hx ht).le
  · exact le_rfl

/-- **Points of top dimension lie in the open stratum.** In a cell-like stratification on `U`, a
point `x ∈ U` of the closed stratum of `t` whose stratum has dimension at least `dim t` lies in the
open stratum of `t`. -/
theorem eq_of_le_of_dim_le (h : IsCellLikeOn σ U dim) (hx : x ∈ U) (ht : σ x ≤ t)
    (hdim : dim t ≤ dim (σ x)) : σ x = t :=
  ht.eq_of_not_lt fun hlt ↦ (h.dim_lt_of_lt hx hlt).not_ge hdim

/-- **Codimension-one strata fill the boundary locally.** In a cell-like stratification on `U`, let
`x ∈ U` with `σ x < t` and `dim t = dim (σ x) + 1`. Then near `x` the boundary `U ∩ X^<t` of the
closed stratum of `t` is the stratum of `x`: some open neighbourhood `O` of `x` has
`O ∩ U ∩ X^<t ⊆ σ⁻¹{σ x}`. -/
theorem exists_isOpen_inter_subset_of_dim_eq_add_one (h : IsCellLikeOn σ U dim) (hx : x ∈ U)
    (ht : σ x < t) (hdim : dim t = dim (σ x) + 1) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ∩ (U ∩ σ ⁻¹' Iio t) ⊆ σ ⁻¹' {σ x} := by
  obtain ⟨O, hO, hxO, hsub⟩ := (isCellLikeOn_iff.1 h (σ x)).exists_isOpen_inter_subset_diff
    (isCellLikeOn_iff.1 h t) (diff_subset_of_lt ht) ⟨hx, mem_Iic.2 le_rfl⟩
    (fun hx' ↦ lt_irrefl _ hx'.2) hdim.symm
  refine ⟨O, hO, hxO, fun y hy ↦ ?_⟩
  exact eq_of_mem_diff (hsub hy)

end PartialOrder

/-! ### Top strata and codimension-one faces inside a manifold with boundary -/

section Ambient

variable {B : Set X} {n : ℤ}

/-- In a cell-like stratification on a manifold with boundary `(U, B)` of dimension `n`, every
stratum above a point of `U` has dimension at most `n`. -/
theorem dim_le_of_isManifoldBoundaryPair [Preorder S] (h : IsCellLikeOn σ U dim)
    (hU : IsManifoldBoundaryPair U B n) (hx : x ∈ U) (ht : σ x ≤ t) : dim t ≤ n :=
  (isCellLikeOn_iff.1 h t).le_of_mem_nhdsWithin hU ⟨hx, ht⟩
    (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left)

/-- In a cell-like stratification on a manifold with boundary `(U, B)` of dimension `n`, a stratum
of dimension `n - 1` lies only below strata of dimension `n`. -/
theorem dim_eq_of_lt [Preorder S] (h : IsCellLikeOn σ U dim) (hU : IsManifoldBoundaryPair U B n)
    (hx : x ∈ U) (hdim : dim (σ x) + 1 = n) (ht : σ x < t) : dim t = n :=
  le_antisymm (h.dim_le_of_isManifoldBoundaryPair hU hx ht.le)
    (hdim ▸ h.dim_lt_of_lt hx ht)

/-- In a cell-like stratification on a manifold with boundary `(U, B)` of dimension `n`, let the
stratum of `x ∈ U` have dimension `n`. Then its closed stratum is a manifold of dimension `n` in `U`
with `x` interior to it: `x ∉ B`, and the points of `U` in the stratum of `x` form a neighbourhood
of `x` in `U`. -/
private theorem notMem_and_diff_mem_nhdsWithin_of_dim_eq [Preorder S] (h : IsCellLikeOn σ U dim)
    (hU : IsManifoldBoundaryPair U B n) (hx : x ∈ U) (hdim : dim (σ x) = n) :
    x ∉ B ∧ (U ∩ σ ⁻¹' Iic (σ x)) \ (U ∩ σ ⁻¹' Iio (σ x)) ∈ 𝓝[U] x :=
  (hdim ▸ isCellLikeOn_iff.1 h (σ x)).notMem_and_diff_mem_nhdsWithin hU ⟨hx, le_rfl⟩
    (fun hx' ↦ lt_irrefl _ hx'.2)
    (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left)

/-- **Top strata miss the boundary.** In a cell-like stratification on a manifold with boundary
`(U, B)` of dimension `n`, a point of `U` whose stratum has dimension `n` does not lie in `B`. -/
theorem notMem_of_dim_eq [Preorder S] (h : IsCellLikeOn σ U dim) (hU : IsManifoldBoundaryPair U B n)
    (hx : x ∈ U) (hdim : dim (σ x) = n) : x ∉ B :=
  (h.notMem_and_diff_mem_nhdsWithin_of_dim_eq hU hx hdim).1

variable [PartialOrder S]

/-- **Top strata are the open strata.** In a cell-like stratification on a manifold with boundary
`(U, B)` of dimension `n`, the stratum of `x ∈ U` has dimension `n` exactly when it is a
neighbourhood of `x` in `U`. -/
theorem dim_eq_iff_preimage_singleton_mem_nhdsWithin (h : IsCellLikeOn σ U dim)
    (hU : IsManifoldBoundaryPair U B n) (hx : x ∈ U) :
    dim (σ x) = n ↔ σ ⁻¹' {σ x} ∈ 𝓝[U] x := by
  refine ⟨fun hdim ↦ ?_, fun hnhds ↦ (h.dim_le_of_isManifoldBoundaryPair hU hx le_rfl).antisymm
    (hU.le_of_mem_nhdsWithin (isCellLikeOn_iff.1 h (σ x)) hx (Filter.inter_mem
      self_mem_nhdsWithin (Filter.mem_of_superset hnhds fun _ hy ↦ (mem_singleton_iff.1 hy).le)))⟩
  -- The closed stratum of `x` is a manifold of dimension `n` in `U`, and `x` is interior to it.
  exact Filter.mem_of_superset (h.notMem_and_diff_mem_nhdsWithin_of_dim_eq hU hx hdim).2
    fun _ hy ↦ eq_of_mem_diff hy

/-- **Top strata are open.** In a cell-like stratification on a manifold with boundary `(U, B)` of
dimension `n`, every stratum of dimension `n` is open in `U`. -/
theorem isOpen_domRestrict_preimage_singleton (h : IsCellLikeOn σ U dim)
    (hU : IsManifoldBoundaryPair U B n) {s : S} (hs : dim s = n) :
    IsOpen (U.domRestrict σ ⁻¹' {s}) := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  have hzs : σ z = s := by simpa using hz
  rw [mem_nhds_subtype_iff_nhdsWithin]
  refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
    ((h.dim_eq_iff_preimage_singleton_mem_nhdsWithin hU z.property).1 (hzs ▸ hs)))
    fun y hy ↦ ⟨⟨y, hy.1⟩, ?_, rfl⟩
  simpa [hzs] using hy.2

/-- In a cell-like stratification on a manifold with boundary `(U, B)` of dimension `n`, let `x`
lie in a stratum of dimension `n - 1` below two distinct strata `s₁` and `s₂`. Then `x ∉ B`, and
the closed strata of `s₁` and `s₂` together form a neighbourhood of `x` in `U`: they are two
half-spaces glued along the stratum of `x`. -/
theorem notMem_and_union_mem_nhdsWithin (h : IsCellLikeOn σ U dim)
    (hU : IsManifoldBoundaryPair U B n) (hx : x ∈ U) (hdim : dim (σ x) + 1 = n) {s₁ s₂ : S}
    (h₁ : σ x < s₁) (h₂ : σ x < s₂) (hne : s₁ ≠ s₂) :
    x ∉ B ∧ U ∩ σ ⁻¹' Iic s₁ ∪ U ∩ σ ⁻¹' Iic s₂ ∈ 𝓝[U] x := by
  have hd₁ := h.dim_eq_of_lt hU hx hdim h₁
  have hd₂ := h.dim_eq_of_lt hU hx hdim h₂
  have hY₁ : IsManifoldBoundaryPair (U ∩ σ ⁻¹' Iic s₁) (U ∩ σ ⁻¹' Iio s₁) n :=
    hd₁ ▸ isCellLikeOn_iff.1 h s₁
  have hY₂ : IsManifoldBoundaryPair (U ∩ σ ⁻¹' Iic s₂) (U ∩ σ ⁻¹' Iio s₂) n :=
    hd₂ ▸ isCellLikeOn_iff.1 h s₂
  -- Near `x` the boundaries of both closed strata are the stratum of `x`.
  obtain ⟨O₁, hO₁, hxO₁, hsub₁⟩ :=
    h.exists_isOpen_inter_subset_of_dim_eq_add_one hx h₁ (by omega)
  obtain ⟨O₂, hO₂, hxO₂, hsub₂⟩ :=
    h.exists_isOpen_inter_subset_of_dim_eq_add_one hx h₂ (by omega)
  refine hU.notMem_and_union_mem_nhdsWithin hY₁ hY₂ (disjoint_left.2 fun y hy₁ hy₂ ↦ hne ?_)
    ⟨hx, h₁⟩ (Filter.eventuallyEqSet_iff.2
      (Filter.mem_of_superset (Filter.inter_mem (hO₁.mem_nhds hxO₁) (hO₂.mem_nhds hxO₂))
        fun y hy ↦ ⟨fun hyB ↦ ?_, fun hyB ↦ ?_⟩))
    (Filter.mem_of_superset self_mem_nhdsWithin (union_subset inter_subset_left inter_subset_left))
  · rw [← eq_of_mem_diff hy₁, ← eq_of_mem_diff hy₂]
  · refine ⟨hyB.1, ?_⟩
    rw [mem_preimage, mem_Iio, mem_singleton_iff.1 (hsub₁ ⟨hy.1, hyB⟩)]
    exact h₂
  · refine ⟨hyB.1, ?_⟩
    rw [mem_preimage, mem_Iio, mem_singleton_iff.1 (hsub₂ ⟨hy.2, hyB⟩)]
    exact h₁

/-- In a cell-like stratification on a manifold with boundary `(U, B)` of dimension `n`, a point
of a stratum of dimension `n - 1` lies below at most two strata. -/
private theorem eq_or_eq_of_lt (h : IsCellLikeOn σ U dim) (hU : IsManifoldBoundaryPair U B n)
    (hx : x ∈ U) (hdim : dim (σ x) + 1 = n) {s₁ s₂ s₃ : S} (h₁ : σ x < s₁) (h₂ : σ x < s₂)
    (h₃ : σ x < s₃) (hne : s₁ ≠ s₂) : s₃ = s₁ ∨ s₃ = s₂ := by
  obtain ⟨O, hO, hxO, hOsub⟩ :=
    mem_nhdsWithin.1 (h.notMem_and_union_mem_nhdsWithin hU hx hdim h₁ h₂ hne).2
  -- Near `x` lies a point `y` of the open stratum of `s₃`, which the closed strata of `s₁` and
  -- `s₂` cover; strata of equal dimension containing `y` are its own.
  obtain ⟨y, ⟨hyO, hy⟩, hyB⟩ := (isCellLikeOn_iff.1 h s₃).inter_diff_nonempty ⟨hx, h₃.le⟩ hO hxO
  have hyU := hy.1
  have hys : σ y = s₃ := eq_of_mem_diff ⟨hy, hyB⟩
  have hd₃ := h.dim_eq_of_lt hU hx hdim h₃
  rcases hOsub ⟨hyO, hyU⟩ with ⟨-, hy⟩ | ⟨-, hy⟩
  · exact .inl (hys ▸ h.eq_of_le_of_dim_le hyU hy (by rw [hys, hd₃, h.dim_eq_of_lt hU hx hdim h₁]))
  · exact .inr (hys ▸ h.eq_of_le_of_dim_le hyU hy (by rw [hys, hd₃, h.dim_eq_of_lt hU hx hdim h₂]))

variable [Finite S]

/-- In a cell-like stratification by a finite poset on a manifold with boundary `(U, B)` of
dimension `n`, a point of a stratum of dimension `n - 1` lies below some stratum: its own closed
stratum, of smaller dimension, is not a neighbourhood of it in `U`. -/
private theorem exists_lt_of_dim_add_one_eq (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    (hU : IsManifoldBoundaryPair U B n) (hx : x ∈ U) (hdim : dim (σ x) + 1 = n) :
    ∃ s, σ x < s := by
  obtain ⟨s, hs, -⟩ := hσ.exists_lt_of_preimage_Iic_notMem_nhds le_rfl fun hmem ↦ by
    have := hU.le_of_mem_nhdsWithin (isCellLikeOn_iff.1 h (σ x)) hx
      (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hmem))
    omega
  exact ⟨s, hs⟩

/-- **One incident top stratum at a boundary face** (Pardon, Lemma 6.1.5). In a cell-like
stratification `σ` by a finite poset on a manifold with boundary `(U, B)` of dimension `n`, a point
`x ∈ B` whose stratum has dimension `n - 1` lies below exactly one stratum. -/
theorem ncard_Ioi_eq_one (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    (hU : IsManifoldBoundaryPair U B n) (hxB : x ∈ B) (hdim : dim (σ x) + 1 = n) :
    (Ioi (σ x)).ncard = 1 := by
  have hx := hU.subset hxB
  obtain ⟨s, hs⟩ := h.exists_lt_of_dim_add_one_eq hσ hU hx hdim
  -- Two strata above `x` would glue to a neighbourhood of `x` off the boundary.
  refine ncard_eq_one.2 ⟨s, Set.ext fun r ↦ ⟨fun hr ↦ by_contra fun hne ↦
    (h.notMem_and_union_mem_nhdsWithin hU hx hdim hr hs hne).1 hxB, fun hr ↦ ?_⟩⟩
  rw [mem_singleton_iff.1 hr]
  exact hs

/-- **Two incident top strata at an interior face** (Pardon, Lemma 6.1.5). In a cell-like
stratification `σ` by a finite poset on a manifold with boundary `(U, B)` of dimension `n`, a point
`x ∈ U \ B` whose stratum has dimension `n - 1` lies below exactly two strata. -/
theorem ncard_Ioi_eq_two (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    (hU : IsManifoldBoundaryPair U B n) (hx : x ∈ U) (hxB : x ∉ B) (hdim : dim (σ x) + 1 = n) :
    (Ioi (σ x)).ncard = 2 := by
  obtain ⟨s₁, hs₁⟩ := h.exists_lt_of_dim_add_one_eq hσ hU hx hdim
  -- The closed stratum of `s₁` has `x` on its boundary, so it is not a neighbourhood of `x` in `U`,
  -- and a second stratum above `x` comes close to `x`.
  have hY₁ : IsManifoldBoundaryPair (U ∩ σ ⁻¹' Iic s₁) (U ∩ σ ⁻¹' Iio s₁) n :=
    h.dim_eq_of_lt hU hx hdim hs₁ ▸ isCellLikeOn_iff.1 h s₁
  have hnot : σ ⁻¹' Iic s₁ ∉ 𝓝 x := fun hmem ↦
    (hU.notMem_and_diff_mem_nhdsWithin hY₁ hx hxB (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds hmem))).1 ⟨hx, hs₁⟩
  obtain ⟨s₂, hs₂, hle⟩ := hσ.exists_lt_of_preimage_Iic_notMem_nhds hs₁.le hnot
  have hne : s₁ ≠ s₂ := fun he ↦ hle he.ge
  refine ncard_eq_two.2 ⟨s₁, s₂, hne, Set.ext fun r ↦ ⟨fun hr ↦ ?_, ?_⟩⟩
  · rcases h.eq_or_eq_of_lt hU hx hdim hs₁ hs₂ hr hne with rfl | rfl
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ rfl
  · rintro (rfl | rfl)
    · exact hs₁
    · exact hs₂

end Ambient

end IsCellLikeOn

namespace IsCellLike

variable {S : Type*} {σ : X → S} {dim : S → ℤ} {t : S}

/-- **The dimension increases strictly along the strata above a point.** In a cell-like
stratification, `σ x < t` implies `dim (σ x) < dim t`. -/
theorem dim_lt_of_lt [Preorder S] (h : IsCellLike σ dim) {x : X} (ht : σ x < t) :
    dim (σ x) < dim t :=
  h.isCellLikeOn_univ.dim_lt_of_lt (mem_univ x) ht

variable [PartialOrder S]

/-- In a cell-like stratification, `σ x ≤ t` implies `dim (σ x) ≤ dim t`. -/
theorem dim_le_of_le (h : IsCellLike σ dim) {x : X} (ht : σ x ≤ t) : dim (σ x) ≤ dim t :=
  h.isCellLikeOn_univ.dim_le_of_le (mem_univ x) ht

/-- **Points of top dimension lie in the open stratum.** In a cell-like stratification, a point
`x` of the closed stratum of `t` whose stratum has dimension at least `dim t` lies in the open
stratum of `t`. -/
theorem eq_of_le_of_dim_le (h : IsCellLike σ dim) {x : X} (ht : σ x ≤ t)
    (hdim : dim t ≤ dim (σ x)) : σ x = t :=
  h.isCellLikeOn_univ.eq_of_le_of_dim_le (mem_univ x) ht hdim

/-- **Codimension-one strata fill the boundary locally.** In a cell-like stratification, if
`σ x < t` and `dim t = dim (σ x) + 1`, then some open neighbourhood `O` of `x` has
`O ∩ X^<t ⊆ σ⁻¹{σ x}`. -/
theorem exists_isOpen_inter_subset_of_dim_eq_add_one (h : IsCellLike σ dim) {x : X}
    (ht : σ x < t) (hdim : dim t = dim (σ x) + 1) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ∩ σ ⁻¹' Iio t ⊆ σ ⁻¹' {σ x} := by
  obtain ⟨O, hO, hxO, hsub⟩ :=
    h.isCellLikeOn_univ.exists_isOpen_inter_subset_of_dim_eq_add_one (mem_univ x) ht hdim
  exact ⟨O, hO, hxO, fun y hy ↦ hsub ⟨hy.1, mem_univ y, hy.2⟩⟩

end IsCellLike

end TauCeti
