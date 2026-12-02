/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Stratification.CellLike
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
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
  (`TauCeti.IsManifoldBoundaryPair.exists_isOpen_continuousOn_injOn_of_mem`), while `x` has a
  neighbourhood in `Y₁ \ B₁` which is a copy of an open subset of `ℝ^n₁`
  (`TauCeti.IsManifoldBoundaryPair.exists_isOpen_continuousOn_injOn_mapsTo`), read through a chart
  whose source misses `B₁`
  (`TauCeti.IsManifoldBoundaryPair.exists_openPartialHomeomorph_of_notMem`; a boundary chart at `x`
  restricts to one on the open half `0 < x₀`), and a continuous
  injection of a nonempty open subset of `ℝ^n₁` into `ℝ^(n₂ - 1)` forces `n₁ ≤ n₂ - 1`
  (`IsOpen.finrank_le_of_continuousOn_of_injOn`).
* **Codimension one.** If moreover `n₁ + 1 = n₂`, the copy of the open subset of `ℝ^n₁` in the
  hyperplane is open, by invariance of domain, so near `x` every point of `B₂` lies in `Y₁ \ B₁`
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

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 6.1, Definition 6.1.2 and
  Lemma 6.1.5, on cell-like stratifications and their local structure.
* A. Hatcher, *Algebraic Topology*, Theorem 2B.3 (invariance of domain).
-/

public section

open Set Module
open scoped Manifold

/-- **Invariance of dimension for continuous injections.** If a map between finite-dimensional
real normed spaces `E` and `F` is continuous and injective on a nonempty open subset of `E`, then
`finrank ℝ E ≤ finrank ℝ F`. -/
theorem IsOpen.finrank_le_of_continuousOn_of_injOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) {f : E → F}
    (hf : ContinuousOn f U) (hinj : InjOn f U) : finrank ℝ E ≤ finrank ℝ F := by
  by_contra! h
  -- Include `F` in `E` as a proper subspace `ι(F)`. By invariance of domain the image of `U` in
  -- `ι(F)` is open in `E`, so `ι(F)` has an interior point and is all of `E`.
  obtain ⟨ι, hι⟩ := finrank_le_iff_exists_linearMap.1 h.le
  have hopen : IsOpen ((ι ∘ f) '' U) :=
    hU.image_of_continuousOn_of_injOn (E := E) (F := E) (M := E) (N := E)
      (ι.continuous_of_finiteDimensional.comp_continuousOn hf) (hι.comp_injOn hinj) rfl
  obtain ⟨x, hx⟩ := hne
  have hsub : (ι ∘ f) '' U ⊆ LinearMap.range ι := by
    rintro _ ⟨y, -, rfl⟩
    exact LinearMap.mem_range_self ι (f y)
  have htop : LinearMap.range ι = ⊤ := Submodule.eq_top_of_nonempty_interior' _
    ⟨_, interior_mono hsub (hopen.interior_eq.symm ▸ mem_image_of_mem _ hx)⟩
  have hrank := LinearMap.finrank_range_of_inj hι
  rw [htop, finrank_top] at hrank
  exact h.ne hrank.symm

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

namespace IsManifoldBoundaryPair

variable {Y B Y₁ B₁ Y₂ B₂ : Set X} {n n₁ n₂ : ℤ}

/-- **Interior charts at interior points.** A point `x ∈ Y \ B` of a manifold with boundary
`(Y, B)` of dimension `n` lies in the source of a chart of `Y` with values in `ℝⁿ` whose source
misses `B`. If the chart at `x` is a boundary chart, its restriction to the open half `0 < x₀` of
the half-space is one. -/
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

/-- **Euclidean neighbourhoods of interior points.** Let `(Y, B)` be a manifold with boundary of
dimension `n` and `x ∈ Y \ B`. Inside every open neighbourhood `O` of `x` lies a copy through `x`
of an open subset `V` of `ℝⁿ` avoiding `B`: a map `φ`, continuous and injective on `V`, sending `V`
into `(Y ∩ O) \ B` and a point of `V` to `x`. -/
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
  classical
  have hx : x ∈ Y := h.subset hxB
  -- The chart at `x` reads `B` as the hyperplane, since an interior chart misses `B`.
  rcases (isManifoldBoundaryPair_iff.1 h).2 x hx with
    ⟨m, -, e, hxe, heB⟩ | ⟨m, hm, e, hxe, heB⟩
  · exact (heB _ hxe hxB).elim
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 e.open_source
  -- Points of `X` are read in `Y` through `lift`, which is continuous on `Y`.
  let lift : X → Y := fun y ↦ if hy : y ∈ Y then ⟨y, hy⟩ else ⟨x, hx⟩
  have hlift (y : X) (hy : y ∈ Y) : lift y = ⟨y, hy⟩ := by simp [lift, hy]
  have hliftc : ContinuousOn lift Y := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Y.domRestrict lift = id := funext fun y ↦ hlift y y.property
    rw [this]
    exact continuous_id
  have hsrc (y : X) (hy : y ∈ O ∩ Y) : lift y ∈ e.source := by
    rw [hlift y hy.2, ← hOe]
    exact hy.1
  -- The coordinates along the hyperplane `x₀ = 0` of the half-space.
  let bdry : EuclideanHalfSpace (m + 1) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ WithLp.toLp 2 fun i ↦ p.val i.succ
  have hbdry : Continuous bdry := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i.succ).comp continuous_subtypeVal)
  refine ⟨m, hm, O, hO, by simpa [← hOe] using hxe, fun y ↦ bdry (e (lift y)),
    hbdry.comp_continuousOn (e.continuousOn.comp (hliftc.mono inter_subset_right) hsrc), ?_⟩
  intro y hy z hz hyz
  have hy0 := (heB _ (hsrc y ⟨hy.1, h.subset hy.2⟩)).1
    (by rw [hlift y (h.subset hy.2)]; exact hy.2)
  have hz0 := (heB _ (hsrc z ⟨hz.1, h.subset hz.2⟩)).1
    (by rw [hlift z (h.subset hz.2)]; exact hz.2)
  -- Two points of the hyperplane with the same coordinates along it are equal.
  have heq : e (lift y) = e (lift z) := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [hy0, hz0]
    · simpa [bdry] using congrArg (· j) hyz
  have := e.injOn (hsrc y ⟨hy.1, h.subset hy.2⟩) (hsrc z ⟨hz.1, h.subset hz.2⟩) heq
  rw [hlift y (h.subset hy.2), hlift z (h.subset hz.2)] at this
  exact congrArg Subtype.val this

/-- **A manifold inside a boundary has smaller dimension.** Let `(Y₁, B₁)` and `(Y₂, B₂)` be
manifolds with boundary of dimensions `n₁` and `n₂` whose interior `Y₁ \ B₁` lies in the boundary
`B₂`. If `Y₁ \ B₁` is nonempty, then `n₁ < n₂`. -/
theorem lt_of_diff_subset (h₁ : IsManifoldBoundaryPair Y₁ B₁ n₁)
    (h₂ : IsManifoldBoundaryPair Y₂ B₂ n₂) (hsub : Y₁ \ B₁ ⊆ B₂) {x : X} (hx : x ∈ Y₁)
    (hxB : x ∉ B₁) : n₁ < n₂ := by
  obtain ⟨m₂, hm₂, O, hO, hxO, G, hGc, hGinj⟩ :=
    h₂.exists_isOpen_continuousOn_injOn_of_mem (hsub ⟨hx, hxB⟩)
  obtain ⟨m₁, hm₁, V, hV, φ, hφc, hφinj, hφV, v₀, hv₀, -⟩ :=
    h₁.exists_isOpen_continuousOn_injOn_mapsTo hx hxB hO hxO
  -- The boundary coordinates of the copy of `V` give a continuous injection `V → ℝ^m₂`.
  have hmaps : MapsTo φ V (O ∩ B₂) := fun v hv ↦ ⟨(hφV hv).1.2, hsub ⟨(hφV hv).1.1, (hφV hv).2⟩⟩
  have hle := hV.finrank_le_of_continuousOn_of_injOn ⟨v₀, hv₀⟩
    (hGc.comp hφc fun v hv ↦ ⟨(hmaps hv).1, h₂.subset (hmaps hv).2⟩) (hGinj.comp hφinj hmaps)
  simp only [finrank_euclideanSpace_fin] at hle
  omega

/-- **A manifold of one dimension less inside a boundary is open in it.** Let `(Y₁, B₁)` and
`(Y₂, B₂)` be manifolds with boundary of dimensions `n₁` and `n₁ + 1` whose interior `Y₁ \ B₁`
lies in the boundary `B₂`, and let `x ∈ Y₁ \ B₁`. Then near `x` every point of `B₂` lies in
`Y₁ \ B₁`: some open neighbourhood `O` of `x` has `O ∩ B₂ ⊆ Y₁ \ B₁`. -/
theorem exists_isOpen_inter_subset_diff (h₁ : IsManifoldBoundaryPair Y₁ B₁ n₁)
    (h₂ : IsManifoldBoundaryPair Y₂ B₂ n₂) (hsub : Y₁ \ B₁ ⊆ B₂) {x : X} (hx : x ∈ Y₁)
    (hxB : x ∉ B₁) (hn : n₁ + 1 = n₂) : ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ∩ B₂ ⊆ Y₁ \ B₁ := by
  obtain ⟨m₂, hm₂, O, hO, hxO, G, hGc, hGinj⟩ :=
    h₂.exists_isOpen_continuousOn_injOn_of_mem (hsub ⟨hx, hxB⟩)
  obtain ⟨m₁, hm₁, V, hV, φ, hφc, hφinj, hφV, v₀, hv₀, rfl⟩ :=
    h₁.exists_isOpen_continuousOn_injOn_mapsTo hx hxB hO hxO
  obtain rfl : m₁ = m₂ := by omega
  have hmaps : MapsTo φ V (O ∩ B₂) := fun v hv ↦ ⟨(hφV hv).1.2, hsub ⟨(hφV hv).1.1, (hφV hv).2⟩⟩
  -- By invariance of domain the boundary coordinates of the copy of `V` form an open set `W`.
  have hW : IsOpen ((G ∘ φ) '' V) := hV.image_of_continuousOn_of_injOn
    (E := EuclideanSpace ℝ (Fin m₁)) (F := EuclideanSpace ℝ (Fin m₁))
    (hGc.comp hφc fun v hv ↦ ⟨(hmaps hv).1, h₂.subset (hmaps hv).2⟩) (hGinj.comp hφinj hmaps) rfl
  -- The points of `O ∩ Y₂` with boundary coordinates in `W` are cut out by an open set `P`.
  obtain ⟨P, hP, hPeq⟩ := continuousOn_iff'.1 hGc _ hW
  have hmem {y : X} (hyO : y ∈ O) (hyY : y ∈ Y₂) : y ∈ P ↔ G y ∈ (G ∘ φ) '' V := by
    have := congrArg (y ∈ ·) hPeq
    simp only [mem_inter_iff, mem_preimage, hyO, hyY, and_true, eq_iff_iff] at this
    exact this.symm
  refine ⟨O ∩ P, hO.inter hP, ⟨hxO, (hmem hxO (h₂.subset (hmaps hv₀).2)).2 ⟨v₀, hv₀, rfl⟩⟩, ?_⟩
  -- A point of `B₂` there has the boundary coordinates of a point of the copy, so it is one.
  rintro y ⟨⟨hyO, hyP⟩, hyB⟩
  obtain ⟨v, hv, hvy⟩ := (hmem hyO (h₂.subset hyB)).1 hyP
  rw [← hGinj (hmaps hv) ⟨hyO, hyB⟩ hvy]
  exact ⟨(hφV hv).1.1, (hφV hv).2⟩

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
stratification on `U`, if `x ∈ U` and `σ x < t` then `dim (σ x) < dim t`: the interior of the
closed stratum of `x` is a manifold of dimension `dim (σ x)` inside the boundary of the closed
stratum of `t`, of dimension `dim t - 1`. -/
theorem dim_lt_of_lt (h : IsCellLikeOn σ U dim) (hx : x ∈ U) (ht : σ x < t) :
    dim (σ x) < dim t :=
  (isCellLikeOn_iff.1 h (σ x)).lt_of_diff_subset (isCellLikeOn_iff.1 h t) (diff_subset_of_lt ht)
    ⟨hx, mem_Iic.2 le_rfl⟩ fun hx' ↦ lt_irrefl _ hx'.2

end Preorder

section PartialOrder

variable [PartialOrder S]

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
  obtain ⟨⟨hyU, hys⟩, hyB⟩ := hsub hy
  exact (mem_Iic.1 hys).eq_of_not_lt fun hlt ↦ hyB ⟨hyU, hlt⟩

end PartialOrder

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
