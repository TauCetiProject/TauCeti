/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.ContinuousMap.CocompactMap
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Sequences
import TauCeti.Data.Set.Prod

/-!
# Proper maps: compact domains, homeomorphisms, products, pullbacks and fiber maxima

Composing with a homeomorphism on either side neither creates nor destroys properness, in the
pattern of Mathlib's `Homeomorph.comp_isOpenMap_iff`.

Mathlib's `IsProperMap.prodMap` says that a product of two proper maps is proper. This file
proves the converse: if `Prod.map f g` is proper and the source of `g` is nonempty, then `f` is
proper, and symmetrically. No separation axiom is needed. An ultrafilter on the source of `f`
along which `f` converges is pushed into the product along a slice `x ↦ (x, z)`, and a limit of
the pushed ultrafilter projects to a limit of the original one.

The nonemptiness hypotheses cannot be dropped: a map out of an empty space is proper, so
`Prod.map f g` is proper for every `f` when the source of `g` is empty.

## Main declarations

* `IsProperMap.t2Space_of_surjective`: the target of a surjective proper map from a Hausdorff
  space is Hausdorff.
* `IsProperMap.isOpen_setOf_isMaxOn_fiber`: for a proper, locally injective map and a continuous
  height into a linear order with closed order relation that separates points in each fiber,
  the points highest in their fiber form an open set.
* `IsProperMap.tendsto_cocompact`: a proper map tends to `cocompact` along `cocompact`.
* `IsProperMap.compactSpace` and `IsProperMap.sigmaCompactSpace`: the domain of a proper map to a
  compact (respectively sigma-compact) space is compact (respectively sigma-compact).
* `IsProperMap.comap_cocompact`: a proper map pulls the cocompact filter of its codomain back to
  the cocompact filter of its domain.
* `IsProperMap.compactSpace_of_isInducing_of_range_eq`: a space mapped by an inducing map onto a
  fiber of a proper map is compact.
* `IsProperMap.continuous_of_codRestrict` and `IsProperMap.isCompact_preimage_of_codRestrict`: a
  map proper into a subset of its codomain is continuous, and pulls back the compact sets
  contained in that subset to compact sets.
* `IsProperMap.codRestrict_connectedComponentIn`: a proper map restricted to a connected component
  of the preimage of a set `s` is proper as a map into `s`.
* `IsProperMap.exists_subseq_tendsto`: a sequence whose image under a proper map converges has a
  convergent subsequence over that limit, when the source is first-countable.
* `Homeomorph.comp_isProperMap_iff` and `Homeomorph.comp_isProperMap_iff'`: properness is
  invariant under composition with a homeomorphism.
* `IsProperMap.sumElim`: a map out of a disjoint union whose restrictions to both summands are
  proper is proper.
* `IsProperMap.of_prodMap_left` and `IsProperMap.of_prodMap_right`: the factors of a proper
  product map with nonempty sources are proper.
* `isProperMap_prodMap_iff`: for nonempty sources, `Prod.map f g` is proper exactly when `f` and
  `g` are.
* `IsProperMap.of_isEmbedding_of_range_eq`: the pullback of a proper map along an embedding of its
  codomain is proper. This is Mathlib's `IsProperMap.restrictPreimage`, stated for a square of
  embeddings rather than for subtypes. The map `i` into the source only needs to be inducing.
* `Topology.IsInducing.isProperMap_iff_isClosed_range`: an inducing map is proper exactly when its
  range is closed, extending Mathlib's `Topology.IsClosedEmbedding.isProperMap` to non-injective
  maps.
* `IsProperMap.restrictPreimage_range_of_isInducing`: the converse direction, giving a proper
  restriction from a proper pullback along an inducing map.
* `IsProperMap.pullback_snd`: proper maps are stable under base change along continuous maps.
* `IsProperMap.exists_tendsto_of_tendsto_apply_prodMk`: ultrafilter convergence for a proper map
  `h : T × Y → W` evaluated at a variable first coordinate `φ z` that is continuous away from a
  set `A` where `t ↦ h (t, y)` is independent of `t`.
* `TauCeti.isProperMap_subtypeVal_iff`, `IsClosed.isProperMap_prodMk_left`,
  `IsClosed.isProperMap_prodMk_right`: properness of subspace inclusions and of sections into a
  product through a closed point.
* `TauCeti.isProperMap_iff_domRestrict_of_iUnion_eq_univ` and
  `IsClosed.isProperMap_iff_domRestrict_of_union_eq_univ`: a map whose source is covered by
  finitely many closed sets is proper if and only if its restriction to each piece is proper.
* `Continuous.isClosedEmbedding_fst_prod`: a parameter-preserving map `(p, x) ↦ (p, G (p, x))`
  with injective slices, compact second factor and Hausdorff target is a closed embedding.
-/

public section

open Filter Topology

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

namespace Homeomorph

/-- Postcomposing with a homeomorphism neither creates nor destroys properness. -/
@[simp]
theorem comp_isProperMap_iff (h : X ≃ₜ Y) {f : Z → X} : IsProperMap (h ∘ f) ↔ IsProperMap f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ h.isProperMap.comp hf⟩
  rw [← Function.id_comp f, ← h.symm_comp_self, Function.comp_assoc]
  exact h.symm.isProperMap.comp hf

/-- Precomposing with a homeomorphism neither creates nor destroys properness. -/
@[simp]
theorem comp_isProperMap_iff' (h : X ≃ₜ Y) {f : Y → Z} : IsProperMap (f ∘ h) ↔ IsProperMap f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp h.isProperMap⟩
  rw [← Function.comp_id f, ← h.self_comp_symm, ← Function.comp_assoc]
  exact hf.comp h.symm.isProperMap

end Homeomorph

variable {f : X → Y} {g : Z → W}

open Set in
/-- **A surjective proper map from a Hausdorff space has Hausdorff target.**
The product map takes the closed diagonal of the source onto that of the target. -/
theorem IsProperMap.t2Space_of_surjective [T2Space X] (hf : IsProperMap f)
    (hs : Function.Surjective f) : T2Space Y := by
  have hd : Prod.map f f '' diagonal X = diagonal Y := by
    refine Subset.antisymm mapsTo_prodMap_diagonal.image_subset (diagonal_subset_iff.2 ?_)
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨(x, x), rfl, rfl⟩
  exact t2_iff_isClosed_diagonal.2 (hd ▸ (hf.prodMap hf).isClosedMap _ isClosed_diagonal)

section FiberMaximum

open Set

variable {H : Type*} [LinearOrder H] [TopologicalSpace H] [OrderClosedTopology H]
  {h : X → H}

/-- For a proper, locally injective map and a continuous height that separates points in
each fiber, the points highest in their fiber form an open set. -/
theorem IsProperMap.isOpen_setOf_isMaxOn_fiber (hproper : IsProperMap f)
    (hinj : IsLocallyInjective f) (hh : Continuous h)
    (hfh : Function.Injective (fun x ↦ (f x, h x))) :
    IsOpen {x | IsMaxOn h (f ⁻¹' {f x}) x} := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  obtain ⟨N, hNo, hxN, hNinj⟩ := hinj x
  -- Universal closedness excludes competing points outside the injectivity neighborhood.
  let F : Set (X × X) := {p | p.1 ∉ N ∧ h p.2 ≤ h p.1}
  have hF : IsClosed F := (hNo.isClosed_compl.preimage continuous_fst).inter
    (isClosed_le (hh.comp continuous_snd) (hh.comp continuous_fst))
  let W := (fun z ↦ (f z, z)) ⁻¹' kernImage (Prod.map f id) Fᶜ
  have hWo : IsOpen W :=
    (isClosedMap_iff_kernImage.mp (hproper.universally_closed X) hF.isOpen_compl).preimage
      (hproper.continuous.prodMk continuous_id)
  have memW (z : X) : z ∈ W ↔ ∀ y, f y = f z → y ∉ N → ¬ h z ≤ h y := by
    simp only [W, mem_preimage, mk_mem_kernImage_prodMap_id, mem_compl_iff, F,
      mem_ofPred_eq, not_and]
  have hxW : x ∈ W := (memW x).mpr fun y hy hyN hxy ↦ by
    have hyx : h y ≤ h x := isMaxOn_iff.mp hx y (mem_preimage.mpr (mem_singleton_iff.mpr hy))
    have heq : y = x := hfh (Prod.ext hy (le_antisymm hyx hxy))
    exact hyN (heq ▸ hxN)
  refine mem_of_superset ((hNo.inter hWo).mem_nhds ⟨hxN, hxW⟩) ?_
  rintro z ⟨hzN, hzW⟩
  refine isMaxOn_iff.mpr fun y hy ↦ ?_
  have hfy : f y = f z := mem_singleton_iff.mp (mem_preimage.mp hy)
  by_cases hyN : y ∈ N
  · exact (congrArg h (hNinj hyN hzN hfy)).le
  · exact le_of_not_ge ((memW z).mp hzW y hfy hyN)

end FiberMaximum

/-- A sequence whose image under a proper map converges admits a convergent subsequence whose
limit maps to the image limit, when the source is first-countable. -/
theorem IsProperMap.exists_subseq_tendsto [FirstCountableTopology X] (hf : IsProperMap f)
    {u : ℕ → X} {y : Y} (hy : Tendsto (f ∘ u) atTop (𝓝 y)) :
    ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧ f x = y ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨x, hx, hu⟩ := hf.clusterPt_of_mapClusterPt (ℱ := map u atTop)
    (mapClusterPt_comp.mpr hy.mapClusterPt)
  obtain ⟨φ, hφ, hφu⟩ := (mapClusterPt_def.mpr hu).tendsto_subseq
  exact ⟨φ, x, hφ, hx, hφu⟩

/-- A proper map leaves every compact set outside a compact set. This is Mathlib's
`CocompactMap.tendsto_of_forall_preimage` for the compact preimages of a proper map. No separation
axiom is needed. -/
theorem IsProperMap.tendsto_cocompact (hf : IsProperMap f) :
    Tendsto f (cocompact X) (cocompact Y) :=
  CocompactMap.tendsto_of_forall_preimage fun _ hK ↦ hf.isCompact_preimage hK

/-- The domain of a proper map to a compact space is compact. No separation axiom is needed. -/
theorem IsProperMap.compactSpace [CompactSpace Y] (hf : IsProperMap f) : CompactSpace X := by
  refine ⟨?_⟩
  simpa only [Set.preimage_univ] using
    hf.isCompact_preimage (isCompact_univ : IsCompact (Set.univ : Set Y))

/-- The cocompact filter of the source of a proper map is the pullback of the cocompact filter of
the target. In particular this holds for closed embeddings
(`Topology.IsClosedEmbedding.isProperMap`). -/
theorem IsProperMap.comap_cocompact (hf : IsProperMap f) :
    comap f (cocompact Y) = cocompact X :=
  (comap_cocompact_le hf.continuous).antisymm <| Tendsto.le_comap <|
    hasBasis_cocompact.tendsto_right_iff.2 fun _ hK ↦ (hf.isCompact_preimage hK).compl_mem_cocompact

/-- A space mapped by an inducing map onto a fiber `f ⁻¹' {y}` of a proper map is compact. -/
theorem IsProperMap.compactSpace_of_isInducing_of_range_eq (hf : IsProperMap f) {i : Z → X}
    (hi : IsInducing i) {y : Y} (hiy : Set.range i = f ⁻¹' {y}) : CompactSpace Z := by
  rw [← isCompact_univ_iff, hi.isCompact_iff, Set.image_univ, hiy]
  exact hf.isCompact_preimage isCompact_singleton

/-- The domain of a proper map to a sigma-compact space is sigma-compact. No separation axiom is
needed. -/
theorem IsProperMap.sigmaCompactSpace [SigmaCompactSpace Y] (hf : IsProperMap f) :
    SigmaCompactSpace X := by
  refine ⟨⟨fun n ↦ f ⁻¹' compactCovering Y n,
    fun n ↦ hf.isCompact_preimage (isCompact_compactCovering Y n), ?_⟩⟩
  rw [← Set.preimage_iUnion, iUnion_compactCovering, Set.preimage_univ]

/-- A map that is proper as a map into a subset `s` of its codomain is continuous. -/
theorem IsProperMap.continuous_of_codRestrict {s : Set Y} {hs : ∀ x, f x ∈ s}
    (hf : IsProperMap (s.codRestrict f hs)) : Continuous f :=
  (continuous_codRestrict_iff hs).1 hf.continuous

/-- A map that is proper as a map into a subset `s` of its codomain pulls back every compact set
contained in `s` to a compact set. -/
theorem IsProperMap.isCompact_preimage_of_codRestrict {s : Set Y} {hs : ∀ x, f x ∈ s}
    (hf : IsProperMap (s.codRestrict f hs)) {K : Set Y} (hK : IsCompact K) (hKs : K ⊆ s) :
    IsCompact (f ⁻¹' K) := by
  have h := hf.isCompact_preimage (K := (↑) ⁻¹' K)
    (IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe]))
  rwa [← Set.preimage_comp, show Subtype.val ∘ s.codRestrict f hs = f from
    funext (Set.val_codRestrict_apply f s hs)] at h

open Set in
/-- A proper map `f` restricted to a connected component `K` of the preimage `f⁻¹(s)` of a set `s`
is proper as a map into `s`. -/
theorem IsProperMap.codRestrict_connectedComponentIn (hf : IsProperMap f) (s : Set Y) (x₀ : X) :
    IsProperMap (s.codRestrict (f ∘ Subtype.val : connectedComponentIn (f ⁻¹' s) x₀ → Y)
      fun k ↦ connectedComponentIn_subset (f ⁻¹' s) x₀ k.property) := by
  -- The map is `s.restrictPreimage f` after the inclusion of `K` into `f⁻¹(s)`, a closed
  -- embedding because `K` is a connected component of `f⁻¹(s)` or empty.
  have hK : IsClosed (Subtype.val ⁻¹' connectedComponentIn (f ⁻¹' s) x₀ : Set (f ⁻¹' s)) := by
    by_cases hx₀ : x₀ ∈ f ⁻¹' s
    · rw [connectedComponentIn_eq_image hx₀, preimage_image_eq _ Subtype.val_injective]
      exact isClosed_connectedComponent
    · rw [connectedComponentIn_eq_empty hx₀, preimage_empty]
      exact isClosed_empty
  exact (hf.restrictPreimage s).comp
    (Topology.IsClosedEmbedding.inclusion (connectedComponentIn_subset _ x₀) hK).isProperMap

/-- A map out of a disjoint union is proper when its restrictions to both summands are proper:
it is closed, and each fibre is the union of a compact fibre of each restriction. -/
theorem IsProperMap.sumElim {g : Z → Y} (hf : IsProperMap f) (hg : IsProperMap g) :
    IsProperMap (Sum.elim f g) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hf.continuous.sumElim hg.continuous, hf.isClosedMap.sumElim hg.isClosedMap, fun y ↦ ?_⟩
  rw [Set.preimage_sumElim]
  exact ((hf.isCompact_preimage isCompact_singleton).image continuous_inl).union
    ((hg.isCompact_preimage isCompact_singleton).image continuous_inr)

/-- If a product map `Prod.map f g` is proper and the source of `g` is nonempty, then `f` is
proper. -/
theorem IsProperMap.of_prodMap_left [Nonempty Z] (h : IsProperMap (Prod.map f g)) :
    IsProperMap f := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  rw [isProperMap_iff_ultrafilter] at h ⊢
  refine ⟨continuous_fst.comp (h.1.comp (Continuous.prodMk_left z)), fun 𝒰 y hy ↦ ?_⟩
  -- Push `𝒰` into the product along the slice through `z`.
  obtain ⟨⟨x, z'⟩, hxz, hx⟩ := h.2 (𝒰 := 𝒰.map fun x ↦ (x, z)) (y := (y, g z))
    (hy.prodMk_nhds tendsto_const_nhds)
  refine ⟨x, congrArg Prod.fst hxz, ?_⟩
  have hfst := (continuous_fst.tendsto (x, z')).mono_left hx
  rw [Ultrafilter.coe_map, tendsto_map'_iff] at hfst
  exact tendsto_id'.1 hfst

/-- If a product map `Prod.map f g` is proper and the source of `f` is nonempty, then `g` is
proper. -/
theorem IsProperMap.of_prodMap_right [Nonempty X] (h : IsProperMap (Prod.map f g)) :
    IsProperMap g := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [isProperMap_iff_ultrafilter] at h ⊢
  refine ⟨continuous_snd.comp (h.1.comp (Continuous.prodMk_right x)), fun 𝒰 w hw ↦ ?_⟩
  -- Push `𝒰` into the product along the slice through `x`.
  obtain ⟨⟨x', z⟩, hxz, hz⟩ := h.2 (𝒰 := 𝒰.map fun z ↦ (x, z)) (y := (f x, w))
    (tendsto_const_nhds.prodMk_nhds hw)
  refine ⟨z, congrArg Prod.snd hxz, ?_⟩
  have hsnd := (continuous_snd.tendsto (x', z)).mono_left hz
  rw [Ultrafilter.coe_map, tendsto_map'_iff] at hsnd
  exact tendsto_id'.1 hsnd

/-- For nonempty sources, a product map `Prod.map f g` is proper exactly when both `f` and `g`
are proper. -/
@[simp]
theorem isProperMap_prodMap_iff [Nonempty X] [Nonempty Z] :
    IsProperMap (Prod.map f g) ↔ IsProperMap f ∧ IsProperMap g :=
  ⟨fun h ↦ ⟨h.of_prodMap_left, h.of_prodMap_right⟩, fun h ↦ h.1.prodMap h.2⟩

/-- **The pullback of a proper map along an embedding is proper.** If `f ∘ i = j ∘ f'`, where
`i` is inducing, `j` is an embedding and the range of `i` is the preimage under `f` of the range
of `j`, then `f'` is proper. -/
theorem IsProperMap.of_isEmbedding_of_range_eq {X' Y' : Type*} [TopologicalSpace X']
    [TopologicalSpace Y'] {f' : X' → Y'} {i : X' → X} {j : Y' → Y} (hf : IsProperMap f)
    (hi : IsInducing i) (hj : IsEmbedding j) (hcomm : f ∘ i = j ∘ f')
    (hrange : Set.range i = f ⁻¹' Set.range j) : IsProperMap f' := by
  refine isProperMap_iff_ultrafilter.mpr ⟨hj.continuous_iff.mpr
    (hcomm ▸ hf.continuous.comp hi.continuous), fun 𝒰 y' h ↦ ?_⟩
  -- Push `𝒰` forward along `i`, take a limit for `f`, and pull it back along `i`.
  have hmap : Tendsto f (𝒰.map i) (𝓝 (j y')) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff, hcomm]
    exact hj.continuous.continuousAt.tendsto.comp h
  obtain ⟨x, hx, hle⟩ := hf.ultrafilter_le_nhds_of_tendsto hmap
  obtain ⟨x', rfl⟩ : x ∈ Set.range i := hrange ▸ ⟨y', hx.symm⟩
  refine ⟨x', hj.injective ?_, ?_⟩
  · rw [← hx]
    exact (congrFun hcomm x').symm
  · rw [hi.nhds_eq_comap, ← map_le_iff_le_comap]
    exact hle

/-- **An inducing map is proper exactly when its range is closed.** This extends Mathlib's
`Topology.IsClosedEmbedding.isProperMap` to maps that need not be injective. -/
theorem Topology.IsInducing.isProperMap_iff_isClosed_range (hf : IsInducing f) :
    IsProperMap f ↔ IsClosed (Set.range f) := by
  refine ⟨IsProperMap.isClosed_range, fun h ↦ ?_⟩
  -- A limit of the image of an ultrafilter lies in the closed range, and the inducing map pulls
  -- its neighbourhood filter back to the neighbourhood filter of any preimage point.
  refine isProperMap_iff_ultrafilter.mpr ⟨hf.continuous, fun 𝒰 y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ : y ∈ Set.range f := h.mem_of_tendsto hy (.of_forall Set.mem_range_self)
  exact ⟨x, rfl, by rwa [hf.nhds_eq_comap, ← map_le_iff_le_comap]⟩

/-- **The restriction of a map over the range of an inducing map is proper when its pullback
is.** If `f ∘ i = j ∘ f'`, where `i` and `j` are inducing and the range of `i` is the preimage
under `f` of the range of `j`, and `f'` is proper, then the restriction of `f` over the range of
`j` is proper. This is a converse of `IsProperMap.of_isEmbedding_of_range_eq`. -/
theorem IsProperMap.restrictPreimage_range_of_isInducing {X' Y' : Type*} [TopologicalSpace X']
    [TopologicalSpace Y'] {f' : X' → Y'} {i : X' → X} {j : Y' → Y} (hf' : IsProperMap f')
    (hi : IsInducing i) (hj : IsInducing j) (hcomm : f ∘ i = j ∘ f')
    (hrange : Set.range i = f ⁻¹' Set.range j) :
    IsProperMap ((Set.range j).restrictPreimage f) := by
  -- `i` corestricts to an inducing surjection `k` onto the preimage, hence to a quotient map.
  let k : X' → f ⁻¹' Set.range j := fun x' ↦ ⟨i x', f' x', (congrFun hcomm x').symm⟩
  have hk : IsInducing k := IsInducing.subtypeVal.of_comp_iff.mp hi
  have hk_surj : Function.Surjective k := by
    rintro ⟨x, hx⟩
    obtain ⟨x', rfl⟩ := hrange.ge hx
    exact ⟨x', rfl⟩
  -- `j` corestricts to an inducing surjection onto its range, which is proper.
  have hind : IsInducing (Set.rangeFactorization j) := IsInducing.subtypeVal.of_comp_iff.mp hj
  have hj' : IsProperMap (Set.rangeFactorization j) :=
    hind.isProperMap_iff_isClosed_range.mpr
      (Set.rangeFactorization_surjective.range_eq ▸ isClosed_univ)
  have h : (Set.range j).restrictPreimage f ∘ k = Set.rangeFactorization j ∘ f' :=
    funext fun x' ↦ Subtype.ext (congrFun hcomm x')
  have hgk : IsProperMap ((Set.range j).restrictPreimage f ∘ k) := by
    rw [h]
    exact hj'.comp hf'
  refine isProperMap_of_comp_of_surj hk.continuous ?_ hgk hk_surj
  exact (hk.isQuotientMap_of_surjective hk_surj).continuous_iff.mpr hgk.continuous

/-- **Proper maps are stable under base change.** If `f : X → Y` is proper and `g : Z → Y` is
continuous, the projection from the fiber product `X ×_Y Z` to `Z` is proper. The fiber product is
the preimage of the graph of `g` under the proper map `Prod.map f id`. -/
theorem IsProperMap.pullback_snd {f : X → Y} {g : Z → Y} (hf : IsProperMap f)
    (hg : Continuous g) : IsProperMap (Function.Pullback.snd : f.Pullback g → Z) := by
  refine (hf.prodMap isProperMap_id).of_isEmbedding_of_range_eq
    IsEmbedding.subtypeVal.isInducing
    (Function.LeftInverse.isEmbedding (f := Prod.snd) (fun _ ↦ rfl) continuous_snd
      (hg.prodMk continuous_id)) (funext fun p ↦ Prod.ext p.property rfl) ?_
  ext ⟨x, z⟩
  constructor
  · rintro ⟨p, hp⟩
    rw [← hp]
    exact ⟨p.val.2, Prod.ext p.property.symm rfl⟩
  · rintro ⟨z', h⟩
    obtain rfl : z' = z := congrArg Prod.snd h
    exact ⟨⟨(x, z'), (congrArg Prod.fst h).symm⟩, rfl⟩

/-- **Ultrafilter convergence for a proper map evaluated at a variable first coordinate.** If
`h : T × Y → W` is proper with `T` Hausdorff, `t ↦ h (t, y)` is independent of `t` for `y ∈ A`,
`φ : Z → T` is continuous away from `q ⁻¹' A`, and `h (φ z, q z)` tends to `w₀` along an
ultrafilter `𝒰`, then `q` tends along `𝒰` to some `y₁` such that `h (φ z₁, q z₁) = w₀` at every
cluster limit `z₁` of `𝒰` with `q z₁ = y₁`. -/
theorem IsProperMap.exists_tendsto_of_tendsto_apply_prodMk {T : Type*} [TopologicalSpace T]
    [T2Space T] {h : T × Y → W} (hh : IsProperMap h) {A : Set Y}
    (hA : ∀ t₁ t₂, ∀ y ∈ A, h (t₁, y) = h (t₂, y)) {q : Z → Y} {φ : Z → T}
    (hφ : ∀ z, q z ∉ A → ContinuousAt φ z) {𝒰 : Ultrafilter Z} {w₀ : W}
    (hw₀ : Tendsto (fun z ↦ h (φ z, q z)) 𝒰 (𝓝 w₀)) :
    ∃ y₁, Tendsto q 𝒰 (𝓝 y₁) ∧
      ∀ z₁ : Z, q z₁ = y₁ → (𝒰 : Filter Z) ≤ 𝓝 z₁ → h (φ z₁, q z₁) = w₀ := by
  have hmap : Tendsto h (Ultrafilter.map (fun z ↦ (φ z, q z)) 𝒰) (𝓝 w₀) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    exact hw₀
  obtain ⟨⟨t₁, y₁⟩, hty₁, hle⟩ := hh.ultrafilter_le_nhds_of_tendsto hmap
  rw [Ultrafilter.coe_map, nhds_prod_eq, ← Tendsto, tendsto_prod_iff'] at hle
  refine ⟨y₁, hle.2, fun z₁ hqz₁ hz₁ ↦ ?_⟩
  by_cases hy₁A : y₁ ∈ A
  · rw [hqz₁, hA (φ z₁) t₁ _ hy₁A, hty₁]
  · have hqz₁A : q z₁ ∉ A := hqz₁ ▸ hy₁A
    have hφ_eq : φ z₁ = t₁ := tendsto_nhds_unique ((hφ z₁ hqz₁A).mono_left hz₁) hle.1
    rw [hφ_eq, hqz₁, hty₁]

/-- A parameter-preserving map `(p, x) ↦ (p, G (p, x))` whose slices are injective, from a
product with a compact second factor to a Hausdorff space, is a closed embedding. Its image is the
projection along the compact factor of a closed set, so it is closed. This applies to the track of
an isotopy of a compact space, run over any parameter space. -/
theorem Continuous.isClosedEmbedding_fst_prod {P : Type*} [TopologicalSpace P] [CompactSpace X]
    [T2Space Y] {G : P × X → Y} (hG : Continuous G)
    (hinj : ∀ p, Function.Injective fun x => G (p, x)) :
    IsClosedEmbedding fun q : P × X => (q.1, G q) := by
  refine .of_continuous_injective_isClosedMap (continuous_fst.prodMk hG) ?_ ?_
  · rintro ⟨p, x⟩ ⟨p', x'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact Prod.ext rfl (hinj p h)
  · intro C hC
    -- The image is the projection along `X` of a closed subset of `(P × Y) × X`.
    have himage : (fun q : P × X => (q.1, G q)) '' C =
        Prod.fst '' {r : (P × Y) × X | (r.1.1, r.2) ∈ C ∧ G (r.1.1, r.2) = r.1.2} := by
      ext ⟨p, y⟩
      constructor
      · rintro ⟨⟨p', x⟩, hx, h⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨((p', G (p', x)), x), ⟨hx, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨p', y'⟩, x⟩, ⟨hx, hy⟩, h⟩
        simp only [Prod.mk.injEq] at h hy
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨(p', x), hx, by simp [hy]⟩
    rw [himage]
    exact isClosedMap_fst_of_compactSpace _
      ((hC.preimage (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))

namespace TauCeti

/-- The inclusion of a subset `s ⊆ X` is proper if and only if `s` is closed. -/
@[simp]
theorem isProperMap_subtypeVal_iff {s : Set X} : IsProperMap ((↑) : s → X) ↔ IsClosed s := by
  rw [IsInducing.subtypeVal.isProperMap_iff_isClosed_range, Subtype.range_coe]

/-- If the point `x` is closed in `X`, the section `y ↦ (x, y)` into `X × Y` is proper. -/
theorem _root_.IsClosed.isProperMap_prodMk_left {x : X} (hx : IsClosed {x}) :
    IsProperMap (fun y : Y ↦ (x, y)) :=
  isProperMap_of_isClosedMap_of_inj (.prodMk_right x) (Prod.mk_right_injective x)
    fun _ hK ↦ Set.singleton_prod ▸ hx.prod hK

/-- If the point `y` is closed in `Y`, the section `x ↦ (x, y)` into `X × Y` is proper. -/
theorem _root_.IsClosed.isProperMap_prodMk_right {y : Y} (hy : IsClosed {y}) :
    IsProperMap (fun x : X ↦ (x, y)) :=
  isProperMap_of_isClosedMap_of_inj (.prodMk_left y) (Prod.mk_left_injective y)
    fun _ hK ↦ Set.prod_singleton ▸ hK.prod hy

/-- **Properness on a finite closed cover of the source.** If finitely many closed sets `s i` cover
`X`, then `f : X → Y` is proper if and only if its restriction `Set.domRestrict (s i) f` to each
piece is proper. -/
theorem isProperMap_iff_domRestrict_of_iUnion_eq_univ {ι : Type*} [Finite ι] {s : ι → Set X}
    (hs : ∀ i, IsClosed (s i)) (hcov : ⋃ i, s i = Set.univ) :
    IsProperMap f ↔ ∀ i, IsProperMap ((s i).domRestrict f) := by
  refine ⟨fun hf i ↦ hf.restrict (hs i), fun hall ↦ ?_⟩
  have hpre (D : Set Y) :
      f ⁻¹' D = ⋃ i, ((↑) : s i → X) '' ((s i).domRestrict f ⁻¹' D) := by
    simp_rw [Set.domRestrict_eq, Set.preimage_comp, Subtype.image_preimage_coe, ← Set.iUnion_inter,
      hcov, Set.univ_inter]
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨?_, ?_, ?_⟩
  · refine continuous_iff_isClosed.2 fun D hD ↦ ?_
    rw [hpre]
    exact isClosed_iUnion_of_finite fun i ↦
      (hs i).isClosedEmbedding_subtypeVal.isClosedMap _ (hD.preimage (hall i).continuous)
  · intro E hE
    have himg : f '' E = ⋃ i, (s i).domRestrict f '' (((↑) : s i → X) ⁻¹' E) := by
      simp_rw [Set.image_domRestrict, ← Set.image_iUnion, ← Set.inter_iUnion, hcov, Set.inter_univ]
    rw [himg]
    exact isClosed_iUnion_of_finite fun i ↦
      (hall i).isClosedMap _ (hE.preimage continuous_subtypeVal)
  · intro y
    rw [hpre]
    exact isCompact_iUnion fun i ↦
      ((hall i).isCompact_preimage isCompact_singleton).image continuous_subtypeVal

/-- **Properness on a binary closed cover of the source.** If closed sets `s` and `t` cover `X`,
then `f : X → Y` is proper if and only if its restrictions to `s` and to `t` are proper. -/
theorem _root_.IsClosed.isProperMap_iff_domRestrict_of_union_eq_univ {s t : Set X} (hs : IsClosed s)
    (ht : IsClosed t) (hst : s ∪ t = Set.univ) :
    IsProperMap f ↔ IsProperMap (s.domRestrict f) ∧ IsProperMap (t.domRestrict f) := by
  have hcov : (⋃ b : Bool, cond b s t) = Set.univ := Set.union_eq_iUnion.symm.trans hst
  rw [isProperMap_iff_domRestrict_of_iUnion_eq_univ (fun b ↦ by cases b <;> assumption) hcov,
    Bool.forall_bool, Bool.cond_true, Bool.cond_false, and_comm]

end TauCeti
