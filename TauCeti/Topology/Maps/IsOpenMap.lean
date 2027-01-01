/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.OrderClosed
import TauCeti.Data.Set.Prod
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Open maps: iterates, homeomorphisms onto images and fiber maxima

Every iterate `f^[n]` of an open map `f` is an open map (`IsOpenMap.iterate`), the open-map
counterpart of Mathlib's `Continuous.iterate`. An open map followed by an inducing map is open onto
its range (`IsOpenMap.rangeFactorization_comp`).

An open map that is continuous and injective on an open set `s` is an open embedding on `s`
(`IsOpenMap.isOpenEmbedding_domRestrict`), so it identifies `s` with its image
(`IsOpenMap.homeomorphImage`). This is the form in which a covering
map, such as the quotient map from `ℝⁿ` to a torus, identifies an open set of the cover on which it
is injective with its image downstairs. It is the open-map counterpart of Mathlib's
`Topology.IsEmbedding.homeomorphImage`, which needs `f` to be an embedding everywhere.

A continuous injection `f` into a Hausdorff space is open at `x` as soon as `f x` has a
neighbourhood that is the image of a compact set
(`Continuous.nhds_le_map_nhds_of_isCompact_of_image_mem_nhds`); this gives a criterion for open
embeddings (`Continuous.isOpenEmbedding_comp_of_isCompact_image_mem_nhds`).

For a continuous open map and a continuous height into a preorder with closed order relation,
the points at least as high as every point in their fiber form a closed set
(`IsOpenMap.isClosed_setOf_isMaxOn_fiber`).
-/

public section

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every iterate `f^[n]` of an open map `f` is an open map. -/
theorem IsOpenMap.iterate {f : X → X} (h : IsOpenMap f) (n : ℕ) : IsOpenMap f^[n] :=
  Nat.recOn n IsOpenMap.id fun _ ihn ↦ h.comp ihn

/-- An open map followed by an inducing map, for example an embedding, is open onto its range. -/
theorem IsOpenMap.rangeFactorization_comp {Z : Type*} [TopologicalSpace Z] {f : X → Y} {g : Y → Z}
    (hf : IsOpenMap f) (hg : IsInducing g) : IsOpenMap (rangeFactorization (g ∘ f)) := by
  intro U hU
  obtain ⟨W, hW, hWU⟩ := hg.isOpen_iff.mp (hf U hU)
  refine isOpen_induced_iff.mpr ⟨W, hW, ?_⟩
  have hW (x : X) : g (f x) ∈ W ↔ f x ∈ f '' U := Set.ext_iff.mp hWU (f x)
  ext ⟨_, x, rfl⟩
  refine (hW x).trans ⟨fun ⟨x', hx', h⟩ ↦ ⟨x', hx', Subtype.ext (congrArg g h)⟩, ?_⟩
  rintro ⟨x', hx', h⟩
  have h : g (f x') = g (f x) := congrArg Subtype.val h
  exact (hW x).mp (h ▸ (hW x').mpr (mem_image_of_mem f hx'))

/-- **Compact neighbourhoods in the image make a continuous injection open at a point.** Let `f`
be a continuous injective map into a Hausdorff space, and `C` a compact set whose image is a
neighbourhood of `f x`. Then the image under `f` of every neighbourhood of `x` is a neighbourhood of
`f x`. -/
theorem Continuous.nhds_le_map_nhds_of_isCompact_of_image_mem_nhds [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) {C : Set X} (hC : IsCompact C) {x : X}
    (h : f '' C ∈ 𝓝 (f x)) : 𝓝 (f x) ≤ Filter.map f (𝓝 x) := by
  intro s hs
  obtain ⟨N, hNs, hN, hxN⟩ := mem_nhds_iff.1 (Filter.mem_map.1 hs)
  -- The image of `C \ N` is compact, hence closed, and does not contain `f x`.
  have hcl := ((hC.diff hN).image hf).isClosed
  have hmem : f x ∉ f '' (C \ N) := fun ⟨y, ⟨_, hy⟩, hxy⟩ ↦ hy (hinj hxy ▸ hxN)
  filter_upwards [h, hcl.isOpen_compl.mem_nhds hmem] with y hy hyN
  obtain ⟨z, hz, hzy⟩ := hy
  have hzN : z ∈ N := by_contra fun h' ↦ hyN ⟨z, ⟨hz, h'⟩, hzy⟩
  exact hzy ▸ hNs hzN

/-- **Open embeddings from compact neighbourhoods in the image.** Let `f` be a continuous injective
map into a Hausdorff space and `g` an open embedding. If every point `f (g z)` has a neighbourhood
that is the image under `f` of a compact set, then `f ∘ g` is an open embedding. -/
theorem Continuous.isOpenEmbedding_comp_of_isCompact_image_mem_nhds [T2Space Y] {Z : Type*}
    [TopologicalSpace Z] {f : X → Y} (hf : Continuous f) (hinj : Function.Injective f) {g : Z → X}
    (hg : IsOpenEmbedding g) (h : ∀ z, ∃ C, IsCompact C ∧ f '' C ∈ 𝓝 (f (g z))) :
    IsOpenEmbedding (f ∘ g) := by
  refine .of_continuous_injective_isOpenMap (hf.comp hg.continuous) (hinj.comp hg.injective)
    (isOpenMap_iff_nhds_le.2 fun z ↦ ?_)
  obtain ⟨C, hC, hfC⟩ := h z
  rw [← Filter.map_map, hg.map_nhds_eq]
  exact hf.nhds_le_map_nhds_of_isCompact_of_image_mem_nhds hinj hC hfC

namespace IsOpenMap

variable {f : X → Y} {s : Set X}

/-- The restriction of an open map `f` to an open set `s` on which it is continuous and injective
is an open embedding. -/
theorem isOpenEmbedding_domRestrict (hf : IsOpenMap f) (hc : ContinuousOn f s) (hs : IsOpen s)
    (hinj : InjOn f s) : IsOpenEmbedding (s.domRestrict f) :=
  .of_continuous_injective_isOpenMap hc.domRestrict hinj.injective (hf.domRestrict hs)

/-- An open map `f` that is continuous and injective on an open set `s` restricts to a
homeomorphism from `s` onto its image `f '' s`. -/
noncomputable def homeomorphImage (hf : IsOpenMap f) (hc : ContinuousOn f s) (hs : IsOpen s)
    (hinj : InjOn f s) : s ≃ₜ f '' s :=
  (hf.isOpenEmbedding_domRestrict hc hs hinj).isEmbedding.toHomeomorph.trans <|
    .setCongr (range_domRestrict f s)

/-- The homeomorphism `s ≃ₜ f '' s` is `f`. -/
@[simp]
theorem coe_homeomorphImage_apply (hf : IsOpenMap f) (hc : ContinuousOn f s) (hs : IsOpen s)
    (hinj : InjOn f s) (x : s) : (hf.homeomorphImage hc hs hinj x : Y) = f x := by
  rw [homeomorphImage, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  simp

/-- The inverse of the homeomorphism `s ≃ₜ f '' s` is a right inverse of `f` on `f '' s`. -/
theorem apply_coe_homeomorphImage_symm_apply (hf : IsOpenMap f) (hc : ContinuousOn f s)
    (hs : IsOpen s) (hinj : InjOn f s) (y : f '' s) :
    f ((hf.homeomorphImage hc hs hinj).symm y : X) = y := by
  rw [← coe_homeomorphImage_apply hf hc hs hinj, Homeomorph.apply_symm_apply]

/-- For a continuous open map and a continuous height into a preorder with closed order
relation, the points at least as high as every point in their fiber form a closed set. -/
theorem isClosed_setOf_isMaxOn_fiber {H : Type*} [Preorder H] [TopologicalSpace H]
    [OrderClosedTopology H] {h : X → H} (hf : IsOpenMap f) (hc : Continuous f)
    (hh : Continuous h) : IsClosed {x | IsMaxOn h (f ⁻¹' {f x}) x} := by
  let F : Set (X × X) := {p | h p.1 ≤ h p.2}
  have hF : IsClosed F := isClosed_le (hh.comp continuous_fst) (hh.comp continuous_snd)
  let W := (fun z ↦ (f z, z)) ⁻¹' kernImage (Prod.map f id) F
  have hW : IsClosed W :=
    (isOpenMap_iff_kernImage.mp (hf.prodMap IsOpenMap.id) hF).preimage
      (hc.prodMk continuous_id)
  have hEq : W = {x | IsMaxOn h (f ⁻¹' {f x}) x} := by
    ext x
    simp only [W, mem_preimage, mk_mem_kernImage_prodMap_id, F, mem_ofPred_eq,
      isMaxOn_iff, mem_singleton_iff]
  exact hEq ▸ hW

end IsOpenMap
