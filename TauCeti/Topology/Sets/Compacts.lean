/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Sets.BaseChangeNhds
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.Compactness.LocallyCompact
public import TauCeti.Topology.Sets.Opens

/-!
# Images and preimages of compact sets

Mathlib's `TopologicalSpace.Compacts.properPreimage hf : Compacts β → Compacts α` takes a compact
set to its preimage under a proper map `f : α → β`. This file records that it is functorial in
`f` and preserves `⊥`, `⊔` and `⊓`. It is the operation through which the cohomology with compact
supports of a space, a colimit over its compact subsets, is contravariant in proper maps. With no
hypothesis on the spaces, the preimages of the open neighbourhoods of `K` are cofinal among the
open neighbourhoods of `f⁻¹(K)` (`TopologicalSpace.Compacts.baseChangeOpenNhdsByProperPreimage`),
as Mathlib shows for compact neighbourhoods when the target is locally compact Hausdorff. It also
records that Mathlib's image `TopologicalSpace.Compacts.map` is monotone, which makes cohomology
with compact supports covariant in open embeddings, and that it preserves `⊥` and `⊔`, and `⊓` for
an injective map, for which it is undone by taking preimages
(`TopologicalSpace.Compacts.preimage_map`). When the source is locally compact, every compact
neighbourhood of `f(K)` is a neighbourhood of `f(K')` for some compact neighbourhood `K'` of `K`
(`TopologicalSpace.Compacts.exists_mem_compactNhds_mem_compactNhds_map`), so the images of the
compact neighbourhoods of `K` are cofinal among the compact neighbourhoods of `f(K)`
(`TopologicalSpace.Compacts.exists_map_le_of_mem_compactNhds`). A compact set lies in one member
of a directed open cover (`TopologicalSpace.Compacts.exists_subset_of_iSup_eq_top`). A compact set
whose interior contains `K` is a compact neighbourhood of `K`
(`TopologicalSpace.Compacts.compactNhdsOfSubsetInterior`); in a weakly locally compact space every
compact set has one, and a compact neighbourhood of `K` is one of every smaller compact set
(`TopologicalSpace.Compacts.compactNhds_anti`). Open sets containing two compact sets
together contain their union (`TopologicalSpace.Compacts.coe_sup_subset_coe_sup`). In an R₁
space, for instance a Hausdorff space, a compact set covered by two open sets is the union of two
compact sets, one inside each of them (`TopologicalSpace.Compacts.exists_sup_eq_of_subset_union`),
and a compact set `K` covered by any family of open sets lies under the union of finitely many
compact subsets of `K`, each inside a member of the family
(`TopologicalSpace.Compacts.exists_finset_le_sup_of_subset_iUnion`). If a
property of compact sets holds for every compact set inside some neighbourhood of each point of
`K`, then `K` lies under the union of finitely many compact subsets of `K` all of whose compact
subsets have the property (`TopologicalSpace.Compacts.exists_finset_le_sup_of_forall_mem_nhds`).
Lying in a single member of a family of sets is such a property at every point which has a member
of the family as a neighbourhood
(`TopologicalSpace.Compacts.exists_mem_nhds_forall_exists_subset`).
The coercion of compact sets to sets is a monotone map (`TopologicalSpace.Compacts.coeOrderHom`).
In a Hausdorff space, viewing a compact set as a closed set is monotone, and so a functor
(`TopologicalSpace.Compacts.toClosedsFunctor`). In a
locally compact space, a closed set disjoint from a compact set `K` misses some compact
neighbourhood of `K` (`TopologicalSpace.Compacts.exists_mem_compactNhds_disjoint`); local homology
along `K` is the colimit over the compact neighbourhoods of `K`.
A compact open set is nonempty exactly when it is not `⊥`
(`TopologicalSpace.CompactOpens.coe_nonempty`), as Mathlib records for compact sets.
`TopologicalSpace.Compacts.mem_inf_compl_toCloseds` describes the intersection of an open set with
the open complement of a compact set of a Hausdorff space. Finally, inducing maps pull back compact
sets contained in their range (`IsInducing.preimageCompacts`), so for an embedding `f` and open
sets `V`, `W` with `f(V) ⊆ W`, `W` inside the range of `f` and `f⁻¹(W) ⊆ V`, taking images is an
order isomorphism from the compact subsets of `V` to those of `W`
(`IsEmbedding.compactsInsideOrderIso`).

In a compact Hausdorff space, a finite categorical product of compact sets is their intersection
(`TopologicalSpace.Compacts.coe_piObj`), so it lies in the product of any open sets containing
its factors (`TopologicalSpace.Compacts.coe_piObj_subset_piObj`).
-/

public section

open Set Topology

namespace TopologicalSpace.Compacts

section ProperPreimage

universe u

variable {α β γ : Type u} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

@[simp]
lemma mem_properPreimage {f : α → β} {hf : IsProperMap f} {K : Compacts β} {x : α} :
    x ∈ properPreimage hf K ↔ f x ∈ K :=
  Iff.rfl

@[simp]
lemma properPreimage_id (K : Compacts α) : properPreimage isProperMap_id K = K :=
  (rfl)

lemma properPreimage_comp {f : α → β} {g : β → γ} (hf : IsProperMap f) (hg : IsProperMap g)
    (K : Compacts γ) :
    properPreimage (hg.comp hf) K = properPreimage hf (properPreimage hg K) :=
  (rfl)

@[simp]
lemma properPreimage_bot {f : α → β} (hf : IsProperMap f) : properPreimage hf ⊥ = ⊥ :=
  Compacts.ext preimage_empty

@[simp]
lemma properPreimage_sup {f : α → β} (hf : IsProperMap f) (K L : Compacts β) :
    properPreimage hf (K ⊔ L) = properPreimage hf K ⊔ properPreimage hf L :=
  Compacts.ext preimage_union

@[simp]
lemma properPreimage_inf [T2Space α] [T2Space β] {f : α → β} (hf : IsProperMap f)
    (K L : Compacts β) :
    properPreimage hf (K ⊓ L) = properPreimage hf K ⊓ properPreimage hf L :=
  Compacts.ext preimage_inter

/-- The preimage under a proper map `f` of an open neighbourhood of `K`, as an open neighbourhood
of `f⁻¹(K)`: the open-neighbourhood counterpart of Mathlib's
`baseChangeCompactNhdsByProperPreimage`. The body is exposed, as for Mathlib's `Opens.map`, so that
the underlying open set is the preimage by definition. -/
@[expose] def baseChangeOpenNhdsByProperPreimage {f : α → β} (hf : IsProperMap f) (K : Compacts β)
    (U : K.openNhds) : (properPreimage hf K).openNhds :=
  ⟨⟨f ⁻¹' U.val, U.val.isOpen.preimage hf.continuous⟩, by
    rw [openNhds, mem_ofPred_eq, Opens.coe_mk, coe_properPreimage]
    exact preimage_mono U.property⟩

@[simp]
lemma coe_baseChangeOpenNhdsByProperPreimage {f : α → β} (hf : IsProperMap f) {K : Compacts β}
    (U : K.openNhds) :
    ((baseChangeOpenNhdsByProperPreimage hf K U : Opens α) : Set α) = f ⁻¹' U.val :=
  (rfl)

lemma baseChangeOpenNhdsByProperPreimage_mono {f : α → β} (hf : IsProperMap f) (K : Compacts β) :
    Monotone (baseChangeOpenNhdsByProperPreimage hf K) :=
  fun _ _ h ↦ preimage_mono h

/-- The preimages under a proper map `f` of the open neighbourhoods of `K` are cofinal among the
open neighbourhoods of `f⁻¹(K)`: since `f` is closed, an open neighbourhood `V` of `f⁻¹(K)`
contains the preimage of the open neighbourhood `Set.kernImage f V` of `K`. Unlike the
`Functor.Initial` instance for `baseChangeCompactNhdsByProperPreimage_mono`, this needs no
separation or local compactness hypothesis. -/
instance {f : α → β} (hf : IsProperMap f) (K : Compacts β) :
    (baseChangeOpenNhdsByProperPreimage_mono hf K).functor.Initial := by
  rw [Monotone.initial_functor_iff]
  exact fun V ↦ ⟨⟨⟨kernImage f V.val, isClosedMap_iff_kernImage.mp hf.isClosedMap V.val.isOpen⟩,
    subset_kernImage_iff.mpr (coe_properPreimage hf K ▸ V.property)⟩,
    subset_kernImage_iff.mp subset_rfl⟩

end ProperPreimage

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

/-- The image of compact sets under a continuous map is monotone. -/
lemma map_mono (f : α → β) (hf : Continuous f) : Monotone (Compacts.map f hf) :=
  fun _ _ h ↦ image_mono h

@[simp]
lemma map_bot (f : α → β) (hf : Continuous f) : Compacts.map f hf ⊥ = ⊥ :=
  Compacts.ext (image_empty f)

@[simp]
lemma map_sup (f : α → β) (hf : Continuous f) (K L : Compacts α) :
    Compacts.map f hf (K ⊔ L) = Compacts.map f hf K ⊔ Compacts.map f hf L :=
  Compacts.ext (image_union f K L)

/-- An injective map takes the intersection of two compact sets to the intersection of their
images. -/
@[simp]
lemma map_inf [T2Space α] [T2Space β] (f : α → β) (hf : Continuous f) (hinj : f.Injective)
    (K L : Compacts α) :
    Compacts.map f hf (K ⊓ L) = Compacts.map f hf K ⊓ Compacts.map f hf L :=
  Compacts.ext (image_inter hinj)

/-- The preimage under an injective map of the image of a compact set is the set itself. -/
lemma preimage_map {f : α → β} (hf : Continuous f) (hinj : f.Injective) (K : Compacts α) :
    f ⁻¹' (Compacts.map f hf K : Set β) = K := by
  rw [coe_map, hinj.preimage_image]

/-- A compact set lies in one member of a directed family of open sets covering the space. -/
lemma exists_subset_of_iSup_eq_top {ι : Type*} [Nonempty ι] {U : ι → Opens α}
    (hU : Directed (· ≤ ·) U) (hcover : ⨆ i, U i = ⊤) (K : Compacts α) :
    ∃ i, (K : Set α) ⊆ U i :=
  K.isCompact.elim_directed_cover (fun i ↦ (U i : Set α)) (fun i ↦ (U i).isOpen)
    (fun x _ ↦ by simp [← Opens.coe_iSup, hcover]) (hU.mono_comp _ fun _ _ h ↦ h)

/-- The open set `U ⊓ Kᶜ` cut out of an open set `U` by a compact set `K` of a Hausdorff space is
the set difference `U ∖ K`. -/
lemma mem_inf_compl_toCloseds [T2Space α] {U : Opens α} {K : Compacts α} {x : α} :
    x ∈ U ⊓ K.toCloseds.compl ↔ x ∈ (U : Set α) \ K :=
  Iff.rfl

/-- A compact set `L` whose interior contains `K`, as a compact neighbourhood of `K`. The body is
exposed, as for Mathlib's `compactNhdsMkOfOpens`, so that the underlying compact set is `L` by
definition. -/
@[expose] def compactNhdsOfSubsetInterior {K : Compacts α} (L : Compacts α)
    (h : (K : Set α) ⊆ interior L) : K.compactNhds :=
  compactNhdsMkOfOpens L ⟨interior L, isOpen_interior⟩ h interior_subset

@[simp]
lemma coe_compactNhdsOfSubsetInterior {K : Compacts α} (L : Compacts α)
    (h : (K : Set α) ⊆ interior L) : (compactNhdsOfSubsetInterior L h : Compacts α) = L :=
  (rfl)

/-- A compact neighbourhood of a compact set is a compact neighbourhood of every smaller one. -/
lemma compactNhds_anti : Antitone (compactNhds (X := α)) :=
  fun _ _ h _ hL x ↦ hL ⟨x, h x.property⟩

/-- In a weakly locally compact space, every compact set has a compact neighbourhood. -/
instance [WeaklyLocallyCompactSpace α] (K : Compacts α) : Nonempty K.compactNhds :=
  let ⟨L, hL, hKL⟩ := exists_compact_superset K.isCompact
  ⟨compactNhdsOfSubsetInterior ⟨L, hL⟩ hKL⟩

/-- An open set containing `K` and an open set containing `L` together contain `K ⊔ L`. -/
lemma coe_sup_subset_coe_sup {K L : Compacts α} {U V : Opens α} (hK : (K : Set α) ⊆ U)
    (hL : (L : Set α) ⊆ V) : ((K ⊔ L : Compacts α) : Set α) ⊆ (U ⊔ V : Opens α) := by
  rw [coe_sup, Opens.coe_sup]
  exact union_subset_union hK hL

/-- In an `R₁` space, for instance a Hausdorff space, a compact set covered by two open sets is the
union of two compact sets, one inside each of them. -/
lemma exists_sup_eq_of_subset_union [R1Space α] {K : Compacts α} {U V : Set α} (hU : IsOpen U)
    (hV : IsOpen V) (h : (K : Set α) ⊆ U ∪ V) :
    ∃ K₁ K₂ : Compacts α, (K₁ : Set α) ⊆ U ∧ (K₂ : Set α) ⊆ V ∧ K₁ ⊔ K₂ = K := by
  obtain ⟨K₁, K₂, hK₁, hK₂, h₁, h₂, hK⟩ := K.isCompact.binary_compact_cover hU hV h
  exact ⟨⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩, h₁, h₂, Compacts.ext hK.symm⟩

/-- In an `R₁` space, for instance a Hausdorff space, a compact set `K` covered by a family `U` of
open sets lies under the union of finitely many compact subsets of `K`, each inside a member of
`U`. -/
lemma exists_finset_le_sup_of_subset_iUnion [R1Space α] {ι : Type*} {U : ι → Opens α}
    {K : Compacts α} (hK : (K : Set α) ⊆ ⋃ i, (U i : Set α)) :
    ∃ (t : Finset ι) (L : ι → Compacts α),
      (∀ i, L i ≤ K ∧ (L i : Set α) ⊆ U i) ∧ K ≤ t.sup L := by
  classical
  obtain ⟨t, ht⟩ := K.isCompact.elim_finite_subcover (fun i ↦ (U i : Set α))
    (fun i ↦ (U i).isOpen) hK
  obtain ⟨L, hL, hLU, hKL⟩ := K.isCompact.finite_compact_cover t _ (fun i _ ↦ (U i).isOpen) ht
  -- the pieces indexed outside `t` are not needed, and are taken empty
  refine ⟨t, fun i ↦ if i ∈ t then ⟨L i, hL i⟩ else ⊥, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    · refine ⟨?_, hLU i⟩
      rw [← SetLike.coe_subset_coe, coe_mk, hKL]
      exact subset_biUnion_of_mem (u := L) hi
    · exact ⟨bot_le, by simp⟩
  · rw [← SetLike.coe_subset_coe, coe_finset_sup, Finset.sup_set_eq_biUnion, hKL]
    exact iUnion₂_mono fun i hi ↦ by simp [hi]

/-- In an `R₁` space, for instance a Hausdorff space, let `p` be a property of compact sets which
holds for every compact set inside some neighbourhood of each point of a compact set `K`. Then `K`
lies under the union of finitely many compact subsets `L x` of `K`, all of whose compact subsets
have property `p`. -/
lemma exists_finset_le_sup_of_forall_mem_nhds [R1Space α] {p : Compacts α → Prop}
    {K : Compacts α} (hp : ∀ x ∈ K, ∃ N ∈ 𝓝 x, ∀ L : Compacts α, (L : Set α) ⊆ N → p L) :
    ∃ (t : Finset K) (L : K → Compacts α), (∀ x, L x ≤ K ∧ ∀ M ≤ L x, p M) ∧ K ≤ t.sup L := by
  choose N hN hNp using hp
  obtain ⟨t, L, hL, hKL⟩ := exists_finset_le_sup_of_subset_iUnion (K := K)
    (U := fun x : K ↦ ⟨interior (N x x.property), isOpen_interior⟩)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hN x hx)⟩
  exact ⟨t, L, fun x ↦ ⟨(hL x).1, fun M hM ↦ hNp x x.property M <|
    (SetLike.coe_subset_coe.2 hM).trans ((hL x).2.trans interior_subset)⟩, hKL⟩

/-- If a member of a family `U` of sets is a neighbourhood of `x`, then `x` has a neighbourhood
all of whose compact subsets lie in a single member of `U`. This is the local hypothesis of
`TopologicalSpace.Compacts.exists_finset_le_sup_of_forall_mem_nhds` for the property of lying in a
member of `U`. -/
lemma exists_mem_nhds_forall_exists_subset {ι : Type*} {U : ι → Set α} {x : α}
    (h : ∃ i, U i ∈ 𝓝 x) :
    ∃ N ∈ 𝓝 x, ∀ L : Compacts α, (L : Set α) ⊆ N → ∃ i, (L : Set α) ⊆ U i :=
  let ⟨i, hi⟩ := h
  ⟨U i, hi, fun _ hL ↦ ⟨i, hL⟩⟩

variable (α) in
/-- The coercion `K ↦ (K : Set α)` of compact sets to sets, as a monotone map. -/
@[expose] def coeOrderHom : Compacts α →o Set α :=
  ⟨SetLike.coe, fun _ _ ↦ id⟩

@[simp]
lemma coeOrderHom_apply (K : Compacts α) : coeOrderHom α K = (K : Set α) :=
  (rfl)

lemma toCloseds_mono [T2Space α] : Monotone (Compacts.toCloseds (X := α)) :=
  fun _ _ h ↦ h

@[simp]
lemma toCloseds_top [T2Space α] [CompactSpace α] : (⊤ : Compacts α).toCloseds = ⊤ :=
  Closeds.ext (by simp)

open CategoryTheory in
variable (α) in
/-- A compact subset of a Hausdorff space as a closed subset, functorially for inclusions. -/
abbrev toClosedsFunctor [T2Space α] : Compacts α ⥤ Closeds α :=
  toCloseds_mono.functor

section CompactNhds

variable [LocallyCompactSpace α]

/-- In a locally compact space, a closed set disjoint from a compact set `K` misses some compact
neighbourhood of `K`. -/
lemma exists_mem_compactNhds_disjoint (K : Compacts α) {T : Set α} (hT : IsClosed T)
    (hKT : Disjoint (K : Set α) T) : ∃ L ∈ K.compactNhds, Disjoint (L : Set α) T := by
  obtain ⟨L, hL, hKL, hLT⟩ := exists_compact_between K.isCompact hT.isOpen_compl
    hKT.subset_compl_right
  exact ⟨⟨L, hL⟩, fun x ↦ mem_interior_iff_mem_nhds.1 (hKL x.property),
    disjoint_compl_left.mono_left hLT⟩

/-- For a continuous map `f` out of a locally compact space, every compact neighbourhood `L` of
the image `f(K)` of a compact set `K` is a neighbourhood of the image `f(K')` of some compact
neighbourhood `K'` of `K`. -/
lemma exists_mem_compactNhds_mem_compactNhds_map {f : α → β} (hf : Continuous f) {K : Compacts α}
    {L : Compacts β} (hL : L ∈ (Compacts.map f hf K).compactNhds) :
    ∃ K' ∈ K.compactNhds, L ∈ (Compacts.map f hf K').compactNhds := by
  obtain ⟨U, hKU, hUL⟩ := exists_open_set_nhds_of_mem_compactsNhds hL
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between K.isCompact (U.isOpen.preimage hf)
    (image_subset_iff.mp hKU)
  exact ⟨⟨K', hK'⟩, fun x ↦ mem_interior_iff_mem_nhds.mp (hKK' x.property),
    fun y ↦ Filter.mem_of_superset (U.isOpen.mem_nhds (image_subset_iff.mpr hK'U y.property)) hUL⟩

/-- In a locally compact space, the images of the compact neighbourhoods of `K` under a continuous
map `f` are cofinal among the compact neighbourhoods of `f(K)`: every compact neighbourhood of
`f(K)` contains the image of a compact neighbourhood of `K`. The images need not themselves be
neighbourhoods of `f(K)`. -/
lemma exists_map_le_of_mem_compactNhds {f : α → β} (hf : Continuous f) {K : Compacts α}
    {L : Compacts β} (hL : L ∈ (Compacts.map f hf K).compactNhds) :
    ∃ K' ∈ K.compactNhds, Compacts.map f hf K' ≤ L :=
  let ⟨K', hK', hL'⟩ := exists_mem_compactNhds_mem_compactNhds_map hf hL
  ⟨K', hK', subset_of_mem_compactNhds hL'⟩

end CompactNhds

section PiObj

open CategoryTheory Limits

variable [CompactSpace α] [T2Space α] {J : Type*} [Finite J]

/-- In a compact Hausdorff space, a finite product of compact sets, in the category of compact
sets, is their intersection. -/
@[simp, norm_cast]
theorem coe_piObj (K : J → Compacts α) : ((∏ᶜ K : Compacts α) : Set α) = ⋂ j, (K j : Set α) := by
  let L : Compacts α :=
    ⟨⋂ j, (K j : Set α), (isClosed_iInter fun j ↦ (K j).isCompact.isClosed).isCompact⟩
  exact (Set.subset_iInter fun j ↦ leOfHom (Pi.π K j)).antisymm
    (leOfHom (Pi.lift fun j ↦ homOfLE (Set.iInter_subset _ j) : L ⟶ ∏ᶜ K))

/-- A finite product of compact sets lies in the product of open sets containing them: both are
the intersections of their factors. -/
theorem coe_piObj_subset_piObj {K : J → Compacts α} {U : J → Opens α}
    (h : ∀ j, (K j : Set α) ⊆ U j) : ((∏ᶜ K : Compacts α) : Set α) ⊆ (∏ᶜ U : Opens α) := by
  rw [coe_piObj, Opens.coe_piObj]
  exact Set.iInter_mono h

end PiObj

end TopologicalSpace.Compacts

namespace TopologicalSpace.NonemptyCompacts

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The range of the inclusion into closed sets consists of the nonempty compact sets. -/
@[simp] theorem range_toCloseds : range (toCloseds (X := X)) =
    {F : Closeds X | IsCompact (F : Set X) ∧ (F : Set X).Nonempty} := by
  ext F
  constructor
  · rintro ⟨K, rfl⟩
    simp only [mem_ofPred_eq, coe_toCloseds]
    exact ⟨K.isCompact, K.nonempty⟩
  · rintro ⟨hcompact, hnonempty⟩
    exact ⟨⟨⟨F, hcompact⟩, hnonempty⟩, Closeds.ext (by simp)⟩

end TopologicalSpace.NonemptyCompacts

namespace TopologicalSpace.CompactOpens

variable {α : Type*} [TopologicalSpace α]

/-- A compact open set is nonempty exactly when it is not `⊥`. -/
@[simp]
theorem coe_nonempty {K : CompactOpens α} : (K : Set α).Nonempty ↔ K ≠ ⊥ := by
  rw [← ne_empty_iff_nonempty, ← coe_bot, Ne, Ne, SetLike.coe_set_eq]

end TopologicalSpace.CompactOpens

namespace Topology.IsInducing

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {f : α → β}

/-- The compact preimage of a compact set contained in the range of an inducing map.
Its carrier is definitionally the preimage, as for `Compacts.compactNhdsOfSubsetInterior`. -/
@[expose, simps] def preimageCompacts (hf : IsInducing f) {S : Set β} (hS : IsCompact S)
    (hSf : S ⊆ Set.range f) : TopologicalSpace.Compacts α :=
  ⟨f ⁻¹' S, hf.isCompact_preimage' hS hSf⟩

lemma subset_map_preimageCompacts (hf : IsInducing f) {S : Set β} (hS : IsCompact S)
    (hSf : S ⊆ Set.range f) :
    S ⊆ ((hf.preimageCompacts hS hSf).map f hf.continuous : Set β) :=
  (Set.image_preimage_eq_of_subset hSf).ge

end Topology.IsInducing

namespace Topology.IsEmbedding

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {f : α → β}

/-- For an embedding `f` and open sets `V ⊆ α`, `W ⊆ β` with `f(V) ⊆ W`, `W` inside the range of
`f` and `f⁻¹(W) ⊆ V`, taking images is an order isomorphism from the compact subsets of `V` to
those of `W`; its inverse takes preimages (`IsInducing.preimageCompacts`). -/
@[expose, simps]
def compactsInsideOrderIso (hf : IsEmbedding f) {V : TopologicalSpace.Opens α}
    {W : TopologicalSpace.Opens β} (h : f '' V ⊆ W) (hW : (W : Set β) ⊆ Set.range f)
    (hV : f ⁻¹' W ⊆ V) : ↥V.compactsInside ≃o ↥W.compactsInside where
  toFun K := ⟨TopologicalSpace.Compacts.map f hf.continuous K.val,
    (Set.image_mono K.property).trans h⟩
  invFun K := ⟨hf.isInducing.preimageCompacts K.val.isCompact (K.property.trans hW),
    (Set.preimage_mono K.property).trans hV⟩
  left_inv _ := Subtype.ext (TopologicalSpace.Compacts.ext (hf.injective.preimage_image _))
  right_inv K := Subtype.ext
    (TopologicalSpace.Compacts.ext (Set.image_preimage_eq_of_subset (K.property.trans hW)))
  map_rel_iff' := Set.image_subset_image_iff hf.injective

end Topology.IsEmbedding
