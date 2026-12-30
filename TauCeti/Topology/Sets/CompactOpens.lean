/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.CocompactMap
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.Spectral.Hom
public import Mathlib.Topology.Spectral.Prespectral
public import TauCeti.Topology.LocallyConstant.Compact
public import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Slices of compact open subsets of a product, preimages, and compact opens in prespectral spaces

A compact open set `K ⊆ X × Y` has, at each point `x : X`, the slice `K_x = {y | (x, y) ∈ K}`,
which is again compact open (`TopologicalSpace.CompactOpens.slice`). If `X` is quasi-separated, `K`
is a finite union of rectangles with compact open sides
(`TopologicalSpace.CompactOpens.exists_eq_finsetSup_prod`), so products of quasi-separated spaces
are quasi-separated. When `X` and `Y` are Hausdorff, `x ↦ K_x` is locally constant
(`TopologicalSpace.CompactOpens.isLocallyConstant_slice`). This is how a compact open subset of a
product of locally profinite spaces is cut into finitely many rectangles: `K` is the union of the
rectangles `{x | K_x = T} ×ˢ T` over its finitely many nonempty slices `T`
(`TopologicalSpace.CompactOpens.mem_iff_exists_sliceFiber`), and these have pairwise disjoint bases.
Conversely, any presentation of `K` as such a union determines its slices
(`TopologicalSpace.CompactOpens.slice_eq_of_mem`).

The preimage of a compact open subset of a Hausdorff space under a cocompact map, such as a proper
continuous map or a homeomorphism, is again compact open (`TopologicalSpace.CompactOpens.comap`);
this is how finitely additive functions on compact open sets are pushed forward.

In a quasi-separated space the compact open sets form a distributive lattice under union and
intersection (`TopologicalSpace.CompactOpens.instDistribLattice`), bounded when the space is
compact, and preimage along a spectral map of compact quasi-separated spaces is a bounded lattice
homomorphism (`SpectralMap.compactOpensComap`). This is the lattice of Stone duality for spectral
spaces.

In a prespectral space, whose compact open sets form a basis of the topology, every compact set
`K` inside an open set `V` lies in a compact open set between them (Mathlib's
`PrespectralSpace.exists_isCompact_and_isOpen_between`), and so every compact open subset of a
subspace `Z` contained in an open set `U` is cut out of `Z` by a compact open subset of the whole
space contained in `U` (`TopologicalSpace.CompactOpens.exists_subset_preimage_subtypeVal_eq`).

## Main definitions

* `TopologicalSpace.CompactOpens.slice`: the slice `{y | (x, y) ∈ K}` of a compact open set
  `K ⊆ X × Y` at `x : X`.
* `TopologicalSpace.CompactOpens.slices`: the finitely many slices of `K` over its projection.
* `TopologicalSpace.CompactOpens.sliceFiber`: the compact open set `{x | K_x = T}`, for `T ≠ ⊥`.
* `TopologicalSpace.CompactOpens.swap`: the compact open set `{(y, x) | (x, y) ∈ K}` for
  `K ⊆ X × Y`.
* `TopologicalSpace.CompactOpens.comap`: the preimage `f⁻¹(K)` of a compact open subset `K` of a
  Hausdorff space under a cocompact map `f`.
* `SpectralMap.compactOpensComap`: preimage along a spectral map, as a bounded lattice
  homomorphism of compact open sets.

## Main results

* `TopologicalSpace.CompactOpens.isLocallyConstant_slice`: the slices of a compact open subset of
  a product of Hausdorff spaces are locally constant.
* `TopologicalSpace.CompactOpens.slice_prod_of_mem`, `TopologicalSpace.CompactOpens.slice_sup`:
  slices of rectangles and of unions.
* `TopologicalSpace.CompactOpens.mem_iff_exists_sliceFiber`,
  `TopologicalSpace.CompactOpens.pairwiseDisjoint_sliceFiber`,
  `TopologicalSpace.CompactOpens.eq_finsetSup_sliceFiber_prod`: the decomposition of a compact open
  subset of a product into rectangles with pairwise disjoint bases.
* `TopologicalSpace.CompactOpens.exists_eq_finsetSup_prod`: if `X` is quasi-separated, every compact
  open subset of `X × Y` is a finite union of rectangles with compact open sides.
* `QuasiSeparatedSpace.prod`: the product of two quasi-separated spaces is quasi-separated.
* `TopologicalSpace.CompactOpens.isTopologicalBasis_range_coe`: in a prespectral space, the
  compact open subsets form a basis of the topology.
* `TopologicalSpace.CompactOpens.exists_subset_preimage_subtypeVal_eq`: in a prespectral space,
  every compact open subset of a subspace contained in an open set `U` is cut out by a compact open
  subset of the whole space contained in `U`.
* `TopologicalSpace.CompactOpens.le_iSup_toOpens`: in a prespectral space, every open set is the
  union of the compact open sets it contains.
* `TopologicalSpace.CompactOpens.exists_finset_le_sup_of_forall_mem`: a compact open set covered
  by compact open sets satisfying `P` is covered by finitely many of them.
* `TopologicalSpace.CompactOpens.exists_le_subset_mem`,
  `TopologicalSpace.CompactOpens.exists_le_and_subset_of_mem_iSup`: in a prespectral space, a
  point of a compact open set `W` in an open set `U` lies in a compact open set inside `W ∩ U`.
* `TopologicalSpace.CompactOpens.disjoint_coe_iff`: in a quasi-separated space, compact open sets
  are disjoint as sets exactly when they are disjoint as compact open sets.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.2, Proposition 2, p. 8
  (for `TopologicalSpace.CompactOpens.exists_subset_preimage_subtypeVal_eq`).
-/

public section

open Set

namespace TopologicalSpace.CompactOpens

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The slice `{y | (x, y) ∈ K}` of a compact open subset `K` of `X × Y` at `x : X`, a compact open
subset of `Y`. -/
def slice (K : CompactOpens (X × Y)) (x : X) : CompactOpens Y where
  carrier := Prod.mk x ⁻¹' K
  isCompact' := by
    -- `K` is stable under generalization, so its part over the closure of `x` projects to the slice
    convert (K.isCompact.inter_right (isClosed_closure (s := {x}).preimage continuous_fst)).image
      continuous_snd using 1
    ext y
    refine ⟨fun hy ↦ ⟨(x, y), ⟨hy, subset_closure rfl⟩, rfl⟩, ?_⟩
    rintro ⟨⟨z, y⟩, ⟨hzy, hz⟩, rfl⟩
    exact ((specializes_iff_mem_closure.2 hz).prod specializes_rfl).mem_open K.isOpen hzy
  isOpen' := K.isOpen.preimage (Continuous.prodMk_right x)

@[simp, norm_cast]
theorem coe_slice (K : CompactOpens (X × Y)) (x : X) :
    (K.slice x : Set Y) = Prod.mk x ⁻¹' K :=
  (rfl)

@[simp]
theorem mem_slice {K : CompactOpens (X × Y)} {x : X} {y : Y} :
    y ∈ K.slice x ↔ (x, y) ∈ K :=
  Iff.rfl

@[simp]
theorem slice_bot (x : X) : (⊥ : CompactOpens (X × Y)).slice x = ⊥ :=
  CompactOpens.ext <| by rw [coe_slice, coe_bot, coe_bot, preimage_empty]

@[simp]
theorem slice_sup (K L : CompactOpens (X × Y)) (x : X) :
    (K ⊔ L).slice x = K.slice x ⊔ L.slice x :=
  CompactOpens.ext <| by simp only [coe_slice, coe_sup, preimage_union]

@[simp]
theorem slice_prod_of_mem {U : CompactOpens X} {x : X} (hx : x ∈ U) (V : CompactOpens Y) :
    (U ×ˢ V).slice x = V :=
  CompactOpens.ext <| by rw [coe_slice, coe_prod, mk_preimage_prod_right hx]

@[simp]
theorem slice_prod_of_notMem {U : CompactOpens X} {x : X} (hx : x ∉ U) (V : CompactOpens Y) :
    (U ×ˢ V).slice x = ⊥ :=
  CompactOpens.ext <| by rw [coe_slice, coe_prod, mk_preimage_prod_right_eq_empty hx, coe_bot]

/-- The slice of a compact open subset `K` of `X × Y` at a point outside the projection of `K` is
empty. -/
theorem slice_eq_bot_of_notMem {K : CompactOpens (X × Y)} {x : X}
    (hx : x ∉ Prod.fst '' (K : Set (X × Y))) : K.slice x = ⊥ :=
  CompactOpens.ext <| by
    rw [coe_bot]
    exact eq_empty_of_forall_notMem fun _ hy ↦ hx ⟨_, hy, rfl⟩

/-- If `K` is the union of the rectangles `W i ×ˢ S i` with pairwise disjoint `W i`, then the
slice of `K` at a point of `W i` is `S i`. -/
theorem slice_eq_of_mem {K : CompactOpens (X × Y)} {ι : Type*} {s : Finset ι}
    {W : ι → CompactOpens X} {S : ι → CompactOpens Y}
    (hW : (s : Set ι).PairwiseDisjoint fun i ↦ (W i : Set X))
    (hK : ∀ x y, (x, y) ∈ K ↔ ∃ i ∈ s, x ∈ W i ∧ y ∈ S i) {i : ι} (hi : i ∈ s) {x : X}
    (hx : x ∈ W i) : K.slice x = S i := by
  refine CompactOpens.ext (Set.ext fun y ↦ ?_)
  simp only [SetLike.mem_coe, mem_slice, hK]
  refine ⟨?_, fun hy ↦ ⟨i, hi, hx, hy⟩⟩
  rintro ⟨j, hj, hxj, hyj⟩
  rwa [hW.elim_set hi hj x hx hxj]

/-- The slices of a compact open subset of a product of Hausdorff spaces are locally constant. -/
theorem isLocallyConstant_slice [T2Space X] [T2Space Y] (K : CompactOpens (X × Y)) :
    IsLocallyConstant K.slice := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ ↦ ?_
  -- A tube around `{x₀} ×ˢ K_{x₀}` inside `K`, and one around the rest of `{x₀} ×ˢ (snd '' K)`
  -- outside `K`.
  obtain ⟨u, v, hu, -, hxu, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
    (K.slice x₀).isCompact K.isOpen fun p hp ↦ by
      obtain ⟨hx, hy⟩ := mem_prod.1 hp
      rw [← Prod.mk.eta (p := p), mem_singleton_iff.1 hx]
      exact hy
  obtain ⟨u', v', hu', -, hxu', hv', huv'⟩ := generalized_tube_lemma isCompact_singleton
    ((K.isCompact.image continuous_snd).diff (K.slice x₀).isOpen)
    K.isCompact.isClosed.isOpen_compl fun p hp ↦ by
      obtain ⟨hx, -, hy⟩ := mem_prod.1 hp
      rw [← Prod.mk.eta (p := p), mem_singleton_iff.1 hx]
      exact hy
  filter_upwards [hu.mem_nhds (hxu (mem_singleton x₀)), hu'.mem_nhds (hxu' (mem_singleton x₀))]
    with x hx hx'
  refine CompactOpens.ext (Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ huv ⟨hx, hv hy⟩⟩)
  by_contra hy₀
  exact huv' ⟨hx', hv' ⟨⟨_, hy, rfl⟩, hy₀⟩⟩ hy

section T2Space

variable [T2Space X] [T2Space Y]

/-- The finitely many slices of a compact open set `K ⊆ X × Y` at the points of its projection
to `X`. -/
noncomputable def slices (K : CompactOpens (X × Y)) : Finset (CompactOpens Y) :=
  (K.isLocallyConstant_slice.finite_image_of_isCompact (K.isCompact.image continuous_fst)).toFinset

@[simp]
theorem mem_slices {K : CompactOpens (X × Y)} {T : CompactOpens Y} :
    T ∈ K.slices ↔ T ∈ K.slice '' (Prod.fst '' (K : Set (X × Y))) :=
  Set.Finite.mem_toFinset _

/-- The compact open set `{x | K_x = T}` of points of `X` at which `K ⊆ X × Y` has slice `T`, for
`T ≠ ⊥`; it is `⊥` for `T = ⊥`. -/
noncomputable def sliceFiber (K : CompactOpens (X × Y)) (T : CompactOpens Y) : CompactOpens X :=
  K.isLocallyConstant_slice.fiberCompactOpens (K.isCompact.image continuous_fst)
    (fun _ ↦ slice_eq_bot_of_notMem) T

@[simp]
theorem mem_sliceFiber {K : CompactOpens (X × Y)} {T : CompactOpens Y} {x : X} :
    x ∈ K.sliceFiber T ↔ K.slice x = T ∧ T ≠ ⊥ :=
  IsLocallyConstant.mem_fiberCompactOpens ..

/-- A compact open set `K ⊆ X × Y` is the union of the rectangles `K.sliceFiber T ×ˢ T` over its
slices `T`. -/
theorem mem_iff_exists_sliceFiber (K : CompactOpens (X × Y)) (x : X) (y : Y) :
    (x, y) ∈ K ↔ ∃ T ∈ K.slices, x ∈ K.sliceFiber T ∧ y ∈ T :=
  K.isLocallyConstant_slice.mem_iff_exists_fiberCompactOpens _ _ id rfl
    (fun _ _ ↦ mem_slice.symm) (fun _ hx ↦ mem_slices.2 (mem_image_of_mem _ hx)) x y

theorem pairwiseDisjoint_sliceFiber (K : CompactOpens (X × Y)) :
    (K.slices : Set (CompactOpens Y)).PairwiseDisjoint fun T ↦ (K.sliceFiber T : Set X) :=
  IsLocallyConstant.pairwiseDisjoint_fiberCompactOpens _ _ _ _

/-- A compact open set `K ⊆ X × Y` is the finite union of the rectangles `K.sliceFiber T ×ˢ T` over
its slices `T`. -/
theorem eq_finsetSup_sliceFiber_prod (K : CompactOpens (X × Y)) :
    K = K.slices.sup fun T ↦ K.sliceFiber T ×ˢ T := by
  refine CompactOpens.ext (Set.ext fun ⟨x, y⟩ ↦ ?_)
  simp only [coe_finsetSup, coe_prod, mem_iUnion, mem_prod, SetLike.mem_coe, exists_prop]
  exact K.mem_iff_exists_sliceFiber x y

/-- In a Hausdorff space, the open set underlying a compact open set is closed. -/
theorem isClosed_toOpens (U : CompactOpens X) : IsClosed (U.toOpens : Set X) :=
  U.isCompact.isClosed

end T2Space

section Swap

/-- The compact open set `{(y, x) | (x, y) ∈ K}` obtained from `K ⊆ X × Y` by exchanging the
factors. -/
def swap (K : CompactOpens (X × Y)) : CompactOpens (Y × X) where
  carrier := Prod.swap ⁻¹' K
  isCompact' := by
    rw [← image_swap_eq_preimage_swap]
    exact K.isCompact.image continuous_swap
  isOpen' := K.isOpen.preimage continuous_swap

@[simp, norm_cast]
theorem coe_swap (K : CompactOpens (X × Y)) : (K.swap : Set (Y × X)) = Prod.swap ⁻¹' K :=
  (rfl)

@[simp]
theorem mem_swap {K : CompactOpens (X × Y)} {p : Y × X} : p ∈ K.swap ↔ p.swap ∈ K :=
  Iff.rfl

@[simp]
theorem swap_swap (K : CompactOpens (X × Y)) : K.swap.swap = K :=
  CompactOpens.ext <| by simp only [coe_swap, preimage_preimage, Prod.swap_swap, preimage_id']

@[simp]
theorem swap_bot : (⊥ : CompactOpens (X × Y)).swap = ⊥ :=
  CompactOpens.ext <| by rw [coe_swap, coe_bot, coe_bot, preimage_empty]

@[simp]
theorem swap_sup (K L : CompactOpens (X × Y)) : (K ⊔ L).swap = K.swap ⊔ L.swap :=
  CompactOpens.ext <| by rw [coe_swap, coe_sup, coe_sup, coe_swap, coe_swap, preimage_union]

@[simp]
theorem swap_prod (U : CompactOpens X) (V : CompactOpens Y) : (U ×ˢ V).swap = V ×ˢ U :=
  CompactOpens.ext <| by rw [coe_swap, coe_prod, coe_prod, preimage_swap_prod]

end Swap

section Comap

variable {Z : Type*} [TopologicalSpace Z] [T2Space Y]

/-- The preimage `f⁻¹(K)` of a compact open subset `K` of a Hausdorff space under a cocompact map
`f`, a compact open set. -/
def comap (f : CocompactMap X Y) (K : CompactOpens Y) : CompactOpens X :=
  ⟨⟨f ⁻¹' K, f.isCompact_preimage K.isCompact⟩, K.isOpen.preimage (map_continuous f)⟩

@[simp]
theorem coe_comap (f : CocompactMap X Y) (K : CompactOpens Y) : (comap f K : Set X) = f ⁻¹' K :=
  (rfl)

@[simp]
theorem mem_comap {f : CocompactMap X Y} {K : CompactOpens Y} {x : X} :
    x ∈ comap f K ↔ f x ∈ K :=
  Iff.rfl

@[simp]
theorem comap_bot (f : CocompactMap X Y) : comap f (⊥ : CompactOpens Y) = ⊥ :=
  SetLike.coe_injective (by simp)

@[simp]
theorem comap_sup (f : CocompactMap X Y) (K L : CompactOpens Y) :
    comap f (K ⊔ L) = comap f K ⊔ comap f L :=
  SetLike.coe_injective (by simp)

@[simp]
theorem comap_id (K : CompactOpens Y) : comap (CocompactMap.id Y) K = K :=
  SetLike.coe_injective (rfl)

theorem comap_comp [T2Space Z] (g : CocompactMap Y Z) (f : CocompactMap X Y) (K : CompactOpens Z) :
    comap (g.comp f) K = comap f (comap g K) :=
  SetLike.coe_injective (rfl)

end Comap

/-- A compact open set lies below an open set `U` exactly when its underlying set is contained in
`U`. -/
theorem toOpens_le_iff {W : CompactOpens X} {U : Opens X} : W.toOpens ≤ U ↔ (W : Set X) ⊆ U :=
  Iff.rfl

/-- Passing from a compact open set to its underlying open set is monotone. -/
theorem toOpens_mono : Monotone (toOpens : CompactOpens X → Opens X) :=
  fun _ _ h ↦ h

/-- The sets underlying compact open subsets are exactly the sets that are compact and open. -/
theorem range_coe : range ((↑) : CompactOpens X → Set X) = {U | IsOpen U ∧ IsCompact U} := by
  ext V
  refine ⟨?_, fun ⟨hVo, hVc⟩ ↦ ⟨⟨⟨V, hVc⟩, hVo⟩, by simp⟩⟩
  rintro ⟨U, rfl⟩
  exact ⟨U.isOpen, U.isCompact⟩

/-- If every point of a compact open set `W` lies in some compact open set satisfying `P`, then
finitely many of them cover `W`. -/
theorem exists_finset_le_sup_of_forall_mem {P : CompactOpens X → Prop} {W : CompactOpens X}
    (hP : ∀ x ∈ W, ∃ V, P V ∧ x ∈ V) : ∃ t : Finset {V // P V}, W ≤ t.sup Subtype.val := by
  obtain ⟨t, ht⟩ := W.isCompact.elim_finite_subcover (fun V : {V // P V} ↦ (V.val : Set X))
    (fun V ↦ V.val.isOpen) fun x hx ↦ by
      obtain ⟨V, hV, hxV⟩ := hP x hx
      exact mem_iUnion.2 ⟨⟨V, hV⟩, hxV⟩
  exact ⟨t, fun x hx ↦ by simpa [← SetLike.mem_coe] using ht hx⟩

section Rectangle

/-- If `X` is quasi-separated, every point of a compact open subset `K` of `X × Y` lies in a
rectangle with compact open sides contained in `K`. -/
theorem exists_mem_prod_le [QuasiSeparatedSpace X] (K : CompactOpens (X × Y)) {p : X × Y}
    (hp : p ∈ K) : ∃ (U : CompactOpens X) (V : CompactOpens Y), p ∈ U ×ˢ V ∧ U ×ˢ V ≤ K := by
  obtain ⟨x, y⟩ := p
  -- the slice of `K` at `x` is one side; build the other by compactness of this slice
  suffices h : ∃ U : CompactOpens X, x ∈ U ∧ (U : Set X) ×ˢ (K.slice x : Set Y) ⊆ K by
    obtain ⟨U, hxU, hU⟩ := h
    refine ⟨U, K.slice x, ?_, ?_⟩
    · rw [← SetLike.mem_coe, coe_prod]
      exact mk_mem_prod hxU (mem_slice.2 hp)
    · rwa [← SetLike.coe_subset_coe, coe_prod]
  refine (K.slice x).isCompact.induction_on (p := fun S ↦ ∃ U : CompactOpens X, x ∈ U ∧
    (U : Set X) ×ˢ S ⊆ K) ⟨K.swap.slice y, by simpa using hp, by simp⟩ ?_ ?_ fun z hz ↦ ?_
  · exact fun S T hST ⟨U, hxU, hU⟩ ↦ ⟨U, hxU, (prod_mono_right hST).trans hU⟩
  · rintro S T ⟨U, hxU, hU⟩ ⟨V, hxV, hV⟩
    refine ⟨U ⊓ V, by simpa [← SetLike.mem_coe] using ⟨hxU, hxV⟩, ?_⟩
    rw [prod_union, coe_inf]
    exact union_subset ((prod_mono_left inter_subset_left).trans hU)
      ((prod_mono_left inter_subset_right).trans hV)
  · obtain ⟨u, v, -, hv, hKu, hzv, huv⟩ := generalized_tube_lemma (K.swap.slice z).isCompact
      (isCompact_singleton (x := z)) K.isOpen (by rintro ⟨a, b⟩ ⟨ha, rfl⟩; simpa using ha)
    exact ⟨v, mem_nhdsWithin_of_mem_nhds (hv.mem_nhds (hzv rfl)), K.swap.slice z,
      by simpa using hz, (prod_mono_left hKu).trans huv⟩

/-- If `X` is quasi-separated, every compact open subset of `X × Y` is a finite union of rectangles
with compact open sides. -/
theorem exists_eq_finsetSup_prod [QuasiSeparatedSpace X] (K : CompactOpens (X × Y)) :
    ∃ s : Finset (CompactOpens X × CompactOpens Y), K = s.sup fun r ↦ r.1 ×ˢ r.2 := by
  classical
  choose! U V hUV hK using fun p (hp : p ∈ K) ↦ K.exists_mem_prod_le hp
  obtain ⟨t, ht, hKt⟩ := K.isCompact.elim_nhds_subcover (fun p ↦ (U p ×ˢ V p : Set (X × Y)))
    fun p hp ↦ (U p ×ˢ V p).isOpen.mem_nhds (hUV p hp)
  refine ⟨t.image fun p ↦ (U p, V p), le_antisymm ?_ ?_⟩
  · rw [Finset.sup_image, ← SetLike.coe_subset_coe, coe_finsetSup]
    simpa using hKt
  · rw [Finset.sup_image]
    exact Finset.sup_le fun p hp ↦ hK p (ht p hp)

/-- The product of two quasi-separated spaces is quasi-separated. -/
instance _root_.QuasiSeparatedSpace.prod [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] :
    QuasiSeparatedSpace (X × Y) where
  inter_isCompact K L hKo hKc hLo hLc := by
    obtain ⟨K, rfl⟩ := range_coe.superset ⟨hKo, hKc⟩
    obtain ⟨L, rfl⟩ := range_coe.superset ⟨hLo, hLc⟩
    obtain ⟨s, rfl⟩ := K.exists_eq_finsetSup_prod
    obtain ⟨t, rfl⟩ := L.exists_eq_finsetSup_prod
    rw [coe_finsetSup, coe_finsetSup, iUnion₂_inter_iUnion₂]
    refine s.isCompact_biUnion fun p _ ↦ t.isCompact_biUnion fun q _ ↦ ?_
    rw [coe_prod, coe_prod, prod_inter_prod, ← coe_inf, ← coe_inf]
    exact (p.1 ⊓ q.1).isCompact.prod (p.2 ⊓ q.2).isCompact

end Rectangle

section Prespectral

variable [PrespectralSpace X]

/-- In a prespectral space the compact open subsets form a basis of the topology. -/
theorem isTopologicalBasis_range_coe :
    IsTopologicalBasis (range ((↑) : CompactOpens X → Set X)) := by
  rw [range_coe]
  exact PrespectralSpace.isTopologicalBasis

/-- In a prespectral space, every compact open subset `K` of a subspace `Z` contained in an open
set `U` is cut out of `Z` by a compact open subset of `X` contained in `U`. For `U = univ`, every
compact open subset of a subspace is cut out by a compact open subset of the whole space. -/
theorem exists_subset_preimage_subtypeVal_eq {Z U : Set X} (hU : IsOpen U) (hZU : Z ⊆ U)
    (K : CompactOpens Z) :
    ∃ W : CompactOpens X, (W : Set X) ⊆ U ∧ Subtype.val ⁻¹' (W : Set X) = (K : Set Z) := by
  obtain ⟨V, hV, hVK⟩ := isOpen_induced_iff.1 K.isOpen
  have hKV : Subtype.val '' (K : Set Z) ⊆ V ∩ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨by rw [← hVK] at hz; exact hz, hZU z.property⟩
  obtain ⟨W, hWc, hWo, hKW, hWV⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (K.isCompact.image continuous_subtypeVal) (hV.inter hU) hKV
  refine ⟨⟨⟨W, hWc⟩, hWo⟩, hWV.trans inter_subset_right,
    Subset.antisymm ?_ (image_subset_iff.1 hKW)⟩
  rw [← hVK]
  exact preimage_mono (hWV.trans inter_subset_left)

/-- In a prespectral space, a point of a compact open set `W` and of an open set `U` lies in a
compact open set `V ≤ W` contained in `U`. -/
theorem exists_le_subset_mem {W : CompactOpens X} {U : Set X} (hU : IsOpen U) {x : X}
    (hxW : x ∈ W) (hxU : x ∈ U) : ∃ V : CompactOpens X, V ≤ W ∧ (V : Set X) ⊆ U ∧ x ∈ V := by
  obtain ⟨V, ⟨hVo, hVc⟩, hxV, hVWU⟩ := PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open
    (show x ∈ (W : Set X) ∩ U from ⟨hxW, hxU⟩) (W.isOpen.inter hU)
  exact ⟨⟨⟨V, hVc⟩, hVo⟩, fun y hy ↦ (hVWU hy).1, fun y hy ↦ (hVWU hy).2, hxV⟩

/-- In a prespectral space, every point of a compact open set `W` inside the union of a family of
open sets `U i` lies in a compact open set `V ≤ W` contained in some `U i`. -/
theorem exists_le_and_subset_of_mem_iSup {ι : Type*} {U : ι → Opens X} {W : CompactOpens X}
    (hW : (W : Set X) ⊆ (iSup U : Opens X)) {x : X} (hx : x ∈ W) :
    ∃ V : CompactOpens X, (V ≤ W ∧ ∃ i, (V : Set X) ⊆ U i) ∧ x ∈ V := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hW hx)
  obtain ⟨V, hVW, hVU, hxV⟩ := exists_le_subset_mem (U i).isOpen hx hi
  exact ⟨V, ⟨hVW, i, hVU⟩, hxV⟩

/-- In a prespectral space, every open set is the union of the compact open sets it contains. -/
theorem le_iSup_toOpens (U : Opens X) :
    U ≤ ⨆ W : {W : CompactOpens X // (W : Set X) ⊆ U}, W.val.toOpens := by
  intro x hx
  obtain ⟨V, ⟨hVo, hVc⟩, hxV, hVU⟩ := PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open
    hx U.isOpen
  exact Opens.mem_iSup.2 ⟨⟨⟨⟨V, hVc⟩, hVo⟩, hVU⟩, hxV⟩

end Prespectral

section DistribLattice

variable [QuasiSeparatedSpace X]

/-- In a quasi-separated space the compact open sets form a distributive lattice under union and
intersection, a sublattice of the lattice of all subsets. -/
instance instDistribLattice : DistribLattice (CompactOpens X) :=
  fast_instance% SetLike.coe_injective.distribLattice _ .rfl .rfl coe_sup coe_inf

end DistribLattice

section Disjoint

variable [QuasiSeparatedSpace X]

/-- Compact open sets are disjoint as sets exactly when they are disjoint in the lattice of compact
open sets. -/
theorem disjoint_coe_iff (K L : CompactOpens X) : Disjoint (K : Set X) L ↔ Disjoint K L := by
  rw [Set.disjoint_iff_inter_eq_empty, disjoint_iff, ← coe_inf, ← coe_bot, SetLike.coe_set_eq]

end Disjoint

end TopologicalSpace.CompactOpens

namespace SpectralMap

open TopologicalSpace

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace Z] [QuasiSeparatedSpace Z]

/-- The preimage of compact open sets along a spectral map `f : X → Y` of compact quasi-separated
spaces, a bounded lattice homomorphism from the compact opens of `Y` to those of `X`. -/
def compactOpensComap (f : SpectralMap X Y) :
    BoundedLatticeHom (CompactOpens Y) (CompactOpens X) where
  toFun U := ⟨⟨f ⁻¹' U, (map_spectral f).isCompact_preimage_of_isOpen U.isOpen U.isCompact⟩,
    U.isOpen.preimage (map_continuous f)⟩
  map_sup' _ _ := CompactOpens.ext Set.preimage_union
  map_inf' _ _ := CompactOpens.ext Set.preimage_inter
  map_top' := CompactOpens.ext Set.preimage_univ
  map_bot' := CompactOpens.ext Set.preimage_empty

@[simp]
theorem coe_compactOpensComap (f : SpectralMap X Y) (U : CompactOpens Y) :
    (f.compactOpensComap U : Set X) = f ⁻¹' U :=
  (rfl)

@[simp]
theorem mem_compactOpensComap {f : SpectralMap X Y} {U : CompactOpens Y} {x : X} :
    x ∈ f.compactOpensComap U ↔ f x ∈ U :=
  Iff.rfl

@[simp]
theorem compactOpensComap_id :
    (SpectralMap.id X).compactOpensComap = BoundedLatticeHom.id (CompactOpens X) :=
  (rfl)

theorem compactOpensComap_comp (g : SpectralMap Y Z) (f : SpectralMap X Y) :
    (g.comp f).compactOpensComap = f.compactOpensComap.comp g.compactOpensComap :=
  (rfl)

end SpectralMap
