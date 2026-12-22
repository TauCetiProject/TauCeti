/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import TauCeti.Topology.SeparatedMap

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Local homeomorphisms: path-connectedness, local inverses, fiber sums, products, base change

A map that is a local homeomorphism at each point of an open set sends that set to an open set.
Being a local homeomorphism at a point only depends on the germ of the map there. A continuous
closed map that sends the preimage of an open set bijectively onto it restricts to a homeomorphism
there, so it is a local homeomorphism on that preimage; this is how the local degree of a map of
spheres is read at a point with a single preimage nearby.

A local homeomorphism `p : E → B` identifies a neighbourhood of each point of `E` with an open
subset of `B`, so `E` inherits any property of `B` that is local and stable under passing to open
subspaces. This file records that for local path-connectedness.

The intended use is a covering map, whose total space is therefore locally path-connected as soon
as the base is; this is what lets the covers built over a locally path-connected base be fed back
into results that require a locally path-connected source, such as the lifting criterion.

A local inverse `L` of `p` composed with `p` is a local deck transformation of `p`. Near a point
`z` it agrees with every local deck transformation of `p` that is continuous at `z` and sends `z`
into the target of `L`. This is what identifies the transition maps of charts pushed forward along
`p` with deck transformations.

The fibers of a local homeomorphism are discrete, so their compact subsets are finite
(`IsLocallyInjective.finite_preimage_singleton_inter` in `TauCeti.Topology.SeparatedMap`). Let
`E` and `B` be Hausdorff with `B` weakly locally compact. If the support of `f : E → M` meets the
preimage of each compact set in a compact set, then summing `f` over the fibers of `p` gives a
function on `B` which near each point is a finite sum of `f` composed with local sections of `p`.
This is how the regularity of such fiber sums is controlled, as for the source map of an étale
groupoid.

## Main results

* `IsLocalHomeomorphOn.isOpen_image`: a local homeomorphism on an open set maps it to an open
  set.
* `IsLocalHomeomorphOn.isLocalHomeomorph_domRestrict`: a local homeomorphism on an open set
  restricts to a local homeomorphism on that set.
* `IsLocalHomeomorphOn.congr_of_eventuallyEq`: being a local homeomorphism at a point depends only
  on the germ of the map there.
* `IsClosedMap.isLocalHomeomorphOn_preimage`: a continuous closed map that sends the preimage of
  an open set bijectively onto it is a local homeomorphism on that preimage.
* `IsLocalHomeomorphOn.exists_ncard_inter_preimage_eq`: a local homeomorphism has one preimage
  nearby.
* `IsClosedMap.eventually_ncard_preimage_eq_finsum`: for a closed map with finite fibres, the local
  preimage counts at the points of a fibre add up to the number of preimages of nearby points.
* `IsLocalHomeomorph.locallyPathConnectedSpace`: the domain of a local homeomorphism into a
  locally path-connected space is locally path-connected.
* `IsLocalHomeomorph.localInverseAt_comp_eventuallyEq`: near `z`, a local inverse composed with
  `p` agrees with any continuous local deck transformation sending `z` into the target of that
  local inverse.
* `IsLocalHomeomorph.continuousOn_of_comp`: a function on the base is continuous on a subset of the
  range as soon as its composite with the local homeomorphism is continuous on the preimage.
* `IsLocalHomeomorph.eventually_finsum_mem_preimage_singleton_eq_sum`: if the support of `f`
  meets the preimage of each compact set in a compact set, then near each point of the base the
  sum of `f` over the fibers is a fixed finite sum of `f` composed with local sections.
* `IsLocalHomeomorph.prodMap`: the product of two local homeomorphisms is a local homeomorphism.
* `IsLocalHomeomorph.pullback_snd`: the base change of a local homeomorphism along a continuous
  map is a local homeomorphism.
* `IsLocalHomeomorph.of_isEmbedding_of_range_eq`: a local homeomorphism restricts to one along a
  pullback square of embeddings, such as the restriction to the full preimage of any subspace.
* `IsLocalHomeomorph.of_comp_of_surjective`: if `g ∘ f` and a surjective `f` are local
  homeomorphisms, so is `g`.
* `IsLocalHomeomorph.isClosedEmbedding_of_injective`: an injective local homeomorphism with closed
  range is a closed embedding. `IsLocalHomeomorph.isClosedEmbedding_of_isCompl_range` gets the
  closed range from an open map with complementary range.
* `TauCeti.isLocalHomeomorph_of_discreteTopology`: every map between discrete spaces is a local
  homeomorphism.
-/

public section

open Topology

namespace IsLocalHomeomorph

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- The inverse branch through a chosen lift of `x` contains `x` in its domain. -/
theorem mem_localInverseAt_surjInv_source {p : E → B} (hp : IsLocalHomeomorph p)
    (hs : Function.Surjective p) (x : B) :
    x ∈ (hp.localInverseAt (Function.surjInv hs x)).source := by
  simpa only [Function.surjInv_eq hs x] using
    hp.apply_self_mem_localInverseAt_source (x := Function.surjInv hs x)

/-- The inverse branch through a chosen lift of `x` sends `x` to that lift. -/
theorem localInverseAt_surjInv_apply_self {p : E → B} (hp : IsLocalHomeomorph p)
    (hs : Function.Surjective p) (x : B) :
    hp.localInverseAt (Function.surjInv hs x) x = Function.surjInv hs x := by
  simpa only [Function.surjInv_eq hs x] using
    hp.localInverseAt_apply_self (x := Function.surjInv hs x)

/-- If an inverse branch is defined at `x`, so is the branch through its value at `x`. -/
theorem mem_localInverseAt_localInverseAt_source {p : E → B} (hp : IsLocalHomeomorph p)
    {e : E} {x : B} (hx : x ∈ (hp.localInverseAt e).source) :
    x ∈ (hp.localInverseAt (hp.localInverseAt e x)).source := by
  simpa only [hp.apply_localInverseAt_of_mem hx] using
    hp.apply_self_mem_localInverseAt_source (x := hp.localInverseAt e x)

/-- The image of an open set under a local homeomorphism on that set is open. -/
theorem _root_.IsLocalHomeomorphOn.isOpen_image {f : E → B} {s : Set E}
    (hf : IsLocalHomeomorphOn f s) (hs : IsOpen s) : IsOpen (f '' s) :=
  isOpen_iff_mem_nhds.2 <| Set.forall_mem_image.2 fun _ hx ↦
    hf.map_nhds_eq hx ▸ Filter.image_mem_map (hs.mem_nhds hx)

/-- The restriction of a map to an open set on which it is a local homeomorphism is a local
homeomorphism. -/
theorem _root_.IsLocalHomeomorphOn.isLocalHomeomorph_domRestrict {f : E → B} {s : Set E}
    (hf : IsLocalHomeomorphOn f s) (hs : IsOpen s) : IsLocalHomeomorph (s.domRestrict f) :=
  isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 <|
    hf.comp hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      fun x _ ↦ x.property

/-- Being a local homeomorphism at the points of `s` only depends on the germs of the map at
those points. -/
theorem _root_.IsLocalHomeomorphOn.congr_of_eventuallyEq {f g : E → B} {s : Set E}
    (hf : IsLocalHomeomorphOn f s) (hfg : ∀ x ∈ s, f =ᶠ[𝓝 x] g) : IsLocalHomeomorphOn g s := by
  refine IsLocalHomeomorphOn.mk g s fun x hx ↦ ?_
  obtain ⟨e, hxe, he⟩ := hf x hx
  obtain ⟨U, hfgU, hUo, hxU⟩ := eventually_nhds_iff.1 (hfg x hx)
  refine ⟨e.restrOpen U hUo, by simpa using ⟨hxe, hxU⟩, fun z hz ↦ ?_⟩
  rw [OpenPartialHomeomorph.restrOpen_source] at hz
  rw [← hfgU z hz.2, he, OpenPartialHomeomorph.coe_restrOpen]

/-- **A closed map is a local homeomorphism over an open set it covers bijectively.** If a
continuous closed map `f` sends the preimage of an open set `V` bijectively onto `V`, then it
restricts to a homeomorphism `f⁻¹(V) ≃ₜ V`, so it is a local homeomorphism at every point of
`f⁻¹(V)`. Every continuous map from a compact space to a Hausdorff space is closed, so for such a
map it suffices that each point of `V` have exactly one preimage. -/
theorem _root_.IsClosedMap.isLocalHomeomorphOn_preimage {f : E → B} (hf : Continuous f)
    (hcl : IsClosedMap f) {V : Set B} (hV : IsOpen V) (hbij : Set.BijOn f (f ⁻¹' V) V) :
    IsLocalHomeomorphOn f (f ⁻¹' V) := by
  -- The restriction `f⁻¹(V) → V` is a continuous closed bijection, hence a homeomorphism.
  -- `V.restrictPreimage f` is by definition `(mapsTo_preimage f V).restrict`, which is the map
  -- `hbij.mapsTo.restrict` that `Set.BijOn.bijective` proves bijective.
  have hres : Function.Bijective (V.restrictPreimage f) := hbij.bijective
  let e := (Equiv.ofBijective _ hres).toHomeomorphOfContinuousClosed
    hf.restrictPreimage (hcl.restrictPreimage V)
  exact (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2 fun x hx ↦
    ⟨f ⁻¹' V, (hV.preimage hf).mem_nhds hx, hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding⟩

open Set in
/-- **A local homeomorphism has one preimage nearby.** If `f` is a local homeomorphism at every
point of `s` and `x ∈ s`, then inside any neighbourhood `N` of `x` there is an open neighbourhood
`V` of `x` such that every point close enough to `f x` has exactly one preimage in `V`. This is the
count of `TauCeti.IsLocalPowerAt.exists_ncard_inter_preimage_eq` with exponent `1`, and it needs no
chart into `ℂ`, so it also applies at boundary points of surfaces. -/
theorem _root_.IsLocalHomeomorphOn.exists_ncard_inter_preimage_eq {f : E → B} {s : Set E}
    {x : E} (hf : IsLocalHomeomorphOn f s) (hx : x ∈ s) {N : Set E} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ ∀ᶠ y in 𝓝 (f x), (V ∩ f ⁻¹' {y}).ncard = 1 := by
  obtain ⟨φ, hxφ, rfl⟩ := hf x hx
  obtain ⟨W, hWN, hWo, hxW⟩ := mem_nhds_iff.1 hN
  refine ⟨φ.source ∩ W, inter_subset_right.trans hWN, φ.open_source.inter hWo, ⟨hxφ, hxW⟩, ?_⟩
  filter_upwards [(φ.isOpen_image_source_inter hWo).mem_nhds (mem_image_of_mem φ ⟨hxφ, hxW⟩)]
    with y ⟨x', hx', hx'y⟩
  refine ncard_eq_one.2 ⟨x', Subset.antisymm (fun z hz => ?_) ?_⟩
  · exact φ.injOn hz.1.1 hx'.1 ((mem_singleton_iff.1 hz.2).trans hx'y.symm)
  · exact singleton_subset_iff.2 ⟨hx', hx'y⟩

open Filter Set in
/-- **Local preimage counts add up over a finite fibre.** Let `p : X → Y` be a closed map with
finite fibres, `X` Hausdorff. Suppose that every point `x` of the fibre over `y` has arbitrarily
small open neighbourhoods `V` in which every point `y' ≠ y` close enough to `y` has exactly `e x`
preimages, as `TauCeti.IsLocalPowerAt.exists_ncard_inter_preimage_eq` provides at a local power map
of exponent `e x`. Then every point `y' ≠ y` close enough to `y` has exactly `∑ᶠ x ∈ p ⁻¹' {y}, e x`
preimages: closedness of `p` puts all of them in disjoint such neighbourhoods of the points over
`y`. This is how the local degrees over a fibre of a branched cover add up to the number of sheets
nearby. -/
theorem _root_.IsClosedMap.eventually_ncard_preimage_eq_finsum {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] {p : X → Y} (hp : IsClosedMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) {e : X → ℕ} {y : Y}
    (he : ∀ x ∈ p ⁻¹' {y}, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ y' in 𝓝[≠] y, (V ∩ p ⁻¹' {y'}).ncard = e x) :
    ∀ᶠ y' in 𝓝[≠] y, (p ⁻¹' {y'}).ncard = ∑ᶠ x ∈ p ⁻¹' {y}, e x := by
  set F := p ⁻¹' {y}
  have hF : F.Finite := hfin y
  -- Separate the points of the fibre `F` by pairwise disjoint neighbourhoods `V x`, on which the
  -- preimages of each point near `y` are counted by `e x`.
  obtain ⟨U, hU, hUdisj⟩ := hF.t2_separation
  choose! V hVU hVo hxV hV using fun x (hx : x ∈ F) => he x hx (U x) ((hU x).2.mem_nhds (hU x).1)
  -- Since `p` is closed, the fibres near `y` lie in the union of the `V x`.
  have ht : ∀ᶠ y' in 𝓝 y, ∀ x' ∈ p ⁻¹' {y'}, x' ∈ ⋃ x ∈ F, V x :=
    hp.eventually_nhds_fiber y fun x hx =>
      Filter.mem_of_superset ((hVo x hx).mem_nhds (hxV x hx)) fun _ h => mem_biUnion hx h
  filter_upwards [nhdsWithin_le_nhds ht, hF.eventually_all.2 hV] with y' hy't hy'V
  have hcover : p ⁻¹' {y'} = ⋃ x ∈ F, V x ∩ p ⁻¹' {y'} := by
    refine Subset.antisymm (fun x' hx' => ?_) (iUnion₂_subset fun _ _ => inter_subset_right)
    obtain ⟨x, hx, hx'x⟩ := mem_iUnion₂.1 (hy't x' hx')
    exact mem_biUnion hx ⟨hx'x, hx'⟩
  rw [hcover, hF.ncard_biUnion (fun _ _ => (hfin y').subset inter_subset_right)
    (hUdisj.mono_on fun x hx => inter_subset_left.trans (hVU x hx))]
  exact finsum_mem_congr rfl hy'V

/-- **A local homeomorphism with locally path-connected codomain has locally path-connected
domain.** In particular the total space of a covering of a locally path-connected space is
locally path-connected. -/
theorem locallyPathConnectedSpace [LocallyPathConnectedSpace B]
    {p : E → B} (hp : IsLocalHomeomorph p) : LocallyPathConnectedSpace E := by
  -- Transport a basis of path-connected neighbourhoods of `p e` along the local inverse at `e`.
  have hb (e : E) : (𝓝 e).HasBasis
      (fun s ↦ s ∈ 𝓝 (p e) ∧ IsPathConnected s ∧ s ⊆ (hp.localInverseAt e).source)
      (hp.localInverseAt e '' ·) := by
    have h := (hp.localInverseAt e).map_nhds_eq hp.apply_self_mem_localInverseAt_source
    rw [hp.localInverseAt_apply_self] at h
    exact h ▸ (pathConnected_subset_basis (hp.localInverseAt e).open_source
      hp.apply_self_mem_localInverseAt_source).map _
  exact .of_bases hb fun e _ ⟨_, hs, hsub⟩ ↦
    hs.image' ((hp.localInverseAt e).continuousOn.mono hsub)

/-- A point in the target of the local inverse of `p` at `e` is sent by `p` into its source. -/
theorem apply_mem_localInverseAt_source_of_mem_target {p : E → B} (hp : IsLocalHomeomorph p)
    {e y : E} (h : y ∈ (hp.localInverseAt e).target) : p y ∈ (hp.localInverseAt e).source := by
  simpa only [localInverseAt_symm] using (hp.localInverseAt e).map_target h

/-- Let `L` be a local inverse of a local homeomorphism `p` at `e`. If `φ` is continuous at `z`,
satisfies `p ∘ φ = p` near `z`, and sends `z` into the target of `L`, then `L ∘ p` agrees with `φ`
near `z`. -/
theorem localInverseAt_comp_eventuallyEq {p : E → B}
    (hp : IsLocalHomeomorph p) {e z : E} {φ : E → E} (hφ : ContinuousAt φ z)
    (hφz : φ z ∈ (hp.localInverseAt e).target) (hpφ : p ∘ φ =ᶠ[𝓝 z] p) :
    hp.localInverseAt e ∘ p =ᶠ[𝓝 z] φ := by
  filter_upwards [hφ.preimage_mem_nhds ((hp.localInverseAt e).open_target.mem_nhds hφz), hpφ]
    with w hw hpw
  rw [Function.comp_apply, ← hpw]
  simpa using (hp.localInverseAt e).right_inv hw

open Set in
/-- **Continuity descends along a local homeomorphism.** Let `p : E → B` be a local homeomorphism
and let `s` lie in the range of `p`. If `g ∘ p` is continuous on `p⁻¹(s)`, then `g` is continuous
on `s`: near each point of `s` it is `g ∘ p` composed with a local inverse of `p`. -/
theorem continuousOn_of_comp {X : Type*} [TopologicalSpace X] {p : E → B}
    (hp : IsLocalHomeomorph p) {g : B → X} {s : Set B} (hs : s ⊆ range p)
    (hg : ContinuousOn (g ∘ p) (p ⁻¹' s)) : ContinuousOn g s := by
  rintro _ hy
  obtain ⟨x, rfl⟩ := hs hy
  obtain ⟨e, hxe, rfl⟩ := hp x
  have hx : e.symm (e x) = x := e.left_inv hxe
  have hcomp : ContinuousWithinAt ((g ∘ e) ∘ e.symm) (s ∩ e.target) (e x) :=
    (hx ▸ hg x hy).comp (e.continuousAt_symm (e.map_source hxe)).continuousWithinAt
      fun y hy' ↦ by
        rw [mem_preimage, e.right_inv hy'.2]
        exact hy'.1
  rw [← continuousWithinAt_inter (e.open_target.mem_nhds (e.map_source hxe))]
  exact hcomp.congr (fun y hy' ↦ by simp [e.right_inv hy'.2]) (by simp [hx])

section FiberSum

/-- **Sums over the fibers of a local homeomorphism are locally finite sums.** Let `p : E → B`
be a local homeomorphism of Hausdorff spaces with weakly locally compact base, and let `f` be a
function whose topological support meets the preimage of each compact set in a compact set. Let
`σ e` be a section of `p` near `p e` through `e`, continuous at `p e`. Then near each `b₀`, the
sum of `f` over the fiber of `p` is the sum of `f ∘ σ e` over a fixed finite set of points `e` of
the fiber over `b₀`. -/
theorem eventually_finsum_mem_preimage_singleton_eq_sum
    [T2Space E] [T2Space B] [WeaklyLocallyCompactSpace B] {M : Type*} [AddCommMonoid M]
    {p : E → B} (hp : IsLocalHomeomorph p) {f : E → M}
    (hf : ∀ ⦃K : Set B⦄, IsCompact K → IsCompact (p ⁻¹' K ∩ tsupport f))
    {σ : E → B → E} (hσ : ∀ e, ContinuousAt (σ e) (p e)) (hσe : ∀ e, σ e (p e) = e)
    (hpσ : ∀ e, ∀ᶠ b in 𝓝 (p e), p (σ e b) = b) (b₀ : B) :
    ∃ F : Finset E, (∀ e ∈ F, p e = b₀) ∧
      ∀ᶠ b in 𝓝 b₀, ∑ᶠ e ∈ p ⁻¹' {b}, f e = ∑ e ∈ F, f (σ e b) := by
  classical
  -- `F` is the finite set of points of the fiber over `b₀` in the support of `f`. Separate them
  -- by disjoint open sets `W e` on which `p` is injective.
  have hF :=
    hp.isLocallyInjective.finite_preimage_singleton_inter (hf (isCompact_singleton (x := b₀)))
  obtain ⟨W, hWo, hWe, hWinj, hWdisj⟩ :=
    hp.isLocallyInjective.exists_isOpen_injOn_pairwiseDisjoint hF
  -- Away from the image of the rest `L` of the support over a compact neighbourhood `K`, every
  -- point of a fiber in the support lies in some `W e`.
  set L := tsupport f \ ⋃ e ∈ hF.toFinset, W e
  obtain ⟨K, hK, hKb⟩ := exists_compact_mem_nhds b₀
  have hL : IsCompact (p ⁻¹' K ∩ L) :=
    (hf hK).of_isClosed_subset ((hK.isClosed.preimage hp.continuous).inter
      ((isClosed_tsupport f).sdiff (isOpen_biUnion fun e _ ↦ hWo e)))
      (Set.inter_subset_inter_right _ Set.sdiff_subset)
  have hb₀ : b₀ ∉ p '' (p ⁻¹' K ∩ L) := by
    rintro ⟨e, ⟨-, he, heW⟩, rfl⟩
    exact heW (Set.mem_biUnion (hF.mem_toFinset.2 ⟨rfl, he⟩) (hWe e))
  have hσW : ∀ᶠ b in 𝓝 b₀, ∀ e ∈ hF.toFinset, σ e b ∈ W e ∧ p (σ e b) = b := by
    refine (Filter.eventually_all_finset _).2 fun e he ↦ ?_
    rw [← (hF.mem_toFinset.1 he).1]
    exact ((hσ e).eventually_mem ((hWo e).mem_nhds ((hσe e).symm ▸ hWe e))).and (hpσ e)
  refine ⟨hF.toFinset, fun e he ↦ (hF.mem_toFinset.1 he).1, ?_⟩
  filter_upwards [hKb, (hL.image hp.continuous).isClosed.isOpen_compl.mem_nhds hb₀, hσW]
    with b hbK hbL hbσ
  rw [finsum_mem_eq_sum_of_inter_support_eq f (t := hF.toFinset.image fun e ↦ σ e b),
    Finset.sum_image]
  · -- Distinct points of `F` have sections in the disjoint sets `W e`.
    intro e he e' he' h
    by_contra hne
    exact Set.disjoint_left.mp (hWdisj (hF.mem_toFinset.1 he) (hF.mem_toFinset.1 he') hne)
      (hbσ e he).1 (by simpa only [h] using (hbσ e' he').1)
  · ext e'
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, Function.mem_support]
    refine ⟨fun ⟨hpe', hfe'⟩ ↦ ⟨?_, hfe'⟩, fun ⟨⟨e, he, he'⟩, hfe'⟩ ↦ ⟨he' ▸ (hbσ e he).2, hfe'⟩⟩
    -- A point of the fiber over `b` in the support is not in `L`, so it is in some `W e`, where
    -- `p` is injective.
    have he'L : e' ∉ L := fun h ↦ hbL ⟨e', ⟨Set.mem_preimage.2 (hpe' ▸ hbK), h⟩, hpe'⟩
    simp only [L, Set.mem_sdiff, subset_tsupport f hfe', true_and, not_not, Set.mem_iUnion₂] at he'L
    obtain ⟨e, he, he'W⟩ := he'L
    exact ⟨e, he, hWinj e (hbσ e he).1 he'W ((hbσ e he).2.trans hpe'.symm)⟩

/-- A continuous function on the domain of a local homeomorphism of Hausdorff spaces has a
continuous fiberwise sum if the base is weakly locally compact and its support meets the
preimage of every compact set in a compact set. The codomain has continuous addition. -/
theorem continuous_finsum_mem_preimage_singleton
    [T2Space E] [T2Space B] [WeaklyLocallyCompactSpace B]
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {p : E → B} (hp : IsLocalHomeomorph p) {f : E → M} (hf : Continuous f)
    (hproper : ∀ ⦃K : Set B⦄, IsCompact K → IsCompact (p ⁻¹' K ∩ tsupport f)) :
    Continuous fun b ↦ ∑ᶠ e ∈ p ⁻¹' {b}, f e := by
  classical
  refine continuous_iff_continuousAt.2 fun b ↦ ?_
  obtain ⟨F, hF, hev⟩ := hp.eventually_finsum_mem_preimage_singleton_eq_sum hproper
    (σ := fun e ↦ hp.localInverseAt e)
    (fun e ↦ (hp.localInverseAt e).continuousAt hp.apply_self_mem_localInverseAt_source)
    (fun _ ↦ hp.localInverseAt_apply_self)
    (fun e ↦ by
      filter_upwards [(hp.localInverseAt e).open_source.mem_nhds
        hp.apply_self_mem_localInverseAt_source] with b hb
      exact hp.apply_localInverseAt_of_mem hb) b
  have hcont : ContinuousAt (fun b ↦ ∑ e ∈ F, f (hp.localInverseAt e b)) b := by
    apply tendsto_finsetSum
    intro e he
    rw [← hF e he]
    exact hf.continuousAt.comp
      ((hp.localInverseAt e).continuousAt hp.apply_self_mem_localInverseAt_source)
  exact hcont.congr_of_eventuallyEq hev

end FiberSum

section Prod

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

/-- **The product of two local homeomorphisms is a local homeomorphism**, with the product of
local charts as local charts. -/
theorem prodMap {f : X → Y} {g : Z → W} (hf : IsLocalHomeomorph f)
    (hg : IsLocalHomeomorph g) : IsLocalHomeomorph (Prod.map f g) := by
  refine IsLocalHomeomorph.mk _ fun p ↦ ?_
  obtain ⟨e, he, rfl⟩ := hf p.1
  obtain ⟨e', he', rfl⟩ := hg p.2
  exact ⟨e.prod e', ⟨he, he'⟩, fun _ _ ↦ rfl⟩

end Prod

section Pullback

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Local homeomorphisms are stable under base change.** If `f : X → Y` is a local
homeomorphism and `g : Z → Y` is continuous, the projection from the fiber product `X ×_Y Z` to
`Z` is a local homeomorphism. Over a local chart `e` of `f`, the fiber product is identified with
`g⁻¹ e.target` by `(x, z) ↦ z`, with inverse `z ↦ (e.symm (g z), z)`. -/
theorem pullback_snd {f : X → Y} {g : Z → Y} (hf : IsLocalHomeomorph f)
    (hg : Continuous g) : IsLocalHomeomorph (Function.Pullback.snd : f.Pullback g → Z) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun q ↦ ?_
  obtain ⟨e, he, rfl⟩ := hf q.fst
  have hfst : Continuous (Function.Pullback.fst : (⇑e).Pullback g → X) :=
    continuous_fst.comp continuous_subtypeVal
  have hsnd : Continuous (Function.Pullback.snd : (⇑e).Pullback g → Z) :=
    continuous_snd.comp continuous_subtypeVal
  have hpb (p : (⇑e).Pullback g) : e p.fst = g p.snd := p.property
  let U : Set ((⇑e).Pullback g) := Function.Pullback.fst ⁻¹' e.source
  let W : Set Z := g ⁻¹' e.target
  have hgU (p : U) : g p.val.snd ∈ e.target := hpb p.val ▸ e.map_source p.property
  have hfW (w : W) : e (e.symm (g w)) = g w := e.right_inv w.property
  -- Over the chart `e`, the projection identifies `U` with `W`.
  let φ : U ≃ₜ W :=
    { toFun p := ⟨p.val.snd, hgU p⟩
      invFun w := ⟨⟨(e.symm (g w), w), hfW w⟩, e.map_target w.property⟩
      left_inv p := by
        refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
        -- The first component of the round trip is `e.symm (g p.1.snd)` by definition of `φ`.
        exact (congrArg e.symm (hpb p.val)).symm.trans (e.left_inv p.property)
      right_inv _ := rfl
      continuous_toFun := (hsnd.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun :=
        (((e.continuousOn_symm.comp_continuous (hg.comp continuous_subtypeVal) fun w ↦
            w.property).prodMk
          continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  refine ⟨U, (e.open_source.preimage hfst).mem_nhds he, ?_⟩
  exact ((e.open_target.preimage hg).isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding :)

/-- **Local homeomorphisms restrict along pullback squares of embeddings.** Let `i : X' → X` and
`j : Y' → Y` be embeddings with `f ∘ i = j ∘ f'`, and suppose the range of `i` is the whole
preimage under `f` of the range of `j`. If `f` is a local homeomorphism, so is `f'`. Neither range
needs to be open or closed. This is the local-homeomorphism analogue of
`IsProperMap.of_isEmbedding_of_range_eq`. -/
theorem _root_.IsLocalHomeomorph.of_isEmbedding_of_range_eq {X' Y' : Type*}
    [TopologicalSpace X'] [TopologicalSpace Y'] {f : X → Y} {f' : X' → Y'} {i : X' → X}
    {j : Y' → Y} (hf : IsLocalHomeomorph f) (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hcomm : f ∘ i = j ∘ f') (hrange : Set.range i = f ⁻¹' Set.range j) :
    IsLocalHomeomorph f' := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x' ↦ ?_
  obtain ⟨U, hU, hfU⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hf (i x')
  refine ⟨i ⁻¹' U, hi.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
  -- Over `U`, the restriction of `f'` is the restriction of `f` precomposed with `i`.
  let k : i ⁻¹' U → U := fun v ↦ ⟨i v, v.property⟩
  have hk : IsEmbedding k :=
    IsEmbedding.subtypeVal.of_comp_iff.mp (hi.comp IsEmbedding.subtypeVal)
  have hcomm' : j ∘ (i ⁻¹' U).domRestrict f' = U.domRestrict f ∘ k :=
    funext fun v ↦ (congrFun hcomm v.val).symm
  refine ⟨hj.of_comp_iff.mp (hcomm' ▸ hfU.isEmbedding.comp hk), ?_⟩
  -- The range is the part of `Y'` that `j` sends into the open range of `U.domRestrict f`.
  convert hfU.isOpen_range.preimage hj.continuous using 1
  ext y'
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨k v, (congrFun hcomm' v).symm⟩
  · rintro ⟨u, hu⟩
    obtain ⟨x'', hx''⟩ : (u : X) ∈ Set.range i := hrange ▸ ⟨y', hu.symm⟩
    refine ⟨⟨x'', by simp [hx'']⟩, hj.injective ?_⟩
    rw [Set.domRestrict_apply] at hu
    exact (congrFun hcomm x'').symm.trans (by rw [Function.comp_apply, hx'', hu])

end Pullback

/-- A map is a local homeomorphism if its composite with a surjective local homeomorphism is
a local homeomorphism. -/
theorem of_comp_of_surjective {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} (hgf : IsLocalHomeomorph (g ∘ f))
    (hf : IsLocalHomeomorph f) (hsurj : Function.Surjective f) : IsLocalHomeomorph g := by
  have h := hgf.isLocalHomeomorphOn.of_comp_right hf.isLocalHomeomorphOn
    (s := Set.univ)
  rwa [Set.image_univ, hsurj.range_eq, ← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at h

/-- An injective local homeomorphism with closed range is a closed embedding. -/
theorem isClosedEmbedding_of_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) (hi : Function.Injective f)
    (hc : IsClosed (Set.range f)) : IsClosedEmbedding f where
  toIsEmbedding := (hf.isOpenEmbedding_of_injective hi).isEmbedding
  isClosed_range := hc

/-- If an injective local homeomorphism and an open map have complementary ranges, the first is a
closed embedding: the range of the open map is open, so the range of the first is closed. -/
theorem isClosedEmbedding_of_isCompl_range {X X' Y : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] {f : X → Y} {g : X' → Y} (hf : IsLocalHomeomorph f)
    (hi : Function.Injective f) (hg : IsOpenMap g)
    (hc : IsCompl (Set.range f) (Set.range g)) : IsClosedEmbedding f :=
  hf.isClosedEmbedding_of_injective hi (hc.eq_compl ▸ hg.isOpen_range.isClosed_compl)

/-- Every map between discrete spaces is a local homeomorphism. -/
theorem _root_.TauCeti.isLocalHomeomorph_of_discreteTopology {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [DiscreteTopology X] [DiscreteTopology Y] {f : X → Y} :
    IsLocalHomeomorph f :=
  isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x ↦
    ⟨{x}, (isOpen_discrete _).mem_nhds rfl, .of_continuous_injective_isOpenMap
      continuous_of_discreteTopology (Function.injective_of_subsingleton _)
      fun _ _ ↦ isOpen_discrete _⟩

end IsLocalHomeomorph
