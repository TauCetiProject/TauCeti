/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Minimal
public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.ConnectedComponents
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.Order.Zorn
import TauCeti.GroupTheory.GroupAction.Orbit.Invariant
import TauCeti.Topology.Algebra.GroupAction.Transitive
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Homeomorph.Cast

/-!
# Connected components of orbit spaces

Let a group `G` act by continuous maps on a topological space `X`. It then permutes the connected
components of `X` (`ConnectedComponents.instMulActionOfContinuousConstSMul`). This file compares the
orbits of this action with the connected components of the orbit space `X / G`.

If the group is compact and the action is jointly continuous, the two agree: `π₀(X) / K` is
homeomorphic to `π₀(X / K)`, and `X / K` is preconnected exactly when `K` permutes the components of
`X` transitively. The space `X` is arbitrary. In particular its connected components may be smaller
than its quasi-components, the intersections of clopen sets, so an argument separating components by
clopen sets does not apply. Instead we lift a closed preconnected set `D` of orbits to a closed
preconnected subset of `X`. Among the closed subsets of `X` with image `D` that are blocks for the
action, compactness of `K` gives a minimal one. Every quasi-component of such a block is again a
closed block with image `D`, so the minimal block has only one quasi-component and is preconnected.

For a group `G` that is not compact, connectedness of `X / G` does not imply transitivity on
components; the translation action of `ℤ` on the `p`-adic integers is a counterexample. It does if
`G` has a compact subgroup `K` such that the components of `X / K` are open. This is the form used
for a locally profinite group acting on the limit of a tower of spaces `X / K`, with `K` compact
open: transitivity on the components at infinite level is read off at a single finite level.

If the components of `X` are open, no compactness is needed. The components of `X / G` are then the
orbit spaces `c / G_c` of the components `c` of `X` by their stabilizers `G_c`, embedded in `X / G`
as open subspaces. As sets they are the images of the components of `X` as soon as the space of
component orbits is totally disconnected. If `X` is a homogeneous space of a topological group `G`
with open components, the components of `X` are the orbits of the identity component of `G`.

## Main results

* `ConnectedComponents.orbitRelQuotientMap` is a continuous surjection from orbits of components
  to components of the orbit space. For an action by continuous maps,
  `ConnectedComponents.orbitRelQuotientMap_bijective` gives bijectivity if the space of
  component orbits is totally disconnected.
* `ConnectedComponents.totallySeparatedSpace_orbitRelQuotient_of_forall_exists_isClopen`
  gives total separation if invariant clopen sets separate distinct component orbits.
  `ConnectedComponents.orbitRelQuotientMap_bijective_of_forall_exists_isClopen` then gives
  bijectivity.

* `MulAction.preconnectedSpace_orbitRelQuotient_iff`: the orbit space is preconnected exactly when
  the invariant clopen subsets of `X` are trivial.
* `MulAction.preconnectedSpace_orbitRelQuotient_prod`: if all orbits in `X` are dense and `Y` is
  preconnected, the orbit space of `X × Y` is preconnected.
* `MulAction.exists_isClosed_isPreconnected_image_quotientMk_eq`: for a compact group, a closed
  preconnected set of orbits is the image of a closed preconnected set.
* `MulAction.image_quotientMk_connectedComponent`: for a compact group, the orbit projection maps
  connected components onto connected components.
* `ConnectedComponents.mk_quotientMk_eq_mk_quotientMk_iff` and
  `ConnectedComponents.orbitRelQuotientHomeomorph`: for a compact group, the components of the orbit
  space are the orbits of components.
* `ConnectedComponents.isPretransitive_iff_preconnectedSpace_orbitRelQuotient`: a compact group
  permutes the components transitively exactly when the orbit space is preconnected.
* `ConnectedComponents.isPretransitive_iff_preconnectedSpace_orbitRelQuotient_of_discreteTopology`:
  the same for a group with a compact subgroup `K` for which the components of `X / K` are open.
* `ConnectedComponents.mk_quotientMk_eq_mk_quotientMk_iff_of_totallyDisconnectedSpace`: if the
  space of component orbits is totally disconnected, for instance if the components of `X` are open,
  the components of the orbit space are the orbits of components, for every group.
* `ConnectedComponents.toSubMulAction`: a component `c` with the action of its stabilizer `G_c`.
* `ConnectedComponents.orbitRelQuotientHomeomorphOfEq`: the quotients of a component by its
  stabilizers in two equal subgroups are homeomorphic.
* `ConnectedComponents.orbitRelQuotientMap_toSubMulAction_injective`: the map `c / G_c → X / G` is
  injective. By `ConnectedComponents.isOpenEmbedding_orbitRelQuotientMap_toSubMulAction` it is an
  open embedding if the components of `X` are open.
* `ConnectedComponents.range_orbitRelQuotientMap_toSubMulAction`: if the space of component orbits
  is totally disconnected, the image of `c / G_c → X / G` is a component of `X / G`.
* `ConnectedComponents.connectedComponentOfOne_le_stabilizer`: for a jointly continuous action of a
  topological group, the identity component of the group stabilizes every component.
* `ConnectedComponents.isOpen_stabilizer`: for a jointly continuous action of a group with open
  components, the stabilizers of the components of the space are open.
* `IsOpenQuotientMap.connectedComponent_eq_orbit`: the components of a homogeneous space are the
  orbits of the identity component, if that is open.

## References

* [GLX] I. Gleason, D. G. Lim, Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3. Lemma 3.2 compares `π₀(F / K)` with `π₀(F) / K` for a locally
  profinite group acting on a small v-sheaf, and Proposition 3.12 deduces transitivity on the
  components of an infinite-level moduli space of shtukas. The results here are for topological
  spaces, with a different proof, and need the extra hypotheses above when `K` is not compact.
-/

public section

open Set Topology
open scoped Pointwise

namespace MulAction

section Preconnected

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- An orbit space is preconnected exactly when the only invariant clopen subsets upstairs are the
empty set and the whole space. -/
theorem preconnectedSpace_orbitRelQuotient_iff :
    PreconnectedSpace (orbitRel.Quotient G X) ↔
      ∀ s : Set X, IsClopen s → (∀ g : G, ∀ x ∈ s, g • x ∈ s) → s = ∅ ∨ s = univ := by
  rw [preconnectedSpace_iff_clopen]
  have hq : IsQuotientMap (Quotient.mk (orbitRel G X)) := isQuotientMap_quot_mk
  refine ⟨fun h s hs hinv ↦ ?_, fun h t ht ↦ ?_⟩
  · have hsat : Quotient.mk (orbitRel G X) ⁻¹' (Quotient.mk (orbitRel G X) '' s) = s :=
      TauCeti.isInvariantBlock_iff_preimage_image_quotientMk.1 fun g ↦ image_subset_iff.2 (hinv g)
    refine (h _ (hq.isClopen_preimage.1 (hsat.symm ▸ hs))).imp image_eq_empty.1 fun hu ↦ ?_
    rw [← hsat, hu, preimage_univ]
  · refine (h _ (ht.preimage hq.continuous) fun g x hx ↦ ?_).imp (fun he ↦ ?_) fun hu ↦ ?_
    · rwa [mem_preimage, TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.2
        ⟨g⁻¹, inv_smul_smul g x⟩]
    · exact hq.surjective.preimage_injective (he.trans preimage_empty.symm)
    · exact hq.surjective.preimage_injective (hu.trans preimage_univ.symm)

/-- If every orbit of `G` on `X` is dense and `Y` is preconnected, the orbit space of the diagonal
action on `X × Y` is preconnected, however disconnected `X` is. -/
instance preconnectedSpace_orbitRelQuotient_prod {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [IsMinimal G X] [PreconnectedSpace Y] :
    PreconnectedSpace (orbitRel.Quotient G (X × Y)) := by
  refine preconnectedSpace_orbitRelQuotient_iff.2 fun s hs hinv ↦ ?_
  -- A clopen set is a union of fibres `{x} × Y`.
  have hfib (x : X) (y y' : Y) (h : (x, y) ∈ s) : (x, y') ∈ s :=
    eq_univ_iff_forall.1 ((hs.preimage (Continuous.prodMk_right x)).eq_univ ⟨y, h⟩) y'
  refine s.eq_empty_or_nonempty.imp_right ?_
  rintro ⟨⟨x₀, y₀⟩, h₀⟩
  refine eq_univ_of_forall fun ⟨x, y⟩ ↦ hfib x y₀ y ?_
  obtain ⟨g, hg⟩ := (hs.isOpen.preimage (Continuous.prodMk_left y₀)).exists_smul_mem G x ⟨x₀, h₀⟩
  simpa using hinv g⁻¹ _ (hfib _ y₀ (g • y₀) hg)

end Preconnected

section Block

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]

/-- The quasi-component of a point `x` in a block `F`, the intersection of the relatively clopen
subsets of `F` containing `x`, is a block. -/
private theorem isBlock_sInter_isClosed_sdiff {F : Set X} (hFb : IsBlock G F) (x : X) :
    IsBlock G (⋂₀ {U : Set X | IsClosed U ∧ U ⊆ F ∧ IsClosed (F \ U) ∧ x ∈ U}) := by
  set 𝒰 := {U : Set X | IsClosed U ∧ U ⊆ F ∧ IsClosed (F \ U) ∧ x ∈ U}
  rcases 𝒰.eq_empty_or_nonempty with h𝒰 | ⟨U₀, hU₀⟩
  · simp [h𝒰, IsBlock.univ]
  have hQF : ⋂₀ 𝒰 ⊆ F := (sInter_subset_of_mem hU₀).trans hU₀.2.1
  -- It suffices that `g • Q ⊆ Q` as soon as `g` carries one point of `Q` into `Q`.
  have key {g : G} {a : X} (ha : a ∈ ⋂₀ 𝒰) (hga : g • a ∈ ⋂₀ 𝒰) : g • ⋂₀ 𝒰 ⊆ ⋂₀ 𝒰 := by
    have hgF : g • F = F := isBlock_iff_smul_eq_of_mem.1 hFb (hQF ha) (hQF hga)
    have hmem (z : X) : g • z ∈ F ↔ z ∈ F := by
      conv_lhs => rw [← hgF, smul_mem_smul_set_iff]
    rintro _ ⟨q, hq, rfl⟩ U hU
    -- The translate `g⁻¹ • U` is again relatively clopen in `F`.
    have hsub : (g • ·) ⁻¹' U ⊆ F := fun z hz ↦ (hmem z).1 (hU.2.1 hz)
    have hcl : IsClosed ((g • ·) ⁻¹' U) := hU.1.preimage (continuous_const_smul g)
    have hsd : F \ (g • ·) ⁻¹' U = (g • ·) ⁻¹' (F \ U) := by
      ext z
      simp [hmem]
    have hcl' : IsClosed (F \ (g • ·) ⁻¹' U) :=
      hsd ▸ hU.2.2.1.preimage (continuous_const_smul g)
    -- It contains `a`, hence `x`, hence `q`.
    by_cases hx : g • x ∈ U
    · exact hq _ ⟨hcl, hsub, hcl', hx⟩
    · have hxF : x ∈ F := hU₀.2.1 hU₀.2.2.2
      exact absurd (hga U hU) (ha _ ⟨hcl', sdiff_subset,
        by rwa [sdiff_sdiff_cancel_left hsub], hxF, hx⟩).2
  refine isBlock_iff_smul_eq_of_mem.2 fun g a ha hga ↦ (key ha hga).antisymm ?_
  exact subset_smul_set_iff.2 (key hga (by rwa [inv_smul_smul]))

end Block

section Compact

variable {K X : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X]
  [MulAction K X] [ContinuousSMul K X]

/-- Let `F` be a closed block of a compact group with preconnected closed image `D` in the orbit
space. A nonempty relatively clopen subset of `F` still has image `D`. -/
private theorem image_quotientMk_eq_of_isClosed_sdiff {D : Set (orbitRel.Quotient K X)}
    (hD : IsPreconnected D) (hDc : IsClosed D) {F U : Set X} (hF : IsClosed F)
    (hFb : IsBlock K F) (hFD : Quotient.mk (orbitRel K X) '' F = D) (hU : IsClosed U)
    (hUF : U ⊆ F) (hFU : IsClosed (F \ U)) (hne : U.Nonempty) :
    Quotient.mk (orbitRel K X) '' U = D := by
  set π := Quotient.mk (orbitRel K X)
  -- The points `V` of `F` with no translate in `U` form a closed set: as `F` is a block, only the
  -- `k` with `k • F = F` matter, and for these the condition is `k • z ∈ F \ U`.
  set V := F \ π ⁻¹' (π '' U)
  have hV : IsClosed V := by
    have : V = F ∩ ⋂ (k : K) (_ : k • F = F), (k • ·) ⁻¹' (F \ U) := by
      ext z
      simp only [V, mem_sdiff, mem_preimage, mem_image, not_exists, not_and, mem_inter_iff,
        mem_iInter]
      refine and_congr_right fun hz ↦ ⟨fun h k hk ↦ ⟨hk ▸ smul_mem_smul_set hz, fun hkz ↦
        h _ hkz orbitRel.Quotient.quotient_smul_eq⟩, fun h u hu huz ↦ ?_⟩
      obtain ⟨k, rfl⟩ := TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 huz.symm
      exact (h k (isBlock_iff_smul_eq_of_mem.1 hFb hz (hUF hu))).2 hu
    rw [this]
    exact hF.inter (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      hFU.preimage (continuous_const_smul k))
  -- So `D` is covered by the disjoint closed sets `π '' U` and `π '' V`.
  have hdisj : Disjoint (π '' U) (π '' V) := by
    rw [disjoint_left]
    rintro _ hu ⟨v, hv, rfl⟩
    exact hv.2 hu
  have hcover : D ⊆ π '' U ∪ π '' V := by
    rw [← hFD]
    rintro _ ⟨f, hf, rfl⟩
    exact or_iff_not_imp_left.2 fun h ↦ mem_image_of_mem _ ⟨hf, h⟩
  have hUD : π '' U ⊆ D := hFD ▸ image_mono hUF
  refine hUD.antisymm <| ((isPreconnected_iff_subset_of_fully_disjoint_closed hDc).1 hD _ _
    (isClosedMap_quotientMk_of_compactSpace _ hU) (isClosedMap_quotientMk_of_compactSpace _ hV)
    hcover hdisj).resolve_right fun h ↦ ?_
  obtain ⟨u, hu⟩ := hne
  exact disjoint_left.1 hdisj (mem_image_of_mem _ hu) (h (hUD (mem_image_of_mem _ hu)))

/-- The orbit projection of a compact group sends the intersection of a nonempty directed family of
closed sets with common image `D` onto `D`. -/
private theorem image_quotientMk_sInter_eq {D : Set (orbitRel.Quotient K X)} {𝒰 : Set (Set X)}
    (hne : 𝒰.Nonempty) (hd : DirectedOn (· ⊇ ·) 𝒰) (hc : ∀ U ∈ 𝒰, IsClosed U)
    (hD : ∀ U ∈ 𝒰, Quotient.mk (orbitRel K X) '' U = D) :
    Quotient.mk (orbitRel K X) '' ⋂₀ 𝒰 = D := by
  have := hne.to_subtype
  rw [sInter_eq_iInter, TauCeti.image_iInter_of_isCompact_preimage_singleton
    (fun _ ↦ isProperMap_quotientMk_of_compactSpace.isCompact_preimage isCompact_singleton) _
    (fun U ↦ hc _ U.property) hd.directed_val, iInter_congr fun U ↦ hD _ U.property, iInter_const]

/-- A minimal closed block with preconnected closed image `D` in the orbit space is preconnected:
by minimality it is the quasi-component of each of its points. -/
private theorem isPreconnected_of_minimal_isBlock {D : Set (orbitRel.Quotient K X)}
    (hDc : IsClosed D) (hD : IsPreconnected D) {F : Set X}
    (hF : Minimal (fun F ↦ IsClosed F ∧ IsBlock K F ∧ Quotient.mk (orbitRel K X) '' F = D) F) :
    IsPreconnected F := by
  obtain ⟨hFc, hFb, hFD⟩ := hF.prop
  have key {x : X} (hx : x ∈ F) {u v : Set X} (hu : IsClosed u) (hv : IsClosed v)
      (hcover : F ⊆ u ∪ v) (hdisj : Disjoint u v) (hxu : x ∈ u) : F ⊆ u := by
    set 𝒰 := {U : Set X | IsClosed U ∧ U ⊆ F ∧ IsClosed (F \ U) ∧ x ∈ U}
    have hF𝒰 : F ∈ 𝒰 := ⟨hFc, Subset.rfl, by simp, hx⟩
    have hsd : F \ (F ∩ u) = F ∩ v := by
      rw [sdiff_self_inter]
      exact Subset.antisymm (fun z hz ↦ ⟨hz.1, (hcover hz.1).resolve_left hz.2⟩)
        fun z hz ↦ ⟨hz.1, disjoint_right.1 hdisj hz.2⟩
    have hu𝒰 : F ∩ u ∈ 𝒰 :=
      ⟨hFc.inter hu, inter_subset_left, hsd ▸ hFc.inter hv, hx, hxu⟩
    have hdir : DirectedOn (· ⊇ ·) 𝒰 := fun V hV W hW ↦
      ⟨V ∩ W, ⟨hV.1.inter hW.1, inter_subset_left.trans hV.2.1,
        sdiff_inter ▸ hV.2.2.1.union hW.2.2.1, hV.2.2.2, hW.2.2.2⟩,
        inter_subset_left, inter_subset_right⟩
    have himage : Quotient.mk (orbitRel K X) '' ⋂₀ 𝒰 = D :=
      image_quotientMk_sInter_eq ⟨F, hF𝒰⟩ hdir (fun V hV ↦ hV.1) fun V hV ↦
        image_quotientMk_eq_of_isClosed_sdiff hD hDc hFc hFb hFD hV.1 hV.2.1 hV.2.2.1
          ⟨x, hV.2.2.2⟩
    have hle : F ⊆ ⋂₀ 𝒰 := hF.le_of_le ⟨isClosed_sInter fun V (hV : V ∈ 𝒰) ↦ hV.1,
      isBlock_sInter_isClosed_sdiff hFb x, himage⟩ (sInter_subset_of_mem hF𝒰)
    exact (hle.trans (sInter_subset_of_mem hu𝒰)).trans inter_subset_right
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hFc]
  intro u v hu hv hcover hdisj
  rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact .inl (empty_subset u)
  · exact (hcover hx).imp (key hx hu hv hcover hdisj)
      (key hx hv hu (union_comm u v ▸ hcover) hdisj.symm)

/-- **Closed preconnected sets lift along the orbit projection of a compact group.** For a
continuous action of a compact group `K` on any space `X`, every closed preconnected set of orbits
is the image of a closed preconnected subset of `X`. -/
theorem exists_isClosed_isPreconnected_image_quotientMk_eq {D : Set (orbitRel.Quotient K X)}
    (hDc : IsClosed D) (hD : IsPreconnected D) :
    ∃ F : Set X, IsClosed F ∧ IsPreconnected F ∧ Quotient.mk (orbitRel K X) '' F = D := by
  have hinv : IsInvariantBlock K (Quotient.mk (orbitRel K X) ⁻¹' D) :=
    TauCeti.isInvariantBlock_iff_preimage_image_quotientMk.2
      (by rw [image_preimage_eq _ Quotient.mk_surjective])
  -- Take a minimal closed block `F` with image `D`.
  obtain ⟨F, -, hF⟩ := zorn_superset_nonempty
    {F : Set X | IsClosed F ∧ IsBlock K F ∧ Quotient.mk (orbitRel K X) '' F = D}
    (fun c hc hchain hne ↦ ⟨⋂₀ c, ⟨isClosed_sInter fun U hU ↦ (hc hU).1,
      sInter_eq_iInter ▸ IsBlock.iInter fun U ↦ (hc U.property).2.1,
      image_quotientMk_sInter_eq hne (fun U hU V hV ↦ (hchain.total hU hV).elim
        (fun h ↦ ⟨U, hU, Subset.rfl, h⟩) fun h ↦ ⟨V, hV, h, Subset.rfl⟩)
        (fun U hU ↦ (hc hU).1) fun U hU ↦ (hc hU).2.2⟩,
      fun U hU ↦ sInter_subset_of_mem hU⟩)
    _ ⟨hDc.preimage continuous_quot_mk, hinv.isBlock, image_preimage_eq _ Quotient.mk_surjective⟩
  exact ⟨F, hF.prop.1, isPreconnected_of_minimal_isBlock hDc hD hF, hF.prop.2.2⟩

end Compact

end MulAction

namespace ConnectedComponents

open MulAction

/-- If a group element carries the component of `x` to the component of `y`, the orbits of `x` and
`y` lie in the same component of the orbit space. The group need not be compact. -/
theorem mk_quotientMk_eq_of_smul_mk_eq {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] {x y : X} {g : G} (h : g • mk x = mk y) :
    (mk (Quotient.mk (orbitRel G X) x) : ConnectedComponents (orbitRel.Quotient G X)) =
      mk (Quotient.mk (orbitRel G X) y) := by
  have hq : Continuous (Quotient.mk (orbitRel G X)) := continuous_quot_mk
  have hg : Quotient.mk (orbitRel G X) (g • x) = Quotient.mk _ x :=
    orbitRel.Quotient.quotient_smul_eq
  rw [← hg, ← hq.connectedComponentsMap_mk, ← hq.connectedComponentsMap_mk, ← smul_mk, h]

section Comparison

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- The orbit projection induces a map from orbits of components to components of orbits. -/
noncomputable def orbitRelQuotientMap :
    orbitRel.Quotient G (ConnectedComponents X) → ConnectedComponents (orbitRel.Quotient G X) :=
  TauCeti.MulAction.orbitRelQuotientLift
    (continuous_quotient_mk' (s := orbitRel G X)).connectedComponentsMap fun g c ↦ by
      obtain ⟨x, rfl⟩ := surjective_coe c
      rw [smul_mk, Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk]
      exact congrArg mk orbitRel.Quotient.quotient_smul_eq

/-- The comparison sends the orbit of the component of a point to the component of its orbit. -/
@[simp]
theorem orbitRelQuotientMap_mk (x : X) :
    orbitRelQuotientMap (Quotient.mk (orbitRel G _) (ConnectedComponents.mk x)) =
      ConnectedComponents.mk (Quotient.mk (orbitRel G X) x) := by
  exact (TauCeti.MulAction.orbitRelQuotientLift_mk _).trans
    (Continuous.connectedComponentsMap_mk _ _)

/-- The comparison is continuous for every action by continuous maps. -/
@[fun_prop]
theorem continuous_orbitRelQuotientMap :
    Continuous (orbitRelQuotientMap (G := G) (X := X)) :=
  TauCeti.continuous_orbitRelQuotientLift_iff.mpr
    (Continuous.connectedComponentsMap_continuous _)

/-- Every component of the orbit space contains the image of a component of the space. -/
theorem orbitRelQuotientMap_surjective :
    Function.Surjective (orbitRelQuotientMap (G := G) (X := X)) := by
  intro b
  obtain ⟨z, rfl⟩ := surjective_coe b
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  exact ⟨Quotient.mk _ (mk x), orbitRelQuotientMap_mk x⟩

/-- The composite projection from points to orbits of components is a quotient map. -/
theorem isQuotientMap_quotientMk_comp_mk :
    IsQuotientMap (Quotient.mk (orbitRel G (ConnectedComponents X)) ∘ ConnectedComponents.mk) :=
  (isQuotientMap_quotient_mk' (s := orbitRel G (ConnectedComponents X))).comp isQuotientMap_coe

/-- The comparison is bijective if the quotient of the component space is totally disconnected. -/
theorem orbitRelQuotientMap_bijective [TotallyDisconnectedSpace (orbitRel.Quotient G
    (ConnectedComponents X))] : Function.Bijective (orbitRelQuotientMap (G := G) (X := X)) := by
  let p := Quotient.mk (orbitRel G (ConnectedComponents X))
  have hp : IsQuotientMap (p ∘ ConnectedComponents.mk) := isQuotientMap_quotientMk_comp_mk
  have hinv (g : G) (x : X) : (p ∘ ConnectedComponents.mk) (g • x) =
      (p ∘ ConnectedComponents.mk) x := by
    rw [Function.comp_apply, Function.comp_apply, ← smul_mk]
    exact orbitRel.Quotient.quotient_smul_eq
  have h : Continuous (TauCeti.MulAction.orbitRelQuotientLift _ hinv) :=
    TauCeti.continuous_orbitRelQuotientLift_iff.mpr hp.continuous
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := hp.surjective a
    obtain ⟨y, rfl⟩ := hp.surjective b
    rw [Function.comp_apply, Function.comp_apply, orbitRelQuotientMap_mk,
      orbitRelQuotientMap_mk] at hab
    have he := congrArg h.connectedComponentsLift hab
    rw [Continuous.connectedComponentsLift_apply_coe, Continuous.connectedComponentsLift_apply_coe,
      TauCeti.MulAction.orbitRelQuotientLift_mk, TauCeti.MulAction.orbitRelQuotientLift_mk] at he
    exact he
  · exact orbitRelQuotientMap_surjective

/-- An invariant clopen set is the pullback of a clopen set of component orbits. -/
theorem _root_.IsClopen.exists_isClopen_preimage_quotientMk_comp_mk_eq {s : Set X} (hs : IsClopen s)
    (hi : ∀ (g : G) (z : X), g • z ∈ s ↔ z ∈ s) :
    ∃ t : Set (orbitRel.Quotient G (ConnectedComponents X)), IsClopen t ∧
      (Quotient.mk (orbitRel G _) ∘ ConnectedComponents.mk) ⁻¹' t = s := by
  let p := Quotient.mk (orbitRel G (ConnectedComponents X))
  have hsat : p ⁻¹' (p '' (mk '' s)) = mk '' s := by
    apply TauCeti.isInvariantBlock_iff_preimage_image_quotientMk.1
    intro g
    apply image_subset_iff.2
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g • x, (hi g x).2 hx, (smul_mk g x).symm⟩
  have hp : IsQuotientMap p := isQuotientMap_quotient_mk'
  refine ⟨p '' (mk '' s), hp.isClopen_preimage.1 ?_, ?_⟩
  · rw [hsat]
    exact hs.image_connectedComponentsMk
  · rw [Set.preimage_comp, hsat, hs.preimage_image_connectedComponentsMk]

/-- If any two points in distinct component orbits are separated by an invariant clopen set,
the space of component orbits is totally separated. -/
theorem totallySeparatedSpace_orbitRelQuotient_of_forall_exists_isClopen
    (hsep : ∀ x y : X, Quotient.mk (orbitRel G _) (ConnectedComponents.mk x) ≠
      Quotient.mk (orbitRel G _) (ConnectedComponents.mk y) →
      ∃ s : Set X, IsClopen s ∧ (∀ (g : G) (z : X), g • z ∈ s ↔ z ∈ s) ∧ x ∈ s ∧ y ∉ s) :
    TotallySeparatedSpace (orbitRel.Quotient G (ConnectedComponents X)) := by
  refine totallySeparatedSpace_iff_exists_isClopen.mpr ?_
  intro a b hab
  have hp := isQuotientMap_quotientMk_comp_mk (G := G) (X := X)
  obtain ⟨x, rfl⟩ := hp.surjective a
  obtain ⟨y, rfl⟩ := hp.surjective b
  obtain ⟨s, hs, hi, hx, hy⟩ := hsep x y hab
  obtain ⟨t, hc, he⟩ := hs.exists_isClopen_preimage_quotientMk_comp_mk_eq hi
  rw [← he] at hx hy
  exact ⟨t, hc, hx, hy⟩

/-- If any two points in distinct component orbits are separated by an invariant clopen set,
the comparison is bijective. -/
theorem orbitRelQuotientMap_bijective_of_forall_exists_isClopen
    (hsep : ∀ x y : X, Quotient.mk (orbitRel G _) (ConnectedComponents.mk x) ≠
      Quotient.mk (orbitRel G _) (ConnectedComponents.mk y) →
      ∃ s : Set X, IsClopen s ∧ (∀ (g : G) (z : X), g • z ∈ s ↔ z ∈ s) ∧ x ∈ s ∧ y ∉ s) :
    Function.Bijective (orbitRelQuotientMap (G := G) (X := X)) := by
  have := totallySeparatedSpace_orbitRelQuotient_of_forall_exists_isClopen hsep
  exact orbitRelQuotientMap_bijective

end Comparison

section Compact

variable {K X : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X]
  [MulAction K X] [ContinuousSMul K X]

/-- **The components over a component of the orbit space form one orbit.** For a continuous action
of a compact group `K` on any space `X`, two points of `X` have orbits in the same connected
component of the orbit space exactly when some element of `K` carries the connected component of
one to that of the other. -/
theorem mk_quotientMk_eq_mk_quotientMk_iff {x y : X} :
    (mk (Quotient.mk (orbitRel K X) x) : ConnectedComponents (orbitRel.Quotient K X)) =
        mk (Quotient.mk (orbitRel K X) y) ↔ ∃ k : K, k • mk x = mk y := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hk⟩ ↦ mk_quotientMk_eq_of_smul_mk_eq hk⟩
  obtain ⟨F, -, hF, hFD⟩ := exists_isClosed_isPreconnected_image_quotientMk_eq (K := K) (X := X)
    isClosed_connectedComponent
    (isPreconnected_connectedComponent (x := Quotient.mk (orbitRel K X) y))
  have hlift {z : X} (hz : Quotient.mk (orbitRel K X) z ∈
      connectedComponent (Quotient.mk (orbitRel K X) y)) : ∃ k : K, k • z ∈ F := by
    rw [← hFD] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    obtain ⟨k, rfl⟩ := TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hwz.symm
    exact ⟨k, hw⟩
  obtain ⟨k, hk⟩ := hlift (coe_eq_coe'.1 h)
  obtain ⟨l, hl⟩ := hlift mem_connectedComponent
  refine ⟨l⁻¹ * k, ?_⟩
  rw [mul_smul, inv_smul_eq_iff, smul_mk, smul_mk]
  exact coe_eq_coe'.2 (hF.subset_connectedComponent hl hk)

/-- **The components of the orbit space of a compact group are the orbits of components.** For a
continuous action of a compact group `K` on any space `X`, the space of `K`-orbits of connected
components of `X` is homeomorphic to the space of connected components of the orbit space, the
orbit of the component of `x` corresponding to the component of the orbit of `x`. -/
noncomputable def orbitRelQuotientHomeomorph (K X : Type*) [Group K] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X] :
    orbitRel.Quotient K (ConnectedComponents X) ≃ₜ ConnectedComponents (orbitRel.Quotient K X) :=
  have hq : IsQuotientMap (Quotient.mk (orbitRel K X)) :=
    isOpenQuotientMap_quotientMk.isQuotientMap
  IsQuotientMap.orbitRelQuotientHomeomorph (q := hq.continuous.connectedComponentsMap)
    ⟨hq.isCoinducing.connectedComponentsMap,
      hq.continuous.connectedComponentsMap_surjective hq.surjective⟩
    (surjective_coe.forall₂.2 fun x y ↦ by
      rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, eq_comm,
        mk_quotientMk_eq_mk_quotientMk_iff, mem_orbit_iff])

/-- `ConnectedComponents.orbitRelQuotientHomeomorph` sends the orbit of the component of `x` to the
component of the orbit of `x`. -/
@[simp]
theorem orbitRelQuotientHomeomorph_mk (x : X) :
    orbitRelQuotientHomeomorph K X (Quotient.mk _ (mk x)) = mk (Quotient.mk _ x) :=
  IsQuotientMap.orbitRelQuotientHomeomorph_mk _ _ _

/-- For a compact group acting continuously, the comparison is the forward map of the
homeomorphism of component spaces. -/
-- Keep this rewrite explicit so that `simp` can cancel the homeomorphism with its inverse.
theorem coe_orbitRelQuotientHomeomorph :
    ⇑(orbitRelQuotientHomeomorph K X) = orbitRelQuotientMap (G := K) (X := X) := by
  funext a
  obtain ⟨x, rfl⟩ := (isQuotientMap_quotientMk_comp_mk (G := K) (X := X)).surjective a
  rw [Function.comp_apply, orbitRelQuotientHomeomorph_mk, orbitRelQuotientMap_mk]

/-- The inverse of `ConnectedComponents.orbitRelQuotientHomeomorph` sends the component of the
orbit of `x` to the orbit of the component of `x`. -/
@[simp]
theorem orbitRelQuotientHomeomorph_symm_mk (x : X) :
    (orbitRelQuotientHomeomorph K X).symm (mk (Quotient.mk _ x)) = Quotient.mk _ (mk x) :=
  (Homeomorph.symm_apply_eq _).2 (orbitRelQuotientHomeomorph_mk x).symm

/-- **A compact group with preconnected orbit space permutes the components transitively**, and
conversely. The space `X` is arbitrary: its components need not be separated by clopen sets. -/
theorem isPretransitive_iff_preconnectedSpace_orbitRelQuotient :
    IsPretransitive K (ConnectedComponents X) ↔ PreconnectedSpace (orbitRel.Quotient K X) := by
  rw [pretransitive_iff_subsingleton_quotient,
    TauCeti.preconnectedSpace_iff_subsingleton_connectedComponents]
  exact (orbitRelQuotientHomeomorph K X).toEquiv.subsingleton_congr

end Compact

end ConnectedComponents

namespace MulAction

/-- **Components map onto components.** For a continuous action of a compact group, the orbit
projection carries the connected component of a point onto the connected component of its orbit. -/
theorem image_quotientMk_connectedComponent {K X : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X] (x : X) :
    Quotient.mk (orbitRel K X) '' connectedComponent x =
      connectedComponent (Quotient.mk (orbitRel K X) x) := by
  refine (continuous_quot_mk.image_connectedComponent_subset x).antisymm fun z hz ↦ ?_
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective z
  obtain ⟨k, hk⟩ := ConnectedComponents.mk_quotientMk_eq_mk_quotientMk_iff.1
    (ConnectedComponents.coe_eq_coe'.2 hz)
  exact ⟨k • y, ConnectedComponents.coe_eq_coe'.1 hk, orbitRel.Quotient.quotient_smul_eq⟩

end MulAction

namespace ConnectedComponents

open MulAction

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]

/-- If the action on the components of `X` is transitive, the orbit space is preconnected. The
group need not be compact. -/
theorem preconnectedSpace_orbitRelQuotient [IsPretransitive G (ConnectedComponents X)] :
    PreconnectedSpace (orbitRel.Quotient G X) :=
  TauCeti.preconnectedSpace_iff_subsingleton_connectedComponents.2 ⟨surjective_coe.forall₂.2 <|
    Quotient.mk_surjective.forall₂.2 fun x y ↦
      let ⟨_, hg⟩ := exists_smul_eq G (mk x) (mk y)
      mk_quotientMk_eq_of_smul_mk_eq hg⟩

/-- If the orbit space is preconnected and every orbit of components is open in the space of
components, the action on components is transitive. The group need not be compact. -/
theorem isPretransitive_of_forall_isOpen_orbit [PreconnectedSpace (orbitRel.Quotient G X)]
    (h : ∀ c : ConnectedComponents X, IsOpen (orbit G c)) :
    IsPretransitive G (ConnectedComponents X) := by
  suffices hc : ∀ c : ConnectedComponents X, orbit G c = univ from
    ⟨fun c d ↦ mem_orbit_iff.1 (hc c ▸ mem_univ d)⟩
  intro c
  have hclopen : IsClopen (orbit G c) :=
    ⟨TauCeti.isClosed_orbit_of_forall_isOpen_orbit h c, h c⟩
  refine surjective_coe.preimage_injective <|
    (preconnectedSpace_orbitRelQuotient_iff.1 ‹_› _ (hclopen.preimage continuous_coe)
      fun g x hx ↦ ?_).resolve_left ?_
  · rw [mem_preimage, ← smul_mk]
    exact mem_orbit_of_mem_orbit g hx
  · obtain ⟨x, rfl⟩ := surjective_coe c
    exact Nonempty.ne_empty ⟨x, mem_orbit_self _⟩

/-- **Transitivity on components through one compact level.** Let `K` be a compact subgroup of a
topological group `G` acting on `X`, and suppose that the connected components of the orbit space
`X / K` are open, for instance because `X / K` is locally connected. Then `G` permutes the
connected components of `X` transitively exactly when `X / G` is preconnected. The openness
hypothesis cannot be dropped, even for `G` discrete with `K` trivial. -/
theorem isPretransitive_iff_preconnectedSpace_orbitRelQuotient_of_discreteTopology
    [TopologicalSpace G] (K : Subgroup G) [CompactSpace K] [ContinuousSMul K X]
    [DiscreteTopology (ConnectedComponents (orbitRel.Quotient K X))] :
    IsPretransitive G (ConnectedComponents X) ↔ PreconnectedSpace (orbitRel.Quotient G X) := by
  refine ⟨fun _ ↦ preconnectedSpace_orbitRelQuotient, fun _ ↦
    isPretransitive_of_forall_isOpen_orbit fun c ↦ ?_⟩
  -- The orbits of `K` on components are the fibres of a continuous map to a discrete space.
  have hK (c : ConnectedComponents X) : IsOpen (orbit K c) := by
    have := (orbitRelQuotientHomeomorph K X).symm.discreteTopology
    have hq : Continuous (Quotient.mk (orbitRel K (ConnectedComponents X))) := continuous_quot_mk
    convert (isOpen_discrete {Quotient.mk (orbitRel K (ConnectedComponents X)) c}).preimage hq
    ext d
    rw [mem_preimage, mem_singleton_iff, Quotient.eq, orbitRel_apply]
  refine isOpen_iff_forall_mem_open.2 fun d hd ↦ ⟨orbit K d, ?_, hK d, mem_orbit_self d⟩
  intro e he
  obtain ⟨k, rfl⟩ := mem_orbit_iff.1 he
  obtain ⟨y, rfl⟩ := surjective_coe d
  -- The action of `K` on components is the restriction of the action of `G`.
  rw [smul_mk, Subgroup.smul_def, ← smul_mk]
  exact mem_orbit_of_mem_orbit (k : G) hd

end ConnectedComponents

/-! ### Spaces with open components -/

namespace ConnectedComponents

open MulAction

section Slice

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]

variable (G) in
/-- A connected component `c` of `X`, as a subset of `X` with the action of the stabilizer of `c`
in `G`. -/
def toSubMulAction (c : ConnectedComponents X) : SubMulAction (stabilizer G c) X where
  carrier := mk ⁻¹' {c}
  smul_mem' g x hx := by
    rw [mem_preimage, mem_singleton_iff] at hx ⊢
    rw [Subgroup.smul_def, ← smul_mk, hx, mem_stabilizer_iff.1 g.property]

/-- The points of the component `c` are the points whose component is `c`. -/
@[simp]
theorem mem_toSubMulAction {c : ConnectedComponents X} {x : X} :
    x ∈ c.toSubMulAction G ↔ mk x = c :=
  Iff.rfl

/-- The set underlying a component is a fibre of the projection to the components. -/
theorem coe_toSubMulAction (c : ConnectedComponents X) :
    (c.toSubMulAction G : Set X) = mk ⁻¹' {c} :=
  (rfl)

/-- The set underlying the component of `x` is the connected component of `x`. -/
@[simp]
theorem coe_toSubMulAction_mk (x : X) :
    ((mk x).toSubMulAction G : Set X) = connectedComponent x :=
  connectedComponents_preimage_singleton

/-- A component is a connected space. -/
instance connectedSpace_toSubMulAction (c : ConnectedComponents X) :
    ConnectedSpace (c.toSubMulAction G) := by
  obtain ⟨x, rfl⟩ := surjective_coe c
  exact isConnected_iff_connectedSpace.1 (coe_toSubMulAction_mk (G := G) x ▸
    isConnected_connectedComponent)

/-- The quotients of the component `c` by its stabilizers in two equal subgroups of `G` are
homeomorphic. -/
noncomputable def orbitRelQuotientHomeomorphOfEq {H H' : Subgroup G} (h : H = H')
    (c : ConnectedComponents X) :
    orbitRel.Quotient (stabilizer H c) (c.toSubMulAction H) ≃ₜ
      orbitRel.Quotient (stabilizer H' c) (c.toSubMulAction H') :=
  .cast (fun Γ : Subgroup G ↦ orbitRel.Quotient (stabilizer Γ c) (c.toSubMulAction Γ)) h

/-- The homeomorphism for two equal subgroups sends the orbit of `x` to the orbit of `x`. -/
@[simp]
theorem orbitRelQuotientHomeomorphOfEq_mk {H H' : Subgroup G} (h : H = H')
    (c : ConnectedComponents X) (x : c.toSubMulAction H) :
    orbitRelQuotientHomeomorphOfEq h c (Quotient.mk _ x) =
      Quotient.mk _ ⟨x, mem_toSubMulAction.2 (mem_toSubMulAction.1 x.property)⟩ := by
  subst h
  exact DFunLike.congr_fun (Homeomorph.cast_refl _) _

/-- The inverse of the homeomorphism for `H = H'` is that for `H' = H`. -/
@[simp]
theorem orbitRelQuotientHomeomorphOfEq_symm {H H' : Subgroup G} (h : H = H')
    (c : ConnectedComponents X) :
    (orbitRelQuotientHomeomorphOfEq h c).symm = orbitRelQuotientHomeomorphOfEq h.symm c :=
  Homeomorph.cast_symm _ h

/-- An element `g` of `G` carries the points of the component `c` to points of the component `g c`,
whatever subgroups act on the two. -/
theorem smul_mem_toSubMulAction {H H' : Subgroup G} {c d : ConnectedComponents X} {g : G} {x : X}
    (hd : d = g • c) (hx : x ∈ c.toSubMulAction H) : g • x ∈ d.toSubMulAction H' := by
  rw [mem_toSubMulAction] at hx ⊢
  rw [← smul_mk, hx, hd]

/-- An element of `G` carrying a point of the component `c` into `c` stabilizes `c`. -/
theorem mem_stabilizer_of_smul_mem_toSubMulAction {c : ConnectedComponents X} {g : G} {x : X}
    (hx : x ∈ c.toSubMulAction G) (hgx : g • x ∈ c.toSubMulAction G) : g ∈ stabilizer G c := by
  rw [mem_toSubMulAction] at hx hgx
  rw [mem_stabilizer_iff, ← hx, smul_mk, hgx, hx]

/-- The map from the orbit space of a component `c` by its stabilizer to the orbit space of `X` is
injective. -/
theorem orbitRelQuotientMap_toSubMulAction_injective (c : ConnectedComponents X) :
    Function.Injective (c.toSubMulAction G).orbitRelQuotientMap :=
  (c.toSubMulAction G).orbitRelQuotientMap_injective fun _ _ ↦
    mem_stabilizer_of_smul_mem_toSubMulAction

/-- If the components of `X` are open, the orbit space of a component `c` by its stabilizer is an
open subspace of the orbit space of `X`. -/
theorem isOpenEmbedding_orbitRelQuotientMap_toSubMulAction
    [DiscreteTopology (ConnectedComponents X)] (c : ConnectedComponents X) :
    IsOpenEmbedding (c.toSubMulAction G).orbitRelQuotientMap :=
  (c.toSubMulAction G).isOpenEmbedding_orbitRelQuotientMap
    (coe_toSubMulAction (G := G) c ▸ (isOpen_discrete {c}).preimage continuous_coe) fun _ _ ↦
      mem_stabilizer_of_smul_mem_toSubMulAction

variable [TotallyDisconnectedSpace (orbitRel.Quotient G (ConnectedComponents X))]

/-- **The components of the orbit space are the orbits of components**, for every group acting by
continuous maps such that the space of component orbits is totally disconnected, for instance on a
space with open components. In `ConnectedComponents.mk_quotientMk_eq_mk_quotientMk_iff` the group is
compact instead. -/
theorem mk_quotientMk_eq_mk_quotientMk_iff_of_totallyDisconnectedSpace {x y : X} :
    (mk (Quotient.mk (orbitRel G X) x) : ConnectedComponents (orbitRel.Quotient G X)) =
      mk (Quotient.mk (orbitRel G X) y) ↔ ∃ g : G, g • mk x = mk y := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hg⟩ ↦ mk_quotientMk_eq_of_smul_mk_eq hg⟩
  rw [← orbitRelQuotientMap_mk, ← orbitRelQuotientMap_mk] at h
  exact TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1
    (orbitRelQuotientMap_bijective.1 h)

/-- If the space of component orbits is totally disconnected, the image in the orbit space of the
component of `x` is the connected component of the orbit of `x`. -/
theorem range_orbitRelQuotientMap_toSubMulAction (x : X) :
    range ((mk x).toSubMulAction G).orbitRelQuotientMap =
      connectedComponent (Quotient.mk (orbitRel G X) x) := by
  ext z
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective z
  rw [← coe_eq_coe', mk_quotientMk_eq_mk_quotientMk_iff_of_totallyDisconnectedSpace,
    SubMulAction.range_orbitRelQuotientMap, mem_image]
  constructor
  · rintro ⟨w, hw, hwy⟩
    obtain ⟨g, rfl⟩ := TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hwy
    exact ⟨g⁻¹, by rw [smul_mk, inv_smul_smul, mem_toSubMulAction.1 (SetLike.mem_coe.1 hw)]⟩
  · rintro ⟨g, hg⟩
    refine ⟨g • y, ?_, orbitRel.Quotient.quotient_smul_eq⟩
    rw [SetLike.mem_coe, mem_toSubMulAction, ← smul_mk g y, hg]

end Slice

section ContinuousSMul

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-- For a continuous action of a topological group, the identity component of the group stabilizes
every connected component of the space. -/
theorem connectedComponentOfOne_le_stabilizer [IsTopologicalGroup G] (c : ConnectedComponents X) :
    Subgroup.connectedComponentOfOne G ≤ stabilizer G c := fun g hg ↦ by
  obtain ⟨x, rfl⟩ := surjective_coe c
  rw [Subgroup.mem_connectedComponentOfOne_iff] at hg
  rw [mem_stabilizer_iff, smul_mk, coe_eq_coe']
  simpa using (continuous_id.smul continuous_const : Continuous fun g : G ↦ g • x)
    |>.image_connectedComponent_subset 1 (mem_image_of_mem _ hg)

/-- For a continuous action of a group whose connected components are open, the stabilizer of a
connected component of the space is open. -/
theorem isOpen_stabilizer [DiscreteTopology (ConnectedComponents G)] (c : ConnectedComponents X) :
    IsOpen (stabilizer G c : Set G) := by
  obtain ⟨x, rfl⟩ := surjective_coe c
  have hx : Continuous fun g : G ↦ g • x := continuous_id.smul continuous_const
  -- Whether `g` stabilizes the component of `x` depends only on the component of `g`.
  convert (isOpen_discrete (hx.connectedComponentsMap ⁻¹' {mk x})).preimage continuous_coe using 1
  ext g
  rw [SetLike.mem_coe, mem_stabilizer_iff, smul_mk, mem_preimage, mem_preimage,
    Continuous.connectedComponentsMap_mk, mem_singleton_iff]

end ContinuousSMul

end ConnectedComponents

open MulAction in
/-- **The components of a homogeneous space.** Let `G` be a topological group whose identity
component is open, acting on `X` such that the orbit map `g ↦ g • x` is an open quotient map. Then
the connected component of `x` is its orbit under the identity component of `G`. -/
theorem IsOpenQuotientMap.connectedComponent_eq_orbit {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology (ConnectedComponents G)] [TopologicalSpace X]
    [MulAction G X] {x : X} (hx : IsOpenQuotientMap fun g : G ↦ g • x) :
    connectedComponent x = orbit (Subgroup.connectedComponentOfOne G) x := by
  have hopen := hx.isOpenMap.isOpen_orbit hx.surjective (H := Subgroup.connectedComponentOfOne G) <|
    Subgroup.coe_connectedComponentOfOne (G := G) ▸
      ConnectedComponents.discreteTopology_iff.1 inferInstance 1
  exact (IsPreconnected.eq_connectedComponent_of_isClopen
    (isPreconnected_range (hx.continuous.comp continuous_subtypeVal :
      Continuous fun g : Subgroup.connectedComponentOfOne G ↦ (g : G) • x))
    ⟨TauCeti.isClosed_orbit_of_forall_isOpen_orbit hopen x, hopen x⟩ (mem_orbit_self x)).symm
