/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Bundle
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Subgroup
public import TauCeti.GroupTheory.GroupAction.SubMulAction
public import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.GroupAction.Orbit.Invariant
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Homeomorph.Quotient
import TauCeti.Topology.Maps.IsOpenMap

/-!
# Continuous maps, local charts and compactness of orbit spaces

This file records continuity results for maps out of group quotients that do not require
transitivity of an action, continuity of the residual action of a quotient group and of a commuting
action on an orbit space, and a compactness criterion for orbit spaces.

For a group acting by homeomorphisms, the orbit projection is an open embedding on any open set
where it is injective. The resulting open partial homeomorphism onto its image
(`IsOpen.quotientMkOn`) supplies the charts used to descend bundle trivializations to orbit spaces
(`Bundle.Trivialization.orbitRelQuotient`).

The orbit space of an action is compact as soon as some compact set meets every orbit, since the
orbit space is then the image of that set under the continuous orbit projection. When the action
is by homeomorphisms and the space is weakly locally compact, for instance a finite-dimensional
manifold, this is also necessary: the orbit projection is open, so the compact orbit space is the
image of a compact set. For a free properly discontinuous action this is how compactness of a
quotient manifold is read off from a compact fundamental domain upstairs.

## Main results

* `Topology.IsQuotientMap.orbitRelQuotientHomeomorph`: a quotient map whose fibres are the
  orbits identifies the orbit space with its target. For an action by homeomorphisms the map
  is open (`Topology.IsQuotientMap.isOpenQuotientMap_of_fibers_eq_orbits`).
* `Topology.IsQuotientMap.quotientGroupHomeomorph`: a quotient map `G → X` whose fibres are the
  left cosets of a subgroup `H` identifies `G ⧸ H` with `X`.
* `TauCeti.continuous_ofQuotientStabilizer` proves continuity of the orbit map descended to a
  stabilizer quotient when the corresponding orbit map is continuous.
* `TauCeti.continuous_orbitRelQuotientLift_iff`: the descent of a `G`-invariant map to the orbit
  space is continuous exactly when the map is.
* `TauCeti.continuous_section_orbitRelQuotientRec_iff`: the descent of a `G`-invariant section of
  the pullback of a family `V` over the orbit space is continuous, as a map into the total space,
  exactly when the section upstairs is.
* `MulActionHom.continuous_orbitRelQuotientMap` and `AddActionHom.continuous_orbitRelQuotientMap`:
  a continuous equivariant map descends to a continuous map of orbit spaces.
* `MulActionHom.compactSpace_orbitRelQuotient` and `AddActionHom.compactSpace_orbitRelQuotient`:
  compactness of the orbit space passes to the target of a continuous surjective equivariant map.
* `MulActionHom.isProperMap_orbitRelQuotientMap` and `AddActionHom.isProperMap_orbitRelQuotientMap`:
  a proper equivariant map descends to a proper map of orbit spaces when the acting-group map is
  surjective.
* `SubMulAction.continuous_orbitRelQuotientMap` and `SubAddAction.continuous_orbitRelQuotientMap`:
  the map `S / H → X / G` of orbit spaces induced by an `H`-invariant subset is continuous.
* `MulActionHom.isEmbedding_orbitRelQuotientMap`: an equivariant embedding descends to an
  embedding of orbit spaces when the acting-group map is surjective and the target action is by
  homeomorphisms.
* `IsOpen.isOpenEmbedding_quotientMk_domRestrict` and
  `IsOpen.isOpenEmbedding_addQuotientMk_domRestrict` show that for a group acting by
  homeomorphisms the orbit projection is an open embedding on any open set where it is injective.
* `IsOpen.isOpenEmbedding_quotientMk_domRestrict_of_disjoint_smul` and
  `IsOpen.isOpenEmbedding_addQuotientMk_domRestrict_of_disjoint_vadd` give the same conclusion
  when each nonidentity group element sends the open set to a set disjoint from it.
* `IsOpen.quotientMkOn`: for a group acting by homeomorphisms, the orbit projection restricted to
  an open set on which it is injective, as an open partial homeomorphism onto its image (with
  additive counterpart `IsOpen.addQuotientMkOn`).
* `SubMulAction.isOpenEmbedding_orbitRelQuotientMap`: for an open slice `S` for a subgroup `H`, an
  `H`-invariant open set moved into itself only by elements of `H`, the map `S / H → X / G` of
  orbit spaces is an open embedding. For `H = ⊥` this recovers
  `IsOpen.isOpenEmbedding_quotientMk_domRestrict_of_disjoint_smul`.
* `SubMulAction.eventually_exists_smul_mem_and_smul_mem_of_isEmbedding`: if the map
  `S / H → X / G` of orbit spaces is a topological embedding, then near each point of `S`, every
  point whose orbit meets `S` has translates in `S` arbitrarily close to it. This is a partial
  converse of the embedding criterion `SubMulAction.isEmbedding_orbitRelQuotientMap`: it recovers
  the local-return hypothesis `hloc`, but not the hypothesis `hS` that only elements of `H` carry a
  point of `S` into `S`.
* `MulActionHom.isOpenEmbedding_orbitRelQuotientMap`: an equivariant open embedding descends to an
  open embedding of orbit spaces when the acting-group map is surjective. For instance, an
  inclusion `p ≤ q` of invariant subsets with `p` open induces an open embedding `p / G → q / G`
  (`SubMulAction.isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE`). More generally, for
  invariant subsets `Z` and `U` with `U` open, the orbits of `Z ∩ U` form an open subset of the
  orbit space of `Z` (`SubMulAction.isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE_inf`).
* `SubMulAction.orbitRelQuotientHomeomorphClosure`: for an open slice `S` for a subgroup `H`, the
  orbit space `S / H` is homeomorphic to the orbit space under `G` of the union of the translates
  of `S`, by sending the `H`-orbit of a point to its `G`-orbit; it is the map of orbit spaces
  induced by `SubMulAction.toClosure` (`SubMulAction.coe_orbitRelQuotientHomeomorphClosure`), an
  open embedding (`SubMulAction.isOpenEmbedding_orbitRelQuotientMap_toClosure`).
* `SubMulAction.isEmbedding_orbitRelQuotientMap`: for a slice `S` for `H` that need not be open,
  the map `S / H → X / G` is a topological embedding as soon as a point near `s ∈ S` whose orbit
  meets `S` has a translate in `S` near `s`. The orbit-type pieces of the orbit space of a proper
  action are of this kind.
* `Subgroup.orbitRelQuotientContinuousMap`: for a subgroup `K` of `G`, the projection
  `M ⧸ K → M ⧸ G` of orbit spaces as a continuous map.
* `Subgroup.orbitRelQuotientHomeomorphMap`: for `f : G →* K` compatible with actions on `M`, the
  homeomorphism `M ⧸ Γ ≃ₜ M ⧸ Γ'` of orbit spaces of a subgroup `Γ` and its image `Γ'`.
* `Subgroup.orbitRelQuotientHomeomorph` (and `AddSubgroup.orbitRelQuotientHomeomorph`): for a
  normal subgroup `N` of `G`, the homeomorphism `(M ⧸ N) ⧸ (G ⧸ N) ≃ₜ M ⧸ G` of orbit spaces.
* `TauCeti.MulAction.compactSpace_orbitRelQuotient_of_isCompact`: if a compact set meets every
  orbit, the orbit space is compact.
* `TauCeti.MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact`: for an action by
  homeomorphisms of a weakly locally compact space, the orbit space is compact exactly when some
  compact set meets every orbit.
* `IsOpen.existsUnique_isOpen_isCompact_preimage_quotientMk_orbitRel_eq`: an invariant
  compact open set is the inverse image of a unique compact open set of the orbit space.
* `QuotientGroup.compactSpace_of_isCompact_mul_eq_univ`: the specialization of
  `TauCeti.MulAction.compactSpace_orbitRelQuotient_of_isCompact` to the right action of a subgroup
  `Γ`: if `K * Γ = G` for a compact set `K`, then `G ⧸ Γ` is compact, for any topology on the
  group `G`.
* `QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ`: if `Γ * K = G` for a compact set
  `K`, then `G ⧸ Γ` is compact, for any topology on the group `G` with continuous inversion.
* `QuotientGroup.compactSpace_iff_exists_isCompact_mul_eq_univ`: the specialization of
  `TauCeti.MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact` to the right action of a
  subgroup `Γ`: in a weakly locally compact group with separately continuous multiplication,
  `G ⧸ Γ` is compact exactly when `K * Γ = G` for a compact set `K`.
* `QuotientGroup.compactSpace_iff_exists_isCompact_coe_mul_eq_univ`: the same with
  `Γ * K = G`, when inversion is continuous as well.
* `MulAction.orbitRel.Quotient.continuousConstSMul_quotientGroup`: if `G` acts on `X` by
  homeomorphisms and `N` is a normal subgroup, then `G ⧸ N` acts on `X ⧸ N` by homeomorphisms.
* `MulAction.orbitRel.Quotient.continuousSMul_quotientGroup`: if `G` acts continuously on `X` and
  `N` is a normal subgroup, the residual action of `G ⧸ N` on `X ⧸ N`, `[g] • [x] = [g • x]`, is
  continuous: both projections are open quotient maps, so their product is a quotient map, and on
  representatives the residual action is the action of `G` followed by the projection.
* `MulAction.orbitRel.Quotient.instContinuousSMulOfSMulCommClass`: a continuous action of `L` on `Z`
  that commutes with an action of `K` by homeomorphisms descends to a continuous action of `L` on
  the orbit space of `K`. For instance a group `G` acts continuously by right translation, that is
  through `Gᵐᵒᵖ`, on the space `Γ \ G` of right cosets of a subgroup.
* `TauCeti.AddAction.orbitRelQuotientHomeomorphMultiplicative` and
  `TauCeti.MulAction.orbitRelQuotientHomeomorphAdditive`: canonical homeomorphisms identifying the
  orbit space of an action of `G` with that of `Multiplicative G` or `Additive G`.
* `TauCeti.MulAction.orbitRelQuotientSMulHomeomorph`: for an action by homeomorphisms, translation
  by `g` is a homeomorphism from the orbit space of a subgroup `H` to that of `gHg⁻¹`. It is
  functorial in `g` (`TauCeti.MulAction.orbitRelQuotientSMulHomeomorph_one`,
  `TauCeti.MulAction.orbitRelQuotientSMulHomeomorph_symm`,
  `TauCeti.MulAction.orbitRelQuotientSMulHomeomorph_trans`).
* `TauCeti.MulAction.orbitRelQuotientSubgroupOfHomeomorph`: for subgroups `H ≤ K`, the orbit space
  of `H.subgroupOf K` is homeomorphic to that of `H`.
* `Subgroup.exists_isCompact_forall_exists_apply_mul_eq`: if `(Γ ∩ N) \ N` is compact, a left
  `Γ ∩ N`-invariant function takes on `N g` only the values that it takes on `C g`, for a fixed
  compact subset `C` of `N`.

The compactness statements have additive versions, for `AddAction.orbitRel.Quotient` and for
`G ⧸ Γ` with `K + Γ = G`.
-/

public section

open MulAction

namespace IsOpen

open Set Topology
open scoped Pointwise

section QuotientCharts

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
  {U : Set X}

/-- For a group acting by homeomorphisms, the orbit projection is an open embedding on any open
set where it is injective. -/
@[to_additive isOpenEmbedding_addQuotientMk_domRestrict
/-- For an additive group acting by homeomorphisms, the additive orbit projection is an open
embedding on any open set where it is injective. -/]
theorem isOpenEmbedding_quotientMk_domRestrict (hU_open : IsOpen U)
    (hinj : Set.InjOn (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X) U) :
    IsOpenEmbedding
      (U.domRestrict (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X)) :=
  MulAction.isOpenQuotientMap_quotientMk.isOpenMap.isOpenEmbedding_domRestrict
    continuous_quot_mk.continuousOn hU_open hinj

/-- For a group acting by homeomorphisms, the orbit projection is an open embedding on an
open set disjoint from its translate by every nonidentity element. -/
@[to_additive isOpenEmbedding_addQuotientMk_domRestrict_of_disjoint_vadd
/-- For an additive group acting by homeomorphisms, the orbit projection is an open embedding on
an open set disjoint from its translate by every nonzero element. -/]
theorem isOpenEmbedding_quotientMk_domRestrict_of_disjoint_smul (hU_open : IsOpen U)
    (hU : ∀ g : G, g ≠ 1 → Disjoint (g • U) U) :
    IsOpenEmbedding
      (U.domRestrict (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X)) :=
  hU_open.isOpenEmbedding_quotientMk_domRestrict
    (TauCeti.MulAction.injOn_quotientMk_of_disjoint_smul hU)

end QuotientCharts

section QuotientMkOn

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
  {s : Set X} (hs : IsOpen s)
  (hinj : InjOn (Quotient.mk (MulAction.orbitRel G X)) s)

open Classical in
/-- For a group acting by homeomorphisms, the orbit projection restricted to an open set on which
it is injective, as an open partial homeomorphism onto its image. -/
@[to_additive addQuotientMkOn
/-- For an additive group acting by homeomorphisms, the additive orbit projection restricted to an
open set on which it is injective, as an open partial homeomorphism onto its image. -/]
noncomputable def quotientMkOn :
    OpenPartialHomeomorph X (MulAction.orbitRel.Quotient G X) :=
  if h : Nonempty X then
    OpenPartialHomeomorph.ofContinuousOpen (hinj.toPartialEquiv _ s) continuous_quot_mk.continuousOn
      isOpenMap_quotient_mk'_mul hs
  else
    haveI : IsEmpty X := not_nonempty_iff.mp h
    Homeomorph.empty.toOpenPartialHomeomorphOfImageEq s hs
      (Quotient.mk (MulAction.orbitRel G X) '' s)
      ((Set.eq_empty_of_isEmpty _).trans (Set.eq_empty_of_isEmpty _).symm)

/-- The source of `IsOpen.quotientMkOn` is the given open set. -/
@[to_additive (attr := simp) addQuotientMkOn_source
/-- The source of `IsOpen.addQuotientMkOn` is the given open set. -/]
theorem quotientMkOn_source : (hs.quotientMkOn hinj).source = s := by
  unfold IsOpen.quotientMkOn
  split_ifs <;> rfl

/-- The target of `IsOpen.quotientMkOn` is the image of the open set in the orbit space. -/
@[to_additive (attr := simp) addQuotientMkOn_target
/-- The target of `IsOpen.addQuotientMkOn` is the image of the open set in the orbit space. -/]
theorem quotientMkOn_target :
    (hs.quotientMkOn hinj).target = Quotient.mk (MulAction.orbitRel G X) '' s := by
  unfold IsOpen.quotientMkOn
  split_ifs <;> rfl

/-- `IsOpen.quotientMkOn` is the orbit projection. -/
@[to_additive (attr := simp) coe_addQuotientMkOn
/-- `IsOpen.addQuotientMkOn` is the additive orbit projection. -/]
theorem coe_quotientMkOn :
    ⇑(hs.quotientMkOn hinj) = Quotient.mk (MulAction.orbitRel G X) := by
  unfold IsOpen.quotientMkOn
  split_ifs with h
  · rfl
  · have : IsEmpty X := not_nonempty_iff.mp h
    exact funext isEmptyElim

/-- The inverse of `IsOpen.quotientMkOn` sends the orbit of a point of `s` back to that point. -/
@[to_additive (attr := simp) addQuotientMkOn_symm_apply_mk
/-- The inverse of `IsOpen.addQuotientMkOn` sends the additive orbit of a point of `s` back to
that point. -/]
theorem quotientMkOn_symm_apply_mk {x : X} (hx : x ∈ s) :
    (hs.quotientMkOn hinj).symm (Quotient.mk (MulAction.orbitRel G X) x) = x := by
  simpa only [IsOpen.coe_quotientMkOn] using
    (hs.quotientMkOn hinj).left_inv (by rwa [IsOpen.quotientMkOn_source])

/-- The inverse of `IsOpen.quotientMkOn` picks the representative in the open set. -/
@[to_additive coe_addQuotientMkOn_symm
/-- The inverse of `IsOpen.addQuotientMkOn` picks the representative in the open set. -/]
theorem coe_quotientMkOn_symm [Nonempty X] :
    ⇑(hs.quotientMkOn hinj).symm = Function.invFunOn (Quotient.mk (MulAction.orbitRel G X)) s := by
  unfold IsOpen.quotientMkOn
  rw [dite_eq_left ‹Nonempty X›]
  -- In the nonempty branch, the inverse of `hinj.toPartialEquiv` is `invFunOn` by definition.
  rfl

end QuotientMkOn

end IsOpen

namespace TauCeti

section Lift

variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {hf : ∀ (g : G) (x : X), f (g • x) = f x}

/-- The descent of a `G`-invariant map to the orbit space is continuous exactly when the map is. -/
theorem continuous_orbitRelQuotientLift_iff :
    Continuous (MulAction.orbitRelQuotientLift f hf) ↔ Continuous f := by
  have hq : Topology.IsQuotientMap (Quotient.mk (MulAction.orbitRel G X)) := isQuotientMap_quot_mk
  rw [hq.continuous_iff, MulAction.orbitRelQuotientLift_comp_mk]

open Bundle in
/-- The descent of an invariant section is continuous, as a map into the total space, exactly when
the section upstairs is. -/
theorem continuous_section_orbitRelQuotientRec_iff {F : Type*}
    {V : MulAction.orbitRel.Quotient G X → Type*} [TopologicalSpace (TotalSpace F V)]
    {t : ∀ x : X, V (Quotient.mk (MulAction.orbitRel G X) x)}
    {ht : ∀ (g : G) (x : X), t (g • x) ≍ t x} :
    Continuous (fun q ↦ TotalSpace.mk' F q (MulAction.orbitRelQuotientRec t ht q)) ↔
      Continuous fun x ↦ TotalSpace.mk' F (Quotient.mk (MulAction.orbitRel G X) x) (t x) := by
  have hq : Topology.IsQuotientMap (Quotient.mk (MulAction.orbitRel G X)) := isQuotientMap_quot_mk
  rw [hq.continuous_iff]
  simp only [Function.comp_def, MulAction.orbitRelQuotientRec_mk]

end Lift

/-- A continuous equivariant map descends to a continuous map of orbit spaces. -/
@[to_additive /-- A continuous equivariant map descends to a continuous map of orbit spaces. -/]
theorem _root_.MulActionHom.continuous_orbitRelQuotientMap
    {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    [TopologicalSpace X] [TopologicalSpace Y] {σ : G → H} (φ : X →ₑ[σ] Y)
    (hφ : Continuous φ) : Continuous φ.orbitRelQuotientMap :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    φ.orbitRelQuotientMap_comp_mk ▸ continuous_quot_mk.comp hφ

/-- A continuous surjective equivariant map from an action with compact orbit space shows that the
orbit space of the target is compact. -/
@[to_additive /-- A continuous surjective equivariant map from an additive action with compact orbit
space shows that the orbit space of the target is compact. -/]
theorem _root_.MulActionHom.compactSpace_orbitRelQuotient
    {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    [TopologicalSpace X] [TopologicalSpace Y] {σ : G → H} (φ : X →ₑ[σ] Y)
    [CompactSpace (MulAction.orbitRel.Quotient G X)] (hφ : Continuous φ)
    (hφs : Function.Surjective φ) : CompactSpace (MulAction.orbitRel.Quotient H Y) :=
  (φ.orbitRelQuotientMap_surjective hφs).compactSpace (φ.continuous_orbitRelQuotientMap hφ)

/-- **Proper equivariant maps descend to proper maps of orbit spaces.** The acting groups may
differ, as long as the map between them is surjective. No continuity of the actions is assumed. -/
@[to_additive /-- **Proper equivariant maps descend to proper maps of orbit spaces.** The acting
additive groups may differ, as long as the map between them is surjective. No continuity of the
actions is assumed. -/]
theorem _root_.MulActionHom.isProperMap_orbitRelQuotientMap
    {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    [TopologicalSpace X] [TopologicalSpace Y] {σ : G → H} (φ : X →ₑ[σ] Y)
    (hφ : IsProperMap φ) (hσ : Function.Surjective σ) : IsProperMap φ.orbitRelQuotientMap := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨φ.continuous_orbitRelQuotientMap hφ.continuous, fun C hC ↦ ?_,
      Quotient.mk_surjective.forall.2 fun y ↦ ?_⟩
  · rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
    convert hφ.isClosedMap _ (hC.preimage continuous_quotient_mk')
    ext y
    constructor
    · rintro ⟨q, hq, hqy⟩
      obtain ⟨x, hx, rfl⟩ := (φ.orbitRelQuotientMap_eq_mk_iff hσ).1 hqy
      exact ⟨x, hq, hx⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨_, hx, (φ.orbitRelQuotientMap_eq_mk_iff hσ).2 ⟨x, hxy, rfl⟩⟩
  · convert (hφ.isCompact_preimage (isCompact_singleton (x := y))).image continuous_quotient_mk'
    ext q
    exact φ.orbitRelQuotientMap_eq_mk_iff hσ

/-- The map `S / H → X / G` of orbit spaces induced by an `H`-invariant subset `S` of `X` is
continuous. -/
@[to_additive /-- The map `S / H → X / G` of orbit spaces induced by an `H`-invariant subset `S` of
`X` is continuous. -/]
theorem _root_.SubMulAction.continuous_orbitRelQuotientMap {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] {H : Subgroup G} (S : SubMulAction H X) :
    Continuous S.orbitRelQuotientMap :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    S.orbitRelQuotientMap_comp_mk ▸ continuous_quot_mk.comp continuous_subtypeVal

section Slice

open Set Topology

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]

/-- **Orbit spaces of open slices.** Let `S` be an open `H`-invariant subset of `X` such that every
element of `G` carrying a point of `S` into `S` lies in `H`. Then the map `S / H → X / G` sending
an `H`-orbit to its `G`-orbit is an open embedding of orbit spaces. -/
theorem _root_.SubMulAction.isOpenEmbedding_orbitRelQuotientMap {H : Subgroup G}
    (S : SubMulAction H X) (hS_open : IsOpen (S : Set X))
    (hS : ∀ (g : G) (y : X), y ∈ S → g • y ∈ S → g ∈ H) :
    IsOpenEmbedding S.orbitRelQuotientMap := by
  refine .of_continuous_injective_isOpenMap S.continuous_orbitRelQuotientMap
    (S.orbitRelQuotientMap_injective hS) fun U hU ↦ ?_
  -- The image of `U` is the image in `X / G` of the open set of points of `S` lying over `U`.
  rw [← Quotient.mk_surjective.image_preimage U, ← image_comp, S.orbitRelQuotientMap_comp_mk,
    image_comp]
  exact isOpenMap_quotient_mk'_mul _
    (hS_open.isOpenMap_subtypeVal _ (hU.preimage continuous_quot_mk))

/-- **Orbit spaces of slices returning near themselves.** Let `S` be an `H`-invariant subset of
`X` such that every element of `G` carrying a point of `S` into `S` lies in `H`. Suppose that near
every point `s` of `S`, every point whose `G`-orbit meets `S` has a translate in `S` arbitrarily
close to `s`: for every neighbourhood `O` of `s`, every `y` near `s` with `g • y ∈ S` for some `g`
has a translate in `S ∩ O`. Then the map `S / H → X / G` sending an `H`-orbit to its `G`-orbit is a
topological embedding of orbit spaces. -/
theorem _root_.SubMulAction.isEmbedding_orbitRelQuotientMap {H : Subgroup G}
    (S : SubMulAction H X) (hS : ∀ (g : G) (y : X), y ∈ S → g • y ∈ S → g ∈ H)
    (hloc : ∀ s ∈ S, ∀ O ∈ 𝓝 s, ∀ᶠ y in 𝓝 s, (∃ g : G, g • y ∈ S) →
      ∃ g : G, g • y ∈ S ∧ g • y ∈ O) :
    IsEmbedding S.orbitRelQuotientMap := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp S.continuous_orbitRelQuotientMap)
    (TopologicalSpace.le_def.mpr fun A hA ↦ ?_)⟩, S.orbitRelQuotientMap_injective hS⟩
  -- The points of `S` over `A` are the points of `S` in an open set `O` of `X`.
  obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.mp (hA.preimage continuous_quot_mk)
  replace hOA (s : S) : (s : X) ∈ O ↔ Quotient.mk (orbitRel H S) s ∈ A := Set.ext_iff.mp hOA s
  -- Near each point of `S` over `A`, the points whose orbit meets `S` have translates in `S ∩ O`.
  set E : Set X := {y | (∃ g : G, g • y ∈ S) → ∃ g : G, g • y ∈ S ∧ g • y ∈ O}
  have hE (s : S) (hs : Quotient.mk (orbitRel H S) s ∈ A) : (s : X) ∈ interior E :=
    mem_interior_iff_mem_nhds.mpr (hloc s s.property O (hO.mem_nhds ((hOA s).mpr hs)))
  -- The `G`-saturation `V` of the interior of `E` is open, with open image in `X / G`.
  set V : Set X := ⋃ g : G, (fun x : X ↦ g • x) ⁻¹' interior E
  have hV : IsOpen V := isOpen_iUnion fun g ↦ isOpen_interior.preimage (continuous_const_smul g)
  refine ⟨Quotient.mk (orbitRel G X) '' V, isOpenMap_quotient_mk'_mul _ hV, ?_⟩
  ext q
  induction q using Quotient.inductionOn with | h y =>
  rw [mem_preimage, S.orbitRelQuotientMap_mk]
  constructor
  · -- If the orbit of `y ∈ S` meets `V`, a translate of `y` lies in `S ∩ O`, and the element
    -- carrying `y` there lies in `H`.
    rintro ⟨v, hv, hvy⟩
    obtain ⟨g₁, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hvy))
    obtain ⟨g, hg⟩ := mem_iUnion.mp hv
    obtain ⟨g₂, hg₂S, hg₂O⟩ := interior_subset hg ⟨(g * g₁)⁻¹, by simp [mul_smul]⟩
    rw [← mul_smul, ← mul_smul] at hg₂S hg₂O
    convert (hOA ⟨_, hg₂S⟩).mp hg₂O using 1
    exact Quotient.sound ((orbitRel H S).symm ((S.orbitRel_iff hS).mpr (mem_orbit _ _)))
  · -- A point `y ∈ S` over `A` lies in the interior of `E`, hence in `V`.
    exact fun hy ↦ ⟨y, mem_iUnion.mpr ⟨1, by simpa only [mem_preimage, one_smul] using hE y hy⟩,
      rfl⟩

/-- **Embedded slices return near themselves.** Let `S` be an `H`-invariant subset of `X` whose
orbit map `S / H → X / G` is a topological embedding. Then near every point `s` of `S`, every point
whose `G`-orbit meets `S` has a translate in `S` lying in any prescribed neighbourhood of `s`. This
is a partial converse of the criterion `SubMulAction.isEmbedding_orbitRelQuotientMap`: it recovers
the local-return hypothesis `hloc`, but not the hypothesis `hS` that only elements of `H` carry a
point of `S` into `S`. -/
theorem _root_.SubMulAction.eventually_exists_smul_mem_and_smul_mem_of_isEmbedding {H : Subgroup G}
    (S : SubMulAction H X) (hS : IsEmbedding S.orbitRelQuotientMap) {s : X} (hs : s ∈ S)
    {O : Set X} (hO : O ∈ 𝓝 s) :
    ∀ᶠ y in 𝓝 s, (∃ g : G, g • y ∈ S) → ∃ g : G, g • y ∈ S ∧ g • y ∈ O := by
  have : ContinuousConstSMul H S :=
    ⟨fun k ↦ ((continuous_const_smul (k : G)).comp continuous_subtypeVal).subtype_mk _⟩
  -- The orbits through the points of `S` in the interior of `O` form an open set `A` of `S / H`.
  set A : Set (orbitRel.Quotient H S) :=
    Quotient.mk (orbitRel H S) '' (Subtype.val ⁻¹' interior O)
  have hA : IsOpen A := isOpenMap_quotient_mk'_mul _
    (isOpen_interior.preimage continuous_subtypeVal)
  -- It is the trace of an open set `B` of `X / G`.
  obtain ⟨B, hB, hBA⟩ := hS.isInducing.isOpen_iff.1 hA
  have hsB : Quotient.mk (orbitRel G X) s ∈ B := by
    rw [← S.orbitRelQuotientMap_mk ⟨s, hs⟩, ← mem_preimage, hBA]
    exact ⟨⟨s, hs⟩, mem_interior_iff_mem_nhds.2 hO, rfl⟩
  filter_upwards [(hB.preimage continuous_quot_mk).mem_nhds hsB] with y hy ⟨g, hg⟩
  -- The `H`-orbit of `g • y ∈ S` lies over `B`, so it contains a point of `S ∩ interior O`.
  have hgy : Quotient.mk (orbitRel H S) ⟨g • y, hg⟩ ∈ A := by
    rw [← hBA, mem_preimage, S.orbitRelQuotientMap_mk]
    rwa [show Quotient.mk (orbitRel G X) (g • y) = Quotient.mk (orbitRel G X) y from
      Quotient.sound (orbitRel_apply.2 ⟨g, rfl⟩)]
  obtain ⟨z, hzO, hz⟩ := hgy
  obtain ⟨k, -, hkz⟩ := S.quotientMk_eq_quotientMk_iff_exists_mem_smul_eq.1 hz.symm
  refine ⟨k * g, ?_, ?_⟩ <;> rw [mul_smul, hkz]
  exacts [z.property, interior_subset hzO]

end Slice

/-- An equivariant embedding descends to an embedding of orbit spaces when the map of acting
groups is surjective and the target action is by homeomorphisms. -/
theorem _root_.MulActionHom.isEmbedding_orbitRelQuotientMap
    {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    [TopologicalSpace X] [TopologicalSpace Y] [ContinuousConstSMul H Y]
    {σ : G → H} (φ : X →ₑ[σ] Y) (hφ : Topology.IsEmbedding φ)
    (hσ : Function.Surjective σ) : Topology.IsEmbedding φ.orbitRelQuotientMap := by
  refine isEmbedding_of_isOpenQuotientMap_of_isInducing φ φ.orbitRelQuotientMap
    (Quotient.mk _) (Quotient.mk _) φ.orbitRelQuotientMap_comp_mk
    hφ.isInducing isQuotientMap_quotient_mk'
    MulAction.isOpenQuotientMap_quotientMk (φ.orbitRelQuotientMap_injective hφ.injective hσ) ?_
  rintro y ⟨_, ⟨x, rfl⟩, hx⟩
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hx)
  obtain ⟨k, hk⟩ := hσ g⁻¹
  exact ⟨k • x, by simpa [map_smulₛₗ, hk] using congrArg (fun z ↦ g⁻¹ • z) hg.symm⟩

/-- An equivariant open embedding descends to an open embedding of orbit spaces when the map of
acting groups is surjective and the target action is by homeomorphisms. -/
theorem _root_.MulActionHom.isOpenEmbedding_orbitRelQuotientMap
    {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    [TopologicalSpace X] [TopologicalSpace Y] [ContinuousConstSMul H Y]
    {σ : G → H} (φ : X →ₑ[σ] Y) (hφ : Topology.IsOpenEmbedding φ)
    (hσ : Function.Surjective σ) : Topology.IsOpenEmbedding φ.orbitRelQuotientMap := by
  refine ⟨φ.isEmbedding_orbitRelQuotientMap hφ.isEmbedding hσ, ?_⟩
  -- The range downstairs is the image of the open range upstairs under the open projection.
  rw [φ.range_orbitRelQuotientMap]
  exact isOpenMap_quotient_mk'_mul _ hφ.isOpen_range

section SliceSaturation

open Set Topology

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]

/-- For invariant subsets `p ≤ q` of `X` with `p` open, the map `p / G → q / G` of orbit spaces
induced by the inclusion is an open embedding. -/
theorem _root_.SubMulAction.isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE
    {p q : SubMulAction G X} (h : p ≤ q) (hp : IsOpen (p : Set X)) :
    IsOpenEmbedding (SubMulAction.inclusionOfLE h).orbitRelQuotientMap :=
  (SubMulAction.inclusionOfLE h).isOpenEmbedding_orbitRelQuotientMap
    (by simpa using IsOpenEmbedding.inclusion h (hp.preimage continuous_subtypeVal))
    Function.surjective_id

/-- **Orbits of the part of an invariant set in an open invariant set.** For invariant subsets `Z`
and `U` of `X` with `U` open, the map `(Z ∩ U) / G → Z / G` of orbit spaces induced by the
inclusion is an open embedding. This is
`SubMulAction.isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE` for a set that is only open
relative to `Z`. -/
theorem _root_.SubMulAction.isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE_inf
    (Z : SubMulAction G X) {U : SubMulAction G X} (hU : IsOpen (U : Set X)) :
    IsOpenEmbedding (SubMulAction.inclusionOfLE (inf_le_left : Z ⊓ U ≤ Z)).orbitRelQuotientMap := by
  refine MulActionHom.isOpenEmbedding_orbitRelQuotientMap _ ?_ Function.surjective_id
  rw [SubMulAction.coe_inclusionOfLE]
  refine IsOpenEmbedding.inclusion inf_le_left ?_
  -- Inside `Z`, the points of `Z ∩ U` are those lying in the open set `U`.
  convert hU.preimage continuous_subtypeVal using 1
  ext x
  exact and_iff_right x.property

/-- The invariant subset generated by an open set is open. -/
theorem _root_.SubMulAction.isOpen_closure {s : Set X} (hs : IsOpen s) :
    IsOpen (SubMulAction.closure G s : Set X) := by
  rw [SubMulAction.coe_closure_eq_iUnion_smul]
  exact isOpen_iUnion fun g ↦ hs.smul g

variable {H : Subgroup G} (S : SubMulAction H X)

/-- The map from the orbit space of an open slice `S` for `H` to the orbit space of the union of
its translates is an open embedding: composed with the open embedding of the latter into `X / G`,
it is the open embedding `S / H → X / G`. -/
theorem _root_.SubMulAction.isOpenEmbedding_orbitRelQuotientMap_toClosure
    (hS_open : IsOpen (S : Set X)) (hS : ∀ (g : G) (y : X), y ∈ S → g • y ∈ S → g ∈ H) :
    IsOpenEmbedding S.toClosure.orbitRelQuotientMap := by
  refine IsOpenEmbedding.of_comp _
    ((SubMulAction.closure G (S : Set X)).inclusion.isOpenEmbedding_orbitRelQuotientMap
      (SubMulAction.isOpen_closure hS_open).isOpenEmbedding_subtypeVal Function.surjective_id) ?_
  rw [S.orbitRelQuotientMap_inclusion_comp_orbitRelQuotientMap_toClosure]
  exact S.isOpenEmbedding_orbitRelQuotientMap hS_open hS

/-- **Orbit spaces of open slices.** Let `S` be an open `H`-invariant subset of `X` such that every
element of `G` carrying a point of `S` into `S` lies in `H`. Then sending the `H`-orbit of a point
of `S` to its `G`-orbit in the union `⋃ g, g • S` of the translates of `S`, the `G`-invariant
subset generated by `S`, is a homeomorphism of orbit spaces `S / H ≃ₜ (⋃ g, g • S) / G`. -/
noncomputable def _root_.SubMulAction.orbitRelQuotientHomeomorphClosure
    (hS_open : IsOpen (S : Set X)) (hS : ∀ (g : G) (y : X), y ∈ S → g • y ∈ S → g ∈ H) :
    orbitRel.Quotient H S ≃ₜ orbitRel.Quotient G (SubMulAction.closure G (S : Set X)) :=
  (S.isOpenEmbedding_orbitRelQuotientMap_toClosure hS_open hS).isEmbedding.toHomeomorphOfSurjective
    S.orbitRelQuotientMap_toClosure_surjective

/-- The homeomorphism `S / H ≃ₜ (⋃ g, g • S) / G` is the map of orbit spaces induced by the
inclusion `SubMulAction.toClosure` of `S` into the union of its translates. -/
theorem _root_.SubMulAction.coe_orbitRelQuotientHomeomorphClosure (hS_open : IsOpen (S : Set X))
    (hS : ∀ (g : G) (y : X), y ∈ S → g • y ∈ S → g ∈ H) :
    ⇑(S.orbitRelQuotientHomeomorphClosure hS_open hS) = S.toClosure.orbitRelQuotientMap :=
  (rfl)

/-- The homeomorphism `S / H ≃ₜ (⋃ g, g • S) / G` sends the `H`-orbit of `s` to the `G`-orbit of
`s`. -/
@[simp]
theorem _root_.SubMulAction.orbitRelQuotientHomeomorphClosure_mk (hS_open : IsOpen (S : Set X))
    (hS : ∀ (g : G) (y : X), y ∈ S → g • y ∈ S → g ∈ H) (s : S) :
    S.orbitRelQuotientHomeomorphClosure hS_open hS (Quotient.mk _ s) =
      Quotient.mk _ ⟨s, SubMulAction.subset_closure s.property⟩ := by
  simp [SubMulAction.coe_orbitRelQuotientHomeomorphClosure]

/-- The inverse of the homeomorphism `S / H ≃ₜ (⋃ g, g • S) / G` sends the `G`-orbit of `t` to the
`H`-orbit of any translate `g • t` lying in `S`. -/
theorem _root_.SubMulAction.orbitRelQuotientHomeomorphClosure_symm_mk
    (hS_open : IsOpen (S : Set X)) (hS : ∀ (g : G) (y : X), y ∈ S → g • y ∈ S → g ∈ H)
    (t : SubMulAction.closure G (S : Set X)) {g : G} (hg : g • (t : X) ∈ S) :
    (S.orbitRelQuotientHomeomorphClosure hS_open hS).symm (Quotient.mk _ t) =
      Quotient.mk _ ⟨g • (t : X), hg⟩ := by
  rw [Homeomorph.symm_apply_eq, SubMulAction.orbitRelQuotientHomeomorphClosure_mk]
  exact Quotient.sound (orbitRel_apply.mpr ⟨g⁻¹, Subtype.ext (inv_smul_smul g (t : X))⟩)

end SliceSaturation

section Compact

open Set

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- **Compact fundamental domain.** If a compact set `K` meets every orbit, the orbit space is
compact: it is the image of `K` under the continuous orbit projection. -/
@[to_additive AddAction.compactSpace_orbitRelQuotient_of_isCompact /-- **Compact fundamental
domain.** If a compact set `K` meets every orbit of an additive action, the orbit space is compact:
it is the image of `K` under the continuous orbit projection. -/]
theorem MulAction.compactSpace_orbitRelQuotient_of_isCompact {K : Set X} (hK : IsCompact K)
    (hKG : ∀ x : X, ∃ g : G, g • x ∈ K) : CompactSpace (MulAction.orbitRel.Quotient G X) := by
  have himage : Quotient.mk (MulAction.orbitRel G X) '' K = univ := by
    refine eq_univ_of_forall fun q ↦ ?_
    induction q using Quotient.inductionOn with | h x =>
    obtain ⟨g, hg⟩ := hKG x
    exact ⟨g • x, hg, Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit x g))⟩
  exact isCompact_univ_iff.1 (himage ▸ hK.image continuous_quotient_mk')

/-- For an action by homeomorphisms of a weakly locally compact space, the orbit space is compact
exactly when some compact set meets every orbit. -/
@[to_additive AddAction.compactSpace_orbitRelQuotient_iff_exists_isCompact /-- For an additive
action by homeomorphisms of a weakly locally compact space, the orbit space is compact exactly when
some compact set meets every orbit. -/]
theorem MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact [ContinuousConstSMul G X]
    [WeaklyLocallyCompactSpace X] :
    CompactSpace (MulAction.orbitRel.Quotient G X) ↔
      ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, g • x ∈ K := by
  refine ⟨fun _ ↦ ?_, fun ⟨K, hK, hKG⟩ ↦ compactSpace_orbitRelQuotient_of_isCompact hK hKG⟩
  -- The orbit projection is open, so the compact orbit space is the image of a compact set.
  obtain ⟨K, hK, hsub⟩ := (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X)).isOpenMap
    |>.exists_isCompact_subset_image isCompact_univ Quotient.mk_surjective.range_eq.ge
  refine ⟨K, hK, fun x ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ := hsub (mem_univ (Quotient.mk (MulAction.orbitRel G X) x))
  obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hyx)
  exact ⟨g, hy⟩

open scoped Pointwise in
/-- For an action of a group on a topological space, a compact open set `U` that is stable under
the group is the inverse image of a unique compact open set of the orbit space. The action need not
be continuous. -/
@[to_additive IsOpen.existsUnique_isOpen_isCompact_preimage_addQuotientMk_addOrbitRel_eq /-- For an
action of an additive group on a topological space, a compact open set `U` that is stable under the
group is the inverse image of a unique compact open set of the orbit space. The action need not be
continuous. -/]
theorem _root_.IsOpen.existsUnique_isOpen_isCompact_preimage_quotientMk_orbitRel_eq
    {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U) (hU : ∀ g : G, g • U = U) :
    ∃! V : Set (Quotient (MulAction.orbitRel G X)), IsOpen V ∧ IsCompact V ∧
      Quotient.mk (MulAction.orbitRel G X) ⁻¹' V = U := by
  have hsat := isInvariantBlock_iff_preimage_image_quotientMk.1 fun g ↦ (hU g).subset
  exact ⟨_, ⟨isQuotientMap_quotient_mk'.isOpen_preimage.1 (hsat.symm ▸ hUo),
    hUc.image continuous_quotient_mk', hsat⟩, fun V ⟨_, _, hV⟩ ↦
      Quotient.mk_surjective.preimage_injective (hV.trans hsat.symm)⟩

end Compact

end TauCeti

namespace QuotientGroup

open Set

open scoped Pointwise

variable {G : Type*} [Group G] {Γ : Subgroup G}

/-- If the right `Γ`-translates of a compact set `K` cover `G`, then `G ⧸ Γ` is compact. This is
`TauCeti.MulAction.compactSpace_orbitRelQuotient_of_isCompact` for the right action of `Γ` on `G`,
whose orbit space is `G ⧸ Γ`; no continuity of the group operations is needed. -/
@[to_additive /-- If the `Γ`-translates of a compact set `K` cover `G`, then `G ⧸ Γ` is compact.
This is `TauCeti.AddAction.compactSpace_orbitRelQuotient_of_isCompact` for the action of `Γ` on
`G` by right addition, whose orbit space is `G ⧸ Γ`; no continuity of the group operations is
needed. -/]
theorem compactSpace_of_isCompact_mul_eq_univ [TopologicalSpace G] {K : Set G} (hK : IsCompact K)
    (hKΓ : K * (Γ : Set G) = univ) : CompactSpace (G ⧸ Γ) := by
  -- `G ⧸ Γ` is by definition the orbit space of the right action of `Γ`, that is of `Γ.op`.
  refine TauCeti.MulAction.compactSpace_orbitRelQuotient_of_isCompact (G := Γ.op) hK fun x ↦ ?_
  obtain ⟨k, hk, γ, hγ, rfl⟩ := hKΓ.ge (mem_univ x)
  refine ⟨⟨MulOpposite.op γ⁻¹, Subgroup.mem_op.2 (Γ.inv_mem hγ)⟩, ?_⟩
  rwa [Subgroup.mk_smul, op_smul_eq_mul, mul_inv_cancel_right]

/-- If the left `Γ`-translates of a compact set `K` cover `G` and inversion is continuous, then
`G ⧸ Γ` is compact. This is `QuotientGroup.compactSpace_of_isCompact_mul_eq_univ` for the compact
set `K⁻¹`. -/
@[to_additive /-- If the left `Γ`-translates of a compact set `K` cover `G` and negation is
continuous, then `G ⧸ Γ` is compact. This is
`QuotientAddGroup.compactSpace_of_isCompact_add_eq_univ` for the compact set `-K`. -/]
theorem compactSpace_of_isCompact_subgroup_mul_eq_univ [TopologicalSpace G] [ContinuousInv G]
    {K : Set G} (hK : IsCompact K) (hΓK : (Γ : Set G) * K = univ) : CompactSpace (G ⧸ Γ) :=
  compactSpace_of_isCompact_mul_eq_univ hK.inv <| by
    rw [← inv_univ, ← hΓK, mul_inv_rev, inv_coe_set]

/-- In a weakly locally compact group with separately continuous multiplication, `G ⧸ Γ` is
compact exactly when `K * Γ = G` for some compact set `K`. This is
`TauCeti.MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact` for the right action of `Γ`
on `G`, whose orbit space is `G ⧸ Γ`. -/
@[to_additive /-- In a weakly locally compact additive group with separately continuous addition,
`G ⧸ Γ` is compact exactly when `K + Γ = G` for some compact set `K`. This is
`TauCeti.AddAction.compactSpace_orbitRelQuotient_iff_exists_isCompact` for the action of `Γ` on `G`
by right addition, whose orbit space is `G ⧸ Γ`. -/]
theorem compactSpace_iff_exists_isCompact_mul_eq_univ [TopologicalSpace G]
    [SeparatelyContinuousMul G] [WeaklyLocallyCompactSpace G] :
    CompactSpace (G ⧸ Γ) ↔ ∃ K : Set G, IsCompact K ∧ K * (Γ : Set G) = univ := by
  -- `G ⧸ Γ` is by definition `MulAction.orbitRel.Quotient Γ.op G`, since `QuotientGroup.leftRel Γ`
  -- is by definition `MulAction.orbitRel Γ.op G`.
  refine (TauCeti.MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact (G := Γ.op)
    (X := G)).trans (exists_congr fun K ↦ and_congr_right fun _ ↦ ?_)
  -- A compact set meets every orbit of `Γ.op` exactly when it meets every left coset of `Γ`.
  rw [← image_mk_eq_univ_iff, eq_univ_iff_forall, mk_surjective.forall]
  refine forall_congr' fun x ↦ ⟨fun ⟨γ, hγ⟩ ↦ ⟨_, hγ, ?_⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  · rw [Subgroup.smul_def, MulOpposite.smul_eq_mul_unop]
    exact mk_mul_of_mem x (Subgroup.mem_op.1 γ.property)
  · refine ⟨⟨MulOpposite.op (x⁻¹ * y), Subgroup.mem_op.2 (QuotientGroup.eq.1 hyx.symm)⟩, ?_⟩
    rwa [Subgroup.mk_smul, op_smul_eq_mul, mul_inv_cancel_left]

/-- In a weakly locally compact group with separately continuous multiplication and continuous
inversion, `G ⧸ Γ` is compact exactly when `Γ * K = G` for some compact set `K`: the form of
`QuotientGroup.compactSpace_iff_exists_isCompact_mul_eq_univ` for the left action of `Γ`. -/
@[to_additive /-- In a weakly locally compact additive group with separately continuous addition and
continuous negation, `G ⧸ Γ` is compact exactly when `Γ + K = G` for some compact set `K`: the form
of `QuotientAddGroup.compactSpace_iff_exists_isCompact_add_eq_univ` for the left action of `Γ`. -/]
theorem compactSpace_iff_exists_isCompact_coe_mul_eq_univ [TopologicalSpace G]
    [SeparatelyContinuousMul G] [ContinuousInv G] [WeaklyLocallyCompactSpace G] :
    CompactSpace (G ⧸ Γ) ↔ ∃ K : Set G, IsCompact K ∧ (Γ : Set G) * K = univ := by
  rw [compactSpace_iff_exists_isCompact_mul_eq_univ]
  -- inversion exchanges `K * Γ` and `Γ * K⁻¹`
  have h (K : Set G) : (Γ : Set G) * K⁻¹ = univ ↔ K * (Γ : Set G) = univ := by
    rw [← inv_inj, mul_inv_rev, inv_inv, inv_coe_set, inv_univ]
  exact ⟨fun ⟨K, hK, hKΓ⟩ ↦ ⟨K⁻¹, hK.inv, (h K).mpr hKΓ⟩,
    fun ⟨K, hK, hΓK⟩ ↦ ⟨K⁻¹, hK.inv, (h K⁻¹).mp (by rwa [inv_inv])⟩⟩

/-- **Invariant functions along a subgroup `N` are determined on a compact set.** If
`(Γ ∩ N) \ N` is compact, there is a compact set `C ⊆ N` such that every left `Γ ∩ N`-invariant
function `f` takes on `N g` only the values that it takes on `C g`, for all `g`. -/
@[to_additive /-- **Invariant functions along a subgroup `N` are determined on a compact set.** If
`(Γ ∩ N) \ N` is compact, there is a compact set `C ⊆ N` such that every left `Γ ∩ N`-invariant
function `f` takes on `N + g` only the values that it takes on `C + g`, for all `g`. -/]
theorem _root_.Subgroup.exists_isCompact_forall_exists_apply_mul_eq.{w} [TopologicalSpace G]
    (Γ N : Subgroup G) [SeparatelyContinuousMul N] [ContinuousInv N] [WeaklyLocallyCompactSpace N]
    [CompactSpace (N ⧸ Γ.subgroupOf N)] :
    ∃ C ⊆ (N : Set G), IsCompact C ∧ ∀ {W : Type w} {f : G → W},
      (∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) → ∀ n ∈ N, ∀ g, ∃ k ∈ C, f (n * g) = f (k * g) := by
  obtain ⟨C, hC, hΓC⟩ := (compactSpace_iff_exists_isCompact_coe_mul_eq_univ
    (Γ := Γ.subgroupOf N)).mp inferInstance
  refine ⟨(↑) '' C, Subtype.coe_image_subset _ C, hC.image continuous_subtypeVal,
    fun {_ f} hinv n hn g ↦ ?_⟩
  obtain ⟨γ, hγ, k, hk, hγk⟩ := mem_mul.1 (hΓC.ge (mem_univ (⟨n, hn⟩ : N)))
  have hn' : (γ * k : G) = n := by rw [← Subgroup.coe_mul, hγk]
  refine ⟨k, mem_image_of_mem _ hk, ?_⟩
  rw [← hn', mul_assoc, hinv γ ⟨Subgroup.mem_subgroupOf.mp hγ, γ.property⟩]

end QuotientGroup

namespace TauCeti

section TypeTags

/-- Canonical homeomorphism identifying the orbit space of an additive action of `G` on `X` with
the orbit space of the corresponding multiplicative action of `Multiplicative G` on `X`. -/
def AddAction.orbitRelQuotientHomeomorphMultiplicative {G X : Type*} [AddGroup G] [AddAction G X]
    [TopologicalSpace X] :
    _root_.AddAction.orbitRel.Quotient G X ≃ₜ MulAction.orbitRel.Quotient (Multiplicative G) X :=
  Homeomorph.Quotient.congrRight fun _ _ ↦ by
    simp [_root_.AddAction.orbitRel_apply, MulAction.orbitRel_apply]

/-- `AddAction.orbitRelQuotientHomeomorphMultiplicative` preserves orbit representatives. -/
@[simp]
theorem AddAction.orbitRelQuotientHomeomorphMultiplicative_mk {G X : Type*} [AddGroup G]
    [AddAction G X] [TopologicalSpace X] (x : X) :
    AddAction.orbitRelQuotientHomeomorphMultiplicative
      (Quotient.mk (_root_.AddAction.orbitRel G X) x) =
      Quotient.mk (MulAction.orbitRel (Multiplicative G) X) x :=
  (rfl)

/-- The inverse of `AddAction.orbitRelQuotientHomeomorphMultiplicative` preserves orbit
representatives. -/
@[simp]
theorem AddAction.orbitRelQuotientHomeomorphMultiplicative_symm_mk {G X : Type*} [AddGroup G]
    [AddAction G X] [TopologicalSpace X] (x : X) :
    (AddAction.orbitRelQuotientHomeomorphMultiplicative (G := G) (X := X)).symm
      (Quotient.mk (MulAction.orbitRel (Multiplicative G) X) x) =
      Quotient.mk (_root_.AddAction.orbitRel G X) x :=
  (rfl)

/-- The underlying equivalence of `AddAction.orbitRelQuotientHomeomorphMultiplicative` is
`AddAction.orbitRelQuotientEquivMultiplicative`. -/
@[simp]
theorem AddAction.orbitRelQuotientHomeomorphMultiplicative_toEquiv {G X : Type*} [AddGroup G]
    [AddAction G X] [TopologicalSpace X] :
    (AddAction.orbitRelQuotientHomeomorphMultiplicative (G := G) (X := X)).toEquiv =
      AddAction.orbitRelQuotientEquivMultiplicative := by
  apply Equiv.ext
  intro q
  induction q using Quotient.inductionOn with
  | h x => simp

/-- Canonical homeomorphism identifying the orbit space of a multiplicative action of `G` on `X`
with the orbit space of the corresponding additive action of `Additive G` on `X`. -/
def MulAction.orbitRelQuotientHomeomorphAdditive {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] :
    MulAction.orbitRel.Quotient G X ≃ₜ _root_.AddAction.orbitRel.Quotient (Additive G) X :=
  Homeomorph.Quotient.congrRight fun _ _ ↦ by
    simp [MulAction.orbitRel_apply, _root_.AddAction.orbitRel_apply]

/-- `MulAction.orbitRelQuotientHomeomorphAdditive` preserves orbit representatives. -/
@[simp]
theorem MulAction.orbitRelQuotientHomeomorphAdditive_mk {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] (x : X) :
    MulAction.orbitRelQuotientHomeomorphAdditive (Quotient.mk (MulAction.orbitRel G X) x) =
      Quotient.mk (_root_.AddAction.orbitRel (Additive G) X) x :=
  (rfl)

/-- The inverse of `MulAction.orbitRelQuotientHomeomorphAdditive` preserves orbit
representatives. -/
@[simp]
theorem MulAction.orbitRelQuotientHomeomorphAdditive_symm_mk {G X : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] (x : X) :
    (MulAction.orbitRelQuotientHomeomorphAdditive (G := G) (X := X)).symm
      (Quotient.mk (_root_.AddAction.orbitRel (Additive G) X) x) =
      Quotient.mk (MulAction.orbitRel G X) x :=
  (rfl)

/-- The underlying equivalence of `MulAction.orbitRelQuotientHomeomorphAdditive` is
`MulAction.orbitRelQuotientEquivAdditive`. -/
@[simp]
theorem MulAction.orbitRelQuotientHomeomorphAdditive_toEquiv {G X : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] :
    (MulAction.orbitRelQuotientHomeomorphAdditive (G := G) (X := X)).toEquiv =
      MulAction.orbitRelQuotientEquivAdditive := by
  apply Equiv.ext
  intro q
  induction q using Quotient.inductionOn with
  | h x => simp

end TypeTags

section SMulHomeomorph

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
  {H K : Subgroup G}

/-- **Translation identifies the orbit spaces of conjugate subgroups.** For an action by
homeomorphisms and `K = gHg⁻¹`, translation by `g` descends to a homeomorphism `X ⧸ H ≃ₜ X ⧸ K`.
It is the equivalence `TauCeti.MulAction.orbitRelQuotientSMulEquiv`. -/
def MulAction.orbitRelQuotientSMulHomeomorph (g : G)
    (hHK : ConjAct.toConjAct g • H = K) :
    MulAction.orbitRel.Quotient H X ≃ₜ MulAction.orbitRel.Quotient K X :=
  Homeomorph.Quotient.congr (Homeomorph.smul g) fun x y ↦
    (MulAction.orbitRel_smul_smul_iff_of_conjAct_smul_eq hHK x y).symm

/-- The underlying equivalence of `orbitRelQuotientSMulHomeomorph` is
`orbitRelQuotientSMulEquiv`. -/
@[simp]
theorem MulAction.orbitRelQuotientSMulHomeomorph_toEquiv (g : G)
    (hHK : ConjAct.toConjAct g • H = K) :
    (MulAction.orbitRelQuotientSMulHomeomorph (X := X) g hHK).toEquiv =
      MulAction.orbitRelQuotientSMulEquiv g hHK :=
  Equiv.ext <| Quotient.mk''_surjective.forall.2 fun x ↦
    (Homeomorph.Quotient.congr_mk _ _ x).trans (MulAction.orbitRelQuotientSMulEquiv_mk g hHK x).symm

/-- As a map, `orbitRelQuotientSMulHomeomorph` is `orbitRelQuotientSMulEquiv`. -/
@[simp]
theorem MulAction.coe_orbitRelQuotientSMulHomeomorph (g : G)
    (hHK : ConjAct.toConjAct g • H = K) :
    ⇑(MulAction.orbitRelQuotientSMulHomeomorph (X := X) g hHK) =
      MulAction.orbitRelQuotientSMulEquiv g hHK :=
  congrArg DFunLike.coe (MulAction.orbitRelQuotientSMulHomeomorph_toEquiv g hHK)

/-- As a map, the inverse of `orbitRelQuotientSMulHomeomorph` is the inverse of
`orbitRelQuotientSMulEquiv`. -/
theorem MulAction.coe_orbitRelQuotientSMulHomeomorph_symm (g : G)
    (hHK : ConjAct.toConjAct g • H = K) :
    ⇑(MulAction.orbitRelQuotientSMulHomeomorph (X := X) g hHK).symm =
      (MulAction.orbitRelQuotientSMulEquiv g hHK).symm :=
  congrArg (fun e : _ ≃ _ ↦ ⇑e.symm) (MulAction.orbitRelQuotientSMulHomeomorph_toEquiv g hHK)

/-- `orbitRelQuotientSMulHomeomorph` sends the orbit of `x` to the orbit of `g • x`. -/
theorem MulAction.orbitRelQuotientSMulHomeomorph_mk (g : G) (hHK : ConjAct.toConjAct g • H = K)
    (x : X) :
    MulAction.orbitRelQuotientSMulHomeomorph g hHK
        (Quotient.mk'' x : MulAction.orbitRel.Quotient H X) =
      Quotient.mk'' (g • x) :=
  Homeomorph.Quotient.congr_mk _ _ x

/-- The inverse of `orbitRelQuotientSMulHomeomorph` sends the orbit of `x` to the orbit of
`g⁻¹ • x`. -/
theorem MulAction.orbitRelQuotientSMulHomeomorph_symm_mk (g : G)
    (hHK : ConjAct.toConjAct g • H = K) (x : X) :
    (MulAction.orbitRelQuotientSMulHomeomorph g hHK).symm
        (Quotient.mk'' x : MulAction.orbitRel.Quotient K X) =
      Quotient.mk'' (g⁻¹ • x) := by
  rw [MulAction.coe_orbitRelQuotientSMulHomeomorph_symm,
    MulAction.orbitRelQuotientSMulEquiv_symm_mk]

/-- Translation by `1` is the identity homeomorphism on the orbit space of a subgroup. -/
@[simp]
theorem MulAction.orbitRelQuotientSMulHomeomorph_one :
    MulAction.orbitRelQuotientSMulHomeomorph (X := X) (H := H) (1 : G)
      (by rw [map_one, one_smul]) = Homeomorph.refl _ :=
  Homeomorph.toEquiv_injective <|
    (MulAction.orbitRelQuotientSMulHomeomorph_toEquiv _ _).trans
      (MulAction.orbitRelQuotientSMulEquiv_one _)

/-- The inverse of the homeomorphism given by translation by `g` is translation by `g⁻¹`. -/
@[simp]
theorem MulAction.orbitRelQuotientSMulHomeomorph_symm (g : G)
    (hHK : ConjAct.toConjAct g • H = K) :
    (MulAction.orbitRelQuotientSMulHomeomorph (X := X) g hHK).symm =
      MulAction.orbitRelQuotientSMulHomeomorph g⁻¹ (by rw [← hHK, map_inv, inv_smul_smul]) :=
  DFunLike.coe_injective <| by
    rw [MulAction.coe_orbitRelQuotientSMulHomeomorph_symm,
      MulAction.orbitRelQuotientSMulEquiv_symm g hHK (by rw [← hHK, map_inv, inv_smul_smul]),
      MulAction.coe_orbitRelQuotientSMulHomeomorph]

/-- **Composition law.** Translating by `g` and then by `k` is translating by `k * g`, as
homeomorphisms between orbit spaces of the subgroups `H`, `gHg⁻¹` and `kgHg⁻¹k⁻¹`. -/
@[simp]
theorem MulAction.orbitRelQuotientSMulHomeomorph_trans (g k : G) {L : Subgroup G}
    (hHK : ConjAct.toConjAct g • H = K) (hKL : ConjAct.toConjAct k • K = L) :
    (MulAction.orbitRelQuotientSMulHomeomorph (X := X) g hHK).trans
        (MulAction.orbitRelQuotientSMulHomeomorph k hKL) =
      MulAction.orbitRelQuotientSMulHomeomorph (k * g) (by rw [map_mul, mul_smul, hHK, hKL]) :=
  Homeomorph.ext fun q ↦ by
    simp only [Homeomorph.trans_apply, MulAction.coe_orbitRelQuotientSMulHomeomorph,
      ← MulAction.orbitRelQuotientSMulEquiv_trans g k hHK hKL _, Equiv.trans_apply]

end SMulHomeomorph

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X]

/-- The orbit map descended to the stabilizer quotient is continuous when the orbit map is. -/
@[fun_prop]
theorem continuous_ofQuotientStabilizer (b : X) (hb : Continuous fun g : G => g • b) :
    Continuous (ofQuotientStabilizer G b) := by
  unfold ofQuotientStabilizer
  exact hb.quotient_liftOn' _

end TauCeti

namespace Topology.IsQuotientMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [Group G] [MulAction G E] {q : E → X}

/-- A quotient map whose fibres are the orbits identifies the orbit space with its target. -/
@[to_additive addOrbitRelQuotientHomeomorph
  /-- A quotient map whose fibres are the additive orbits identifies the additive orbit space
  with its target. -/]
noncomputable def orbitRelQuotientHomeomorph (hq : IsQuotientMap q)
    (h : ∀ e e', q e = q e' ↔ e ∈ MulAction.orbit G e') :
    MulAction.orbitRel.Quotient G E ≃ₜ X :=
  (Homeomorph.Quotient.congrRight
    (r' := Setoid.ker q)
    (fun e e' ↦ MulAction.orbitRel_apply.trans (h e e').symm)).trans
    (hq.homeomorph (f := ⟨q, hq.continuous⟩))

/-- The orbit quotient homeomorphism sends a representative to its image in the target. -/
@[to_additive (attr := simp) addOrbitRelQuotientHomeomorph_mk
  /-- The additive orbit quotient homeomorphism sends a representative to its image in the
  target. -/]
theorem orbitRelQuotientHomeomorph_mk (hq : IsQuotientMap q)
    (h : ∀ e e', q e = q e' ↔ e ∈ MulAction.orbit G e') (e : E) :
    hq.orbitRelQuotientHomeomorph h (Quotient.mk _ e) = q e := by
  simp only [orbitRelQuotientHomeomorph, Homeomorph.trans_apply,
    Homeomorph.Quotient.congrRight_mk, homeomorph_apply (f := ⟨q, hq.continuous⟩),
    ContinuousMap.coe_mk, Setoid.kerLift_mk]

/-- The inverse homeomorphism sends the image of a representative to its orbit. -/
@[to_additive (attr := simp) addOrbitRelQuotientHomeomorph_symm_apply
  /-- The inverse homeomorphism sends the image of a representative to its additive orbit. -/]
theorem orbitRelQuotientHomeomorph_symm_apply (hq : IsQuotientMap q)
    (h : ∀ e e', q e = q e' ↔ e ∈ MulAction.orbit G e') (e : E) :
    (hq.orbitRelQuotientHomeomorph h).symm (q e) = Quotient.mk _ e :=
  (hq.orbitRelQuotientHomeomorph h).symm_apply_eq.2
    (hq.orbitRelQuotientHomeomorph_mk h e).symm

/-- A quotient map whose fibres are the orbits of an action by homeomorphisms is open. -/
@[to_additive isOpenQuotientMap_of_fibers_eq_addOrbits
  /-- A quotient map whose fibres are the orbits of an additive action by homeomorphisms
  is open. -/]
theorem isOpenQuotientMap_of_fibers_eq_orbits [ContinuousConstSMul G E] (hq : IsQuotientMap q)
    (h : ∀ e e', q e = q e' ↔ e ∈ MulAction.orbit G e') : IsOpenQuotientMap q := by
  let e := hq.orbitRelQuotientHomeomorph h
  have he : q = e ∘ Quotient.mk _ :=
    funext fun x ↦ (hq.orbitRelQuotientHomeomorph_mk h x).symm
  rw [he]
  exact e.isOpenQuotientMap.comp MulAction.isOpenQuotientMap_quotientMk

end Topology.IsQuotientMap

namespace Topology.IsQuotientMap

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] {H : Subgroup G}
  {q : G → X}

/-- A quotient map `q : G → X` whose fibres are the left cosets of a subgroup `H` identifies
`G ⧸ H` with `X`. By definition `G ⧸ H` is `Quotient (QuotientGroup.leftRel H)`, and
`QuotientGroup.leftRel H` is `MulAction.orbitRel H.op G`, so `G ⧸ H` is the orbit space of the
right action of `H` and this is `Topology.IsQuotientMap.orbitRelQuotientHomeomorph`; the coset
`(a : G ⧸ H)` is `Quotient.mk _ a` by the same definitional equality. -/
noncomputable def quotientGroupHomeomorph (hq : IsQuotientMap q)
    (h : ∀ a b, q b = q a ↔ a⁻¹ * b ∈ H) : G ⧸ H ≃ₜ X :=
  hq.orbitRelQuotientHomeomorph fun _ _ ↦ eq_comm.trans ((h _ _).trans
    (QuotientGroup.leftRel_apply.symm.trans MulAction.orbitRel_apply))

/-- The group quotient homeomorphism sends the coset of `a` to `q a`. -/
@[simp]
theorem quotientGroupHomeomorph_mk (hq : IsQuotientMap q)
    (h : ∀ a b, q b = q a ↔ a⁻¹ * b ∈ H) (a : G) :
    hq.quotientGroupHomeomorph h (a : G ⧸ H) = q a :=
  hq.orbitRelQuotientHomeomorph_mk _ a

/-- The inverse of the group quotient homeomorphism sends `q a` to the coset of `a`. -/
@[simp]
theorem quotientGroupHomeomorph_symm_apply (hq : IsQuotientMap q)
    (h : ∀ a b, q b = q a ↔ a⁻¹ * b ∈ H) (a : G) :
    (hq.quotientGroupHomeomorph h).symm (q a) = (a : G ⧸ H) :=
  hq.orbitRelQuotientHomeomorph_symm_apply _ a

end Topology.IsQuotientMap

namespace MulAction.orbitRel.Quotient

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  (N : Subgroup G) [N.Normal]

omit [TopologicalSpace G] in
/-- **The residual action is by homeomorphisms.** If a group `G` acts on `X` by homeomorphisms, then
for a normal subgroup `N` so does the quotient group `G ⧸ N` on the orbit space `X ⧸ N`, by
`[g] • [x] = [g • x]`. No topology on `G` is involved. -/
@[to_additive /-- **The residual action is by homeomorphisms.** If an additive group `G` acts on `X`
by homeomorphisms, then for a normal subgroup `N` so does the quotient group `G ⧸ N` on the orbit
space `X ⧸ N`, by `[g] +ᵥ [x] = [g +ᵥ x]`. No topology on `G` is involved. -/]
instance continuousConstSMul_quotientGroup [ContinuousConstSMul G X] :
    ContinuousConstSMul (G ⧸ N) (orbitRel.Quotient N X) where
  continuous_const_smul γ := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    exact isQuotientMap_quot_mk.continuous_iff.2 <|
      (continuous_quot_mk.comp (continuous_const_smul g)).congr fun x ↦ (mk_smul_mk N g x).symm

/-- **The residual action is continuous.** If a group `G` with separately continuous
multiplication acts continuously on `X`, then for a normal subgroup `N` the quotient group `G ⧸ N`
acts continuously on the orbit space `X ⧸ N` by `[g] • [x] = [g • x]`. -/
@[to_additive /-- **The residual action is continuous.** If an additive group `G` with separately
continuous addition acts continuously on `X`, then for a normal subgroup `N` the quotient group
`G ⧸ N` acts continuously on the orbit space `X ⧸ N` by `[g] +ᵥ [x] = [g +ᵥ x]`. -/]
instance continuousSMul_quotientGroup [SeparatelyContinuousMul G] [ContinuousSMul G X] :
    ContinuousSMul (G ⧸ N) (orbitRel.Quotient N X) where
  continuous_smul := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap
      MulAction.isOpenQuotientMap_quotientMk).continuous_comp_iff]
    -- On representatives the residual action is the action of `G` followed by the projection.
    have hcomp : (fun p : (G ⧸ N) × orbitRel.Quotient N X ↦ p.1 • p.2) ∘
        Prod.map QuotientGroup.mk (Quotient.mk _) = Quotient.mk _ ∘ fun p : G × X ↦ p.1 • p.2 :=
      funext fun p ↦ mk_smul_mk N p.1 p.2
    rw [hcomp]
    exact continuous_quot_mk.comp continuous_smul

/-- A continuous action on `Z` that commutes with an action of `K` by homeomorphisms descends to a
continuous action on the space of `K`-orbits. -/
@[to_additive /-- A continuous additive action on `Z` that commutes with an additive action of `K`
by homeomorphisms descends to a continuous additive action on the space of `K`-orbits. -/]
instance instContinuousSMulOfSMulCommClass {L K Z : Type*} [Group K] [TopologicalSpace Z]
    [MulAction K Z] [ContinuousConstSMul K Z] [TopologicalSpace L] [SMul L Z] [SMulCommClass L K Z]
    [ContinuousSMul L Z] : ContinuousSMul L (orbitRel.Quotient K Z) where
  continuous_smul := by
    rw [← (IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_quotientMk (Γ := K) (T := Z))).continuous_comp_iff, smul_comp_prodMap_mk]
    exact continuous_quot_mk.comp continuous_smul

end MulAction.orbitRel.Quotient

namespace Subgroup

variable {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M]

variable (M) in
/-- The projection `M ⧸ K → M ⧸ G`, `[x] ↦ [x]`, of orbit spaces for a subgroup `K` of `G`, as a
continuous map: the map `MulActionHom.orbitRelQuotientMap` induced by the identity of `M`, which is
the quotient map `Setoid.map_of_le` of the inequality of orbit relations
(`Setoid.map_of_le_orbitRel_subgroup_le`). As a continuous map it is the base map along which
bundles over `M ⧸ G` pull back to `M ⧸ K`. -/
def orbitRelQuotientContinuousMap (K : Subgroup G) :
    C(MulAction.orbitRel.Quotient K M, MulAction.orbitRel.Quotient G M) :=
  ⟨MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M) ⟨id, fun _ _ ↦ rfl⟩,
    Setoid.map_of_le_orbitRel_subgroup_le (X := M) K ▸ continuous_map_of_le _⟩

/-- The projection `M ⧸ K → M ⧸ G` sends the `K`-orbit of `x` to its `G`-orbit. -/
@[simp]
theorem orbitRelQuotientContinuousMap_mk (K : Subgroup G) (x : M) :
    K.orbitRelQuotientContinuousMap M (Quotient.mk _ x) = Quotient.mk _ x :=
  MulActionHom.orbitRelQuotientMap_mk _ x

/-- As a function, the continuous projection `M ⧸ K → M ⧸ G` is the map of orbit spaces induced
by the identity of `M`. -/
theorem coe_orbitRelQuotientContinuousMap (K : Subgroup G) :
    ⇑(K.orbitRelQuotientContinuousMap M) =
      MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M) ⟨id, fun _ _ ↦ rfl⟩ :=
  (rfl)

variable {K : Type*} [Group K] [MulAction K M]

/-- **A subgroup and its image have the same orbit space.** If `f : G →* K` is compatible with
actions of `G` and `K` on `M`, in that `f g • x = g • x`, then a subgroup `Γ` of `G` and its image
`Γ'` under `f` have the same orbits, so the identity of `M` descends to a homeomorphism
`M ⧸ Γ ≃ₜ M ⧸ Γ'` of orbit spaces. The equation `Γ.map f = Γ'` is taken as a hypothesis so that `Γ'`
may be any expression for the image. For `Γ ≤ SL(2, ℤ)` acting on the upper half-plane through
`PSL(2, ℝ)`, this identifies the orbit space of `Γ` with that of its image in `PSL(2, ℝ)`. -/
def orbitRelQuotientHomeomorphMap (Γ : Subgroup G) {Γ' : Subgroup K} {f : G →* K}
    (hf : ∀ (g : G) (x : M), f g • x = g • x) (hΓ : Γ.map f = Γ') :
    MulAction.orbitRel.Quotient Γ M ≃ₜ MulAction.orbitRel.Quotient Γ' M :=
  Homeomorph.Quotient.congrRight fun x y ↦ by
    subst hΓ
    rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨⟨f g, mem_map_of_mem f g.property⟩, by simpa only [smul_def, hf] using hg⟩
    · rintro ⟨⟨_, g, hg, rfl⟩, hk⟩
      exact ⟨⟨g, hg⟩, by simpa only [smul_def, hf] using hk⟩

/-- `Subgroup.orbitRelQuotientHomeomorphMap` sends the `Γ`-orbit of `x` to its orbit under the image
of `Γ`. -/
@[simp]
theorem orbitRelQuotientHomeomorphMap_mk (Γ : Subgroup G) {Γ' : Subgroup K} {f : G →* K}
    (hf : ∀ (g : G) (x : M), f g • x = g • x) (hΓ : Γ.map f = Γ') (x : M) :
    Γ.orbitRelQuotientHomeomorphMap hf hΓ (Quotient.mk _ x) = Quotient.mk _ x :=
  Homeomorph.Quotient.congrRight_mk _ x

/-- The inverse of `Subgroup.orbitRelQuotientHomeomorphMap` sends the orbit of `x` under the image
of `Γ` to its `Γ`-orbit. -/
@[simp]
theorem orbitRelQuotientHomeomorphMap_symm_mk (Γ : Subgroup G) {Γ' : Subgroup K} {f : G →* K}
    (hf : ∀ (g : G) (x : M), f g • x = g • x) (hΓ : Γ.map f = Γ') (x : M) :
    (Γ.orbitRelQuotientHomeomorphMap hf hΓ).symm (Quotient.mk _ x) = Quotient.mk _ x :=
  (Γ.orbitRelQuotientHomeomorphMap hf hΓ).symm_apply_eq.2
    (Γ.orbitRelQuotientHomeomorphMap_mk hf hΓ x).symm

/-- **Orbit spaces in stages, topologically.** For a normal subgroup `N` of `G`, the orbit space of
the residual action of `G ⧸ N` on `M ⧸ N` is homeomorphic to `M ⧸ G`. The underlying bijection is
`Subgroup.orbitRelQuotientEquiv`. -/
@[to_additive /-- **Orbit spaces in stages, topologically.** For a normal additive subgroup `N` of
`G`, the orbit space of the residual action of `G ⧸ N` on `M ⧸ N` is homeomorphic to `M ⧸ G`. The
underlying bijection is `AddSubgroup.orbitRelQuotientEquiv`. -/]
def orbitRelQuotientHomeomorph (N : Subgroup G) [N.Normal] :
    MulAction.orbitRel.Quotient (G ⧸ N) (MulAction.orbitRel.Quotient N M) ≃ₜ
      MulAction.orbitRel.Quotient G M where
  toEquiv := N.orbitRelQuotientEquiv
  continuous_toFun :=
    (isQuotientMap_quotient_mk'.comp isQuotientMap_quotient_mk').continuous_iff.2 <|
      continuous_quotient_mk'.congr fun x ↦ (N.orbitRelQuotientEquiv_mk x).symm
  continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.2 <|
    (continuous_quotient_mk'.comp continuous_quotient_mk').congr
      fun x ↦ (N.orbitRelQuotientEquiv_symm_mk x).symm

/-- The underlying equivalence of `Subgroup.orbitRelQuotientHomeomorph` is
`Subgroup.orbitRelQuotientEquiv`. -/
@[to_additive (attr := simp) /-- The underlying equivalence of
`AddSubgroup.orbitRelQuotientHomeomorph` is `AddSubgroup.orbitRelQuotientEquiv`. -/]
theorem orbitRelQuotientHomeomorph_toEquiv (N : Subgroup G) [N.Normal] :
    (N.orbitRelQuotientHomeomorph (M := M)).toEquiv = N.orbitRelQuotientEquiv :=
  (rfl)

/-- `Subgroup.orbitRelQuotientHomeomorph` sends the class of the `N`-orbit of `x` to the `G`-orbit
of `x`. -/
@[to_additive (attr := simp) /-- `AddSubgroup.orbitRelQuotientHomeomorph` sends the class of the
`N`-orbit of `x` to the `G`-orbit of `x`. -/]
theorem orbitRelQuotientHomeomorph_mk (N : Subgroup G) [N.Normal] (x : M) :
    N.orbitRelQuotientHomeomorph
        (Quotient.mk'' (Quotient.mk'' x : MulAction.orbitRel.Quotient N M)) =
      (Quotient.mk'' x : MulAction.orbitRel.Quotient G M) :=
  N.orbitRelQuotientEquiv_mk x

/-- The inverse of `Subgroup.orbitRelQuotientHomeomorph` sends the `G`-orbit of `x` to the class of
its `N`-orbit. -/
@[to_additive (attr := simp) /-- The inverse of `AddSubgroup.orbitRelQuotientHomeomorph` sends the
`G`-orbit of `x` to the class of its `N`-orbit. -/]
theorem orbitRelQuotientHomeomorph_symm_mk (N : Subgroup G) [N.Normal] (x : M) :
    N.orbitRelQuotientHomeomorph.symm (Quotient.mk'' x : MulAction.orbitRel.Quotient G M) =
      Quotient.mk'' (Quotient.mk'' x : MulAction.orbitRel.Quotient N M) :=
  N.orbitRelQuotientEquiv_symm_mk x

end Subgroup

namespace TauCeti

section SubgroupOf

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {H K : Subgroup G}

/-- For subgroups `H ≤ K` of `G`, the orbit space of `H.subgroupOf K`, a subgroup of `K`, is
homeomorphic to that of `H`. This is the case of the inclusion `K → G` of
`Subgroup.orbitRelQuotientHomeomorphMap`. The underlying equivalence is
`TauCeti.MulAction.orbitRelQuotientSubgroupOfEquiv`. -/
def MulAction.orbitRelQuotientSubgroupOfHomeomorph (hHK : H ≤ K) :
    MulAction.orbitRel.Quotient (H.subgroupOf K) X ≃ₜ MulAction.orbitRel.Quotient H X :=
  (H.subgroupOf K).orbitRelQuotientHomeomorphMap (f := K.subtype) (fun _ _ ↦ rfl)
    (Subgroup.map_subgroupOf_eq_of_le hHK)

/-- The underlying equivalence of `orbitRelQuotientSubgroupOfHomeomorph` is
`orbitRelQuotientSubgroupOfEquiv`. -/
@[simp]
theorem MulAction.orbitRelQuotientSubgroupOfHomeomorph_toEquiv (hHK : H ≤ K) :
    (MulAction.orbitRelQuotientSubgroupOfHomeomorph (X := X) hHK).toEquiv =
      MulAction.orbitRelQuotientSubgroupOfEquiv hHK :=
  Equiv.ext <| Quotient.mk''_surjective.forall.2 fun x ↦
    (Subgroup.orbitRelQuotientHomeomorphMap_mk _ _ _ x).trans
      (MulAction.orbitRelQuotientSubgroupOfEquiv_mk hHK x).symm

/-- As a map, `orbitRelQuotientSubgroupOfHomeomorph` is `orbitRelQuotientSubgroupOfEquiv`. -/
@[simp]
theorem MulAction.coe_orbitRelQuotientSubgroupOfHomeomorph (hHK : H ≤ K) :
    ⇑(MulAction.orbitRelQuotientSubgroupOfHomeomorph (X := X) hHK) =
      MulAction.orbitRelQuotientSubgroupOfEquiv hHK :=
  congrArg DFunLike.coe (MulAction.orbitRelQuotientSubgroupOfHomeomorph_toEquiv hHK)

/-- As a map, the inverse of `orbitRelQuotientSubgroupOfHomeomorph` is the inverse of
`orbitRelQuotientSubgroupOfEquiv`. -/
@[simp]
theorem MulAction.coe_orbitRelQuotientSubgroupOfHomeomorph_symm (hHK : H ≤ K) :
    ⇑(MulAction.orbitRelQuotientSubgroupOfHomeomorph (X := X) hHK).symm =
      (MulAction.orbitRelQuotientSubgroupOfEquiv hHK).symm :=
  congrArg (fun e : _ ≃ _ ↦ ⇑e.symm) (MulAction.orbitRelQuotientSubgroupOfHomeomorph_toEquiv hHK)

/-- `orbitRelQuotientSubgroupOfHomeomorph` preserves orbit representatives. -/
theorem MulAction.orbitRelQuotientSubgroupOfHomeomorph_mk (hHK : H ≤ K) (x : X) :
    MulAction.orbitRelQuotientSubgroupOfHomeomorph hHK
        (Quotient.mk'' x : MulAction.orbitRel.Quotient (H.subgroupOf K) X) =
      Quotient.mk'' x :=
  Subgroup.orbitRelQuotientHomeomorphMap_mk _ _ _ x

/-- The inverse of `orbitRelQuotientSubgroupOfHomeomorph` preserves orbit representatives. -/
theorem MulAction.orbitRelQuotientSubgroupOfHomeomorph_symm_mk (hHK : H ≤ K) (x : X) :
    (MulAction.orbitRelQuotientSubgroupOfHomeomorph hHK).symm
        (Quotient.mk'' x : MulAction.orbitRel.Quotient H X) =
      Quotient.mk'' x :=
  Subgroup.orbitRelQuotientHomeomorphMap_symm_mk _ _ _ x

end SubgroupOf

end TauCeti
