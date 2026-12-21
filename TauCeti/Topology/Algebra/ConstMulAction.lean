/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Submonoid.MulAction
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

import Mathlib.Topology.Connected.Clopen
import TauCeti.Topology.Compactness.Compact

/-!
# Transfer instances for restricted and properly discontinuous actions

This file records generic instances for actions on a topological space that typeclass search
cannot otherwise reach, and continuity of maps equal to fixed-element scalar actions.
A trivial action, fixing every point, is jointly continuous for any topologies.
A continuous monoid action on a Hausdorff space has closed fixed sets, both of single elements and
of the whole monoid, and a group action with continuous orbit maps on a `T₁` space has closed
point stabilisers. An action of a compact space with continuous orbit maps has compact orbits.
If every orbit of a group action is open, then every orbit is also closed, and if a set meets only
finitely many orbits, all closed in that set, then every orbit is open and closed in that set.
Scaling by an element of a group, or by a nonzero element of a group with zero, commutes with
taking the frontier.
A submonoid, and hence a subgroup, inherits `ContinuousConstSMul` from
an ambient scalar action, and the `ℕ`-action `IterateMulAct f` of a continuous map is by
continuous maps; and a properly discontinuous action has `Finite` point stabilisers.
It also records that a properly discontinuous scalar family on a nonempty σ-compact space is
countable, and that the translates of a compact set under it form a locally finite family.
Conversely, for a scalar action of a `T₁` topological space `G` with continuous orbit maps, local
finiteness of the translates of any nonempty set forces the topology on `G` to be discrete.
Likewise, a nonempty open set disjoint from all of its nontrivial translates forces the acting
group, with any topology for which the orbit maps are continuous, to be discrete, and on any open
set where it is injective (in particular one disjoint from its nontrivial translates), the orbit
projection is an open embedding and an open partial homeomorphism onto its image.

## Main results

* `TauCeti.continuousSMul_of_forall_smul_eq_self`: a trivial action is jointly continuous.
* `TauCeti.continuousConstSMul_of_smul_apply`: an action on functions `I → S` given by
  `(g • ω) i = ω (φ g i)` is by continuous maps for the product topology.
* `Submonoid.continuousConstSMul` and `Subgroup.continuousConstSMul`: continuity
  in the point is inherited by a submonoid, hence by a subgroup.
* `IterateMulAct.continuousConstSMul`: the iterates of a continuous map act by continuous maps.
* `Continuous.properlyDiscontinuousSMul`: proper discontinuity pulls back along a continuous
  equivariant map; in particular (`SMulMemClass.properlyDiscontinuousSMul`) it is inherited by
  every invariant subset.
* `Function.Injective.properlyDiscontinuousSMul`: proper discontinuity pulls back along an
  injective map of acting types that is compatible with the actions.
* `MulActionHom.properlyDiscontinuousSMul`: both at once, proper discontinuity pulls back along a
  continuous map equivariant along an injective map of acting types.
* `Function.Surjective.properlyDiscontinuousSMul`: proper discontinuity pushes forward along a
  surjective map of acting types that is compatible with the actions.
* `TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq`: a conjugate `g H g⁻¹` of a
  properly discontinuous subgroup `H` acts properly discontinuously.
* `TauCeti.isOpen_setOf_forall_smul_mem`: under a continuous action of a compact space, the
  points whose whole orbit lies in an open set form an open set.
* `TopologicalSpace.Opens.invariantCore`: the largest invariant open subset of an open set, under
  a continuous action of a compact monoid, together with the restricted continuous action on it.
* `TauCeti.exists_isOpen_forall_smul_mem_subset`: under a continuous action of a compact monoid,
  every neighbourhood of a fixed point contains an invariant open neighbourhood.
* `TauCeti.isCompact_orbit`: every orbit of a compact space with continuous orbit map is compact.
* `TauCeti.isClosed_orbit_of_isLocallyClosed_of_forall_mem_closure`: a locally closed orbit is
  closed if its point lies in the closure of the orbit of each point of its closure.
* `TauCeti.isClosed_stabilizer`: the stabilizer of a point with continuous orbit map in a `T₁`
  space is closed.
* `TauCeti.isClosed_orbit_of_forall_isOpen_orbit`: if every orbit of a group action is open,
  then every orbit is closed.
* `TauCeti.isClopen_preimage_val_orbit_of_finite`: if a set meets finitely many orbits, all
  closed in that set, then every orbit is open and closed in the set.
* `TauCeti.frontier_smul` and `TauCeti.frontier_smul₀`: `frontier (c • s) = c • frontier s` for
  group elements and nonzero elements of a group with zero.
* `TauCeti.specializes_iff_orbit_subset_closure_orbit`: in the orbit space of a group acting by
  homeomorphisms, `q ⤳ q'` exactly when the orbit `q'` lies in the closure of the orbit `q`, with
  the additive form `TauCeti.specializes_iff_addOrbit_subset_closure_addOrbit`.
* `TauCeti.finite_stabilizer_of_properlyDiscontinuousSMul`: a properly discontinuous action has
  finite point stabilisers, as an instance rather than as `Set.Finite` of the carrier.
* `TauCeti.countable_of_properlyDiscontinuousSMul`: a properly discontinuous scalar family on a
  nonempty σ-compact space is countable.
* `TauCeti.locallyFinite_smul_of_isCompact`: under a properly discontinuous action on a weakly
  locally compact space, the translates of a compact set form a locally finite family.
* `TauCeti.discreteTopology_of_locallyFinite_smul`: if the translates of a nonempty set under an
  action with continuous orbit maps are locally finite, then the acting group is discrete.
* `TauCeti.isClosed_iUnion_smul_of_isCompact`: the union of the translates of a closed compact set
  under such an action of a group is closed.
* `TauCeti.isOpenEmbedding_quotientMk_domRestrict` and
  `TauCeti.isOpenEmbedding_quotientMk_domRestrict_of_disjoint_smul`: the orbit projection is an
  open embedding on an open set on which it is injective (in particular one disjoint from its
  nontrivial translates).
* `TauCeti.quotientMkOn`: the orbit projection restricted to an open set on which it is
  injective, as an open partial homeomorphism onto its image.
* `TauCeti.discreteTopology_of_disjoint_smul`: the existence of a nonempty such open set makes the
  acting group discrete.
-/

public section

namespace TauCeti

open Topology
open scoped Pointwise

/-- A map equal to the action of a fixed scalar is continuous. -/
theorem continuous_of_eq_smul {G M : Type*} [TopologicalSpace M] [SMul G M]
    [ContinuousConstSMul G M] (g : G) {f : M → M} (hf : ∀ m : M, f m = g • m) :
    Continuous f :=
  (continuous_const_smul g).congr fun m => (hf m).symm

/-- A trivial action, with `g • m = m` for all `g` and `m`, is jointly continuous for any
topologies on the scalars and on the space acted on. -/
theorem continuousSMul_of_forall_smul_eq_self {G M : Type*} [TopologicalSpace G]
    [TopologicalSpace M] [SMul G M] (h : ∀ (g : G) (m : M), g • m = m) : ContinuousSMul G M :=
  ⟨continuous_snd.congr fun p ↦ (h p.1 p.2).symm⟩

/-- An action on functions `I → S` given by `(g • ω) i = ω (φ g i)`, such as Mathlib's
`arrowAction` (with `φ g i = g⁻¹ • i`), is by continuous maps for the product topology. -/
@[to_additive
/-- An additive action on functions `I → S` given by `(g +ᵥ ω) i = ω (φ g i)` is by continuous
maps for the product topology. -/]
theorem continuousConstSMul_of_smul_apply {Γ I S : Type*} [TopologicalSpace S] [SMul Γ (I → S)]
    {φ : Γ → I → I} (hσ : ∀ (g : Γ) (ω : I → S) i, (g • ω) i = ω (φ g i)) :
    ContinuousConstSMul Γ (I → S) :=
  ⟨fun g ↦ continuous_pi fun i ↦ (continuous_apply (φ g i)).congr fun ω ↦ (hσ g ω i).symm⟩

/-- The fixed set of an element acting continuously on a Hausdorff space is closed. -/
theorem isClosed_fixedBy {M X : Type*} [Monoid M] [MulAction M X] [TopologicalSpace X]
    [T2Space X] [ContinuousConstSMul M X] (g : M) : IsClosed (MulAction.fixedBy X g) :=
  isClosed_eq (continuous_const_smul g) continuous_id

/-- The common fixed set of a monoid acting continuously on a Hausdorff space is closed. -/
theorem isClosed_fixedPoints_of_continuousConstSMul {M X : Type*} [Monoid M]
    [MulAction M X] [TopologicalSpace X] [T2Space X] [ContinuousConstSMul M X] :
    IsClosed (MulAction.fixedPoints M X) := by
  rw [MulAction.fixed_eq_iInter_fixedBy]
  exact isClosed_iInter isClosed_fixedBy

/-- The stabilizer of a point is closed when its orbit map `g ↦ g • x` is continuous and points
are closed: it is the preimage of `{x}` under the orbit map. -/
theorem isClosed_stabilizer {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]
    [TopologicalSpace X] [T1Space X] {x : X} (hx : Continuous fun g : G ↦ g • x) :
    IsClosed (MulAction.stabilizer G x : Set G) :=
  isClosed_singleton.preimage hx

/-- Under a jointly continuous action of a compact space, the points whose whole orbit lies in an
open set `s` form an open set. For a group action, this set is the largest invariant subset of
`s`. -/
theorem isOpen_setOf_forall_smul_mem {G X : Type*} [SMul G X] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [ContinuousSMul G X] {s : Set X} (hs : IsOpen s) :
    IsOpen {x : X | ∀ g : G, g • x ∈ s} :=
  isOpen_forall_prodMk_mem (ι := id) continuous_id
    (hs.preimage (continuous_snd.smul continuous_fst))

/-- Every orbit of a compact space is compact if the orbit map is continuous: it is the image of
the compact space under the orbit map. -/
@[to_additive isCompact_addOrbit
/-- Every additive orbit of a compact space is compact if the orbit map is continuous. -/]
theorem isCompact_orbit {G X : Type*} [SMul G X] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace X] {x : X} (hx : Continuous fun g : G ↦ g • x) :
    IsCompact (MulAction.orbit G x) :=
  isCompact_range hx

/-- An orbit of a σ-compact space is σ-compact if the orbit map is continuous. -/
@[to_additive isSigmaCompact_addOrbit
/-- An additive orbit of a σ-compact space is σ-compact if the orbit map is continuous. -/]
theorem isSigmaCompact_orbit {G X : Type*} [SMul G X] [TopologicalSpace G] [SigmaCompactSpace G]
    [TopologicalSpace X] {x : X} (hx : Continuous fun g : G ↦ g • x) :
    IsSigmaCompact (MulAction.orbit G x) :=
  isSigmaCompact_range hx

/-- If every orbit of a group action is open, then every orbit is also closed: its complement is
the union of the other orbits. -/
@[to_additive isClosed_addOrbit_of_forall_isOpen_addOrbit]
theorem isClosed_orbit_of_forall_isOpen_orbit {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] (h : ∀ x : X, IsOpen (MulAction.orbit G x)) (x : X) :
    IsClosed (MulAction.orbit G x) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz ↦ ?_)
  refine Filter.mem_of_superset ((h z).mem_nhds (MulAction.mem_orbit_self z)) fun w hw hwx ↦ hz ?_
  rw [← (MulAction.orbit_eq_iff.2 hw).symm.trans (MulAction.orbit_eq_iff.2 hwx)]
  exact MulAction.mem_orbit_self z

/-- If every orbit of a group action on a preconnected space is open, there is only one orbit. -/
@[to_additive addOrbit_eq_univ_of_forall_isOpen_addOrbit]
theorem orbit_eq_univ_of_forall_isOpen_orbit {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [PreconnectedSpace X] (h : ∀ x : X, IsOpen (MulAction.orbit G x))
    (x : X) : MulAction.orbit G x = Set.univ :=
  IsClopen.eq_univ ⟨isClosed_orbit_of_forall_isOpen_orbit h x, h x⟩
    (MulAction.nonempty_orbit x)

/-- A locally closed orbit of a group is closed if the closure of the orbit through each point of
its closure contains the starting point. -/
theorem isClosed_orbit_of_isLocallyClosed_of_forall_mem_closure {G X : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X] {x : X}
    (hx : IsLocallyClosed (MulAction.orbit G x))
    (h : ∀ y ∈ closure (MulAction.orbit G x), x ∈ closure (MulAction.orbit G y)) :
    IsClosed (MulAction.orbit G x) := by
  have hB : IsClosed (closure (MulAction.orbit G x) \ MulAction.orbit G x) := by
    simpa only [coborder, isOpen_compl_iff] using hx.isOpen_coborder
  refine isClosed_of_closure_subset fun y hy ↦ by_contra fun hyx ↦ ?_
  -- The orbit of `y` lies in the closed set `closure (G • x) \ G • x`, and so does `x`.
  have hsub : MulAction.orbit G y ⊆ closure (MulAction.orbit G x) \ MulAction.orbit G x := by
    rintro _ ⟨g, rfl⟩
    refine ⟨smul_closure_orbit_subset g x (Set.smul_mem_smul_set hy), fun hg ↦ hyx ?_⟩
    simpa only [inv_smul_smul] using MulAction.mem_orbit_of_mem_orbit g⁻¹ hg
  exact (closure_minimal hsub hB (h y hy)).2 (MulAction.mem_orbit_self x)

/-- If a set `s` meets only finitely many orbits of a group action, and the orbits of its points
are closed in `s`, then every orbit is open and closed in `s`: inside `s`, its complement is the
union of the finitely many other orbits meeting `s`, and it is empty or the orbit of a point of
`s`. -/
@[to_additive isClopen_preimage_val_addOrbit_of_finite
/-- If a set `s` meets only finitely many orbits of an additive group action, and the orbits of
its points are closed in `s`, then every orbit is open and closed in `s`. -/]
theorem isClopen_preimage_val_orbit_of_finite {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] {s : Set X} (hfin : (MulAction.orbit G '' s).Finite)
    (hclosed : ∀ y ∈ s, IsClosed ((↑) ⁻¹' MulAction.orbit G y : Set s)) (x : X) :
    IsClopen ((↑) ⁻¹' MulAction.orbit G x : Set s) := by
  refine ⟨?_, ?_⟩
  · -- The orbit of `x` misses `s`, or it is the orbit of a point of `s`.
    by_cases h : ∃ y : s, (y : X) ∈ MulAction.orbit G x
    · obtain ⟨y, hy⟩ := h
      rw [← MulAction.orbit_eq_iff.2 hy]
      exact hclosed y y.property
    · convert isClosed_empty
      exact Set.eq_empty_of_forall_notMem fun y hy ↦ h ⟨y, hy⟩
  have hD : IsClosed (⋃ O ∈ MulAction.orbit G '' s \ {MulAction.orbit G x},
      ((↑) ⁻¹' O : Set s)) :=
    hfin.sdiff.isClosed_biUnion fun _ hO ↦ by
      obtain ⟨q, hq, rfl⟩ := hO.1
      exact hclosed q hq
  convert hD.isOpen_compl using 1
  ext ⟨y, hy⟩
  refine ⟨fun hyx hyD ↦ ?_, fun hyD ↦ by_contra fun hyx ↦ hyD ?_⟩
  · -- A point of the orbit of `x` lies in no other orbit.
    obtain ⟨_, ⟨⟨q, -, rfl⟩, hne⟩, hyq⟩ := Set.mem_iUnion₂.mp hyD
    exact hne (by rw [Set.mem_singleton_iff, ← MulAction.orbit_eq_iff.mpr hyq,
      MulAction.orbit_eq_iff.mpr hyx])
  · -- Otherwise the orbit of `y` would be another orbit containing `y`.
    exact Set.mem_biUnion ⟨Set.mem_image_of_mem _ hy, fun h' ↦
      hyx (Set.mem_singleton_iff.mp h' ▸ MulAction.mem_orbit_self y)⟩ (MulAction.mem_orbit_self y)

/-- Scaling by an element of a group commutes with taking the frontier, as Mathlib's
`interior_smul` and `closure_smul` do for interior and closure. -/
@[to_additive
/-- Translating by an element of an additive group commutes with taking the frontier, as Mathlib's
`interior_vadd` and `closure_vadd` do for interior and closure. -/]
theorem frontier_smul {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [ContinuousConstSMul G X] (c : G) (s : Set X) :
    frontier (c • s) = c • frontier s :=
  ((Homeomorph.smul c).image_frontier s).symm

/-- Scaling by a nonzero element of a group with zero commutes with taking the frontier, as
Mathlib's `interior_smul₀` and `closure_smul₀'` do for interior and closure. -/
theorem frontier_smul₀ {G₀ X : Type*} [GroupWithZero G₀] [MulAction G₀ X] [TopologicalSpace X]
    [ContinuousConstSMul G₀ X] {c : G₀} (hc : c ≠ 0) (s : Set X) :
    frontier (c • s) = c • frontier s :=
  frontier_smul (Units.mk0 c hc) s

/-- **Specialization of orbits.** For a group acting by homeomorphisms, one point of the orbit space
specializes to another exactly when the second orbit lies in the closure of the first. The orbit
projection is an open quotient map, so it commutes with taking closures of saturated sets. -/
@[to_additive specializes_iff_addOrbit_subset_closure_addOrbit
  /-- **Specialization of orbits.** For an additive group acting by homeomorphisms, one point of
  the orbit space specializes to another exactly when the second orbit lies in the closure of the
  first. -/]
theorem specializes_iff_orbit_subset_closure_orbit {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] {q q' : MulAction.orbitRel.Quotient G X} :
    q ⤳ q' ↔ q'.orbit ⊆ closure q.orbit := by
  have hπ := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X)
  have horbit (p : MulAction.orbitRel.Quotient G X) :
      p.orbit = Quotient.mk (MulAction.orbitRel G X) ⁻¹' {p} :=
    Set.ext fun _ ↦ MulAction.orbitRel.Quotient.mem_orbit
  rw [horbit, horbit, ← hπ.isOpenMap.preimage_closure_eq_closure_preimage hπ.continuous,
    Set.preimage_subset_preimage_iff (hπ.surjective.range_eq ▸ Set.subset_univ _),
    Set.singleton_subset_iff, specializes_iff_mem_closure]

section DisjointTranslates

open Set

variable {G X : Type*} [Group G] [MulAction G X] {U : Set X}

/-- The orbit projection is injective on a set disjoint from each of its nontrivial translates. -/
@[to_additive
/-- The additive orbit projection is injective on a set disjoint from each of its nontrivial
translates. -/]
theorem injOn_quotientMk_of_disjoint_smul
    (hU : ∀ g : G, g ≠ 1 → Disjoint (g • U) U) :
    Set.InjOn (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X) U := by
  intro x hx y hy hxy
  obtain ⟨g, rfl⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hxy))
  have hg_one : g = 1 := by
    by_contra hg_ne
    exact Set.disjoint_left.mp (hU g hg_ne) (Set.smul_mem_smul_set hy) hx
  rw [hg_one, one_smul]

variable [TopologicalSpace X] [ContinuousConstSMul G X]

/-- On an open set where it is injective, the orbit projection is an open embedding. -/
@[to_additive isOpenEmbedding_quotientMk_domRestrict_add
/-- On an open set where it is injective, the additive orbit projection is an open embedding. -/]
theorem isOpenEmbedding_quotientMk_domRestrict (hU_open : IsOpen U)
    (hinj : Set.InjOn (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X) U) :
    IsOpenEmbedding
      (U.domRestrict (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X)) :=
  .of_continuous_injective_isOpenMap (continuous_quot_mk.comp continuous_subtypeVal)
    hinj.injective (MulAction.isOpenQuotientMap_quotientMk.isOpenMap.domRestrict hU_open)

/-- On an open set disjoint from each of its nontrivial translates, the orbit projection is an
open embedding. Thus this set is an honest open chart in the orbit space, not merely a set of
orbit representatives. -/
@[to_additive
/-- On an open set disjoint from each of its nontrivial additive translates, the additive orbit
projection is an open embedding. -/]
theorem isOpenEmbedding_quotientMk_domRestrict_of_disjoint_smul (hU_open : IsOpen U)
    (hU : ∀ g : G, g ≠ 1 → Disjoint (g • U) U) :
    IsOpenEmbedding
      (U.domRestrict (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X)) :=
  isOpenEmbedding_quotientMk_domRestrict hU_open (injOn_quotientMk_of_disjoint_smul hU)

end DisjointTranslates

section QuotientMkOn

open Set

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
  {s : Set X} (hs : IsOpen s)
  (hinj : InjOn (Quotient.mk (MulAction.orbitRel G X)) s)

open Classical in
/-- The orbit projection restricted to an open set on which it is injective, as an open partial
homeomorphism onto the image. -/
noncomputable def quotientMkOn :
    OpenPartialHomeomorph X (MulAction.orbitRel.Quotient G X) :=
  if h : Nonempty X then
    OpenPartialHomeomorph.ofContinuousOpen (hinj.toPartialEquiv _ s) continuous_quot_mk.continuousOn
      isOpenMap_quotient_mk'_mul hs
  else
    { toFun := Quotient.mk (MulAction.orbitRel G X)
      invFun := fun q ↦ Quotient.liftOn q (fun x ↦ absurd ⟨x⟩ h) (fun _ _ _ ↦ rfl)
      source := s
      target := Quotient.mk (MulAction.orbitRel G X) '' s
      map_source' := fun x ↦ absurd ⟨x⟩ h
      map_target' := fun q ↦ Quotient.inductionOn q fun x ↦ absurd ⟨x⟩ h
      left_inv' := fun x ↦ absurd ⟨x⟩ h
      right_inv' := fun q ↦ Quotient.inductionOn q fun x ↦ absurd ⟨x⟩ h
      open_source := hs
      open_target := isOpenMap_quotient_mk'_mul _ hs
      continuousOn_toFun := continuous_quot_mk.continuousOn
      continuousOn_invFun := fun q ↦ Quotient.inductionOn q fun x ↦ absurd ⟨x⟩ h }

/-- The source of `TauCeti.quotientMkOn` is the given open set. -/
@[simp]
theorem quotientMkOn_source : (quotientMkOn hs hinj).source = s := by
  unfold quotientMkOn
  split_ifs <;> rfl

/-- The target of `TauCeti.quotientMkOn` is the image of the open set in the orbit space. -/
@[simp]
theorem quotientMkOn_target :
    (quotientMkOn hs hinj).target = Quotient.mk (MulAction.orbitRel G X) '' s := by
  unfold quotientMkOn
  split_ifs <;> rfl

/-- `TauCeti.quotientMkOn` is the orbit projection. -/
@[simp]
theorem coe_quotientMkOn : ⇑(quotientMkOn hs hinj) = Quotient.mk (MulAction.orbitRel G X) := by
  unfold quotientMkOn
  split_ifs <;> rfl

/-- The inverse of `TauCeti.quotientMkOn` sends the orbit of a point of `s` back to that point. -/
@[simp]
theorem quotientMkOn_symm_apply {x : X} (hx : x ∈ s) :
    (quotientMkOn hs hinj).symm (Quotient.mk (MulAction.orbitRel G X) x) = x := by
  simpa only [coe_quotientMkOn] using (quotientMkOn hs hinj).left_inv (by rwa [quotientMkOn_source])

/-- The inverse of `TauCeti.quotientMkOn` picks the representative in the open set. -/
@[simp]
theorem coe_quotientMkOn_symm [Nonempty X] :
    ⇑(quotientMkOn hs hinj).symm = Function.invFunOn (Quotient.mk (MulAction.orbitRel G X)) s := by
  simp [quotientMkOn, ‹Nonempty X›]

end QuotientMkOn

section DiscreteTopology

open Set

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  {U : Set X}

/-- **Discreteness from a disjoint open translate.** If a group with a topology acts with continuous
orbit maps and some nonempty open set is disjoint from all of its translates by nonidentity
elements, then the group is discrete. -/
@[to_additive
/-- **Discreteness from a disjoint open translate.** If an additive group with a topology acts with
continuous orbit maps and some nonempty open set is disjoint from all of its translates by nonzero
elements, then the group is discrete. -/]
theorem discreteTopology_of_disjoint_smul (hcont : ∀ x : X, Continuous fun g : G ↦ g • x)
    (hU_open : IsOpen U) (hU_nonempty : U.Nonempty) (hU : ∀ g : G, g ≠ 1 → Disjoint (g • U) U) :
    DiscreteTopology G := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun g₀ ↦ ?_
  -- The elements carrying `g₀⁻¹ • x` back into `U` form an open set equal to `{g₀}`.
  obtain ⟨x, hx⟩ := hU_nonempty
  have heq : (fun g : G ↦ g • g₀⁻¹ • x) ⁻¹' U = {g₀} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hgx
      by_contra hg_ne
      have hne : g * g₀⁻¹ ≠ 1 := fun h ↦ hg_ne (mul_inv_eq_one.mp h)
      exact Set.disjoint_left.mp (hU _ hne) (Set.smul_mem_smul_set hx) (by rwa [mul_smul])
    · rintro rfl
      simpa using hx
  rw [← heq]
  exact hU_open.preimage (hcont _)

end DiscreteTopology

section LocallyFiniteTranslates

variable {G X : Type*} [TopologicalSpace G] [T1Space G] [TopologicalSpace X] [SMul G X]
  {S : Set X}

/-- **Local finiteness of the translates of a nonempty set forces the acting group to be
discrete.**

The set need not be open, closed, or compact, and the action need not be faithful or a group
action: only continuity of the orbit maps is used. This is the discreteness criterion for a group
whose translates of a fundamental polygon form a locally finite tessellation. -/
@[to_additive
/-- **Local finiteness of the translates of a nonempty set forces the acting additive group to be
discrete.** Only continuity of the orbit maps is used. -/]
theorem discreteTopology_of_locallyFinite_smul (hcont : ∀ x : X, Continuous fun g : G ↦ g • x)
    (hS : S.Nonempty) (hlocal : LocallyFinite fun g : G ↦ g • S) : DiscreteTopology G := by
  obtain ⟨x, hx⟩ := hS
  refine discreteTopology_iff_isOpen_singleton.mpr fun g₀ ↦ ?_
  obtain ⟨U, hU, hfinite⟩ := hlocal (g₀ • x)
  let V : Set G := (fun g ↦ g • x) ⁻¹' U
  have hV : V ∈ nhds g₀ := (hcont x).continuousAt hU
  have hVF : V ⊆ {g : G | (g • S ∩ U).Nonempty} := by
    intro g hg
    exact ⟨g • x, ⟨x, hx, rfl⟩, hg⟩
  exact isOpen_singleton_of_finite_mem_nhds g₀ (Filter.mem_of_superset hV hVF) hfinite

end LocallyFiniteTranslates

/-- A submonoid inherits continuity in the point from an ambient continuous action. -/
@[to_additive
  /-- An additive submonoid inherits continuity in the point from an ambient continuous additive
  action. -/]
instance _root_.Submonoid.continuousConstSMul {M X : Type*} [MulOneClass M] [TopologicalSpace X]
    [SMul M X] [ContinuousConstSMul M X] (S : Submonoid M) : ContinuousConstSMul S X :=
  Topology.IsInducing.id.continuousConstSMul Subtype.val rfl

/-- A subgroup inherits continuity in the point from an ambient continuous action. -/
@[to_additive
  /-- An additive subgroup inherits continuity in the point from an ambient continuous additive
  action. -/]
instance _root_.Subgroup.continuousConstSMul {G X : Type*} [Group G] [TopologicalSpace X] [SMul G X]
    [ContinuousConstSMul G X] (S : Subgroup G) : ContinuousConstSMul S X :=
  Submonoid.continuousConstSMul S.toSubmonoid

/-- The `ℕ`-action of the iterates of a continuous map is by continuous maps. -/
@[to_additive /-- The additive `ℕ`-action of the iterates of a continuous map is by continuous
maps. -/]
theorem _root_.IterateMulAct.continuousConstSMul {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) : ContinuousConstSMul (IterateMulAct f) X :=
  ⟨fun ⟨n⟩ ↦ by simpa only [IterateMulAct.mk_smul] using hf.iterate n⟩

/-- The `ℕ`-action of the iterates of a bundled continuous map, such as a homeomorphism, is by
continuous maps. -/
@[to_additive /-- The additive `ℕ`-action of the iterates of a bundled continuous map, such as a
homeomorphism, is by continuous maps. -/]
instance _root_.IterateMulAct.instContinuousConstSMul {F X : Type*} [TopologicalSpace X]
    [FunLike F X X] [ContinuousMapClass F X X] (f : F) :
    ContinuousConstSMul (IterateMulAct ⇑f) X :=
  IterateMulAct.continuousConstSMul (map_continuous f)

end TauCeti

/-- **Proper discontinuity pulls back along continuous equivariant maps over injective maps of
acting types.** If `φ : M → N` is injective, `f : X → Y` is continuous with
`f (m • x) = φ m • f x`, and `N` acts properly discontinuously on `Y`, then `M` acts properly
discontinuously on `X`. Its special cases are `Continuous.properlyDiscontinuousSMul` (where
`φ = id`) and `Function.Injective.properlyDiscontinuousSMul` (where `f = id`). -/
@[to_additive
/-- **Proper discontinuity pulls back along continuous equivariant maps over injective maps of
acting types.** If `φ : M → N` is injective, `f : X → Y` is continuous with
`f (m +ᵥ x) = φ m +ᵥ f x`, and `N` acts properly discontinuously on `Y`, then `M` acts properly
discontinuously on `X`. -/]
theorem MulActionHom.properlyDiscontinuousSMul {M N X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SMul M X] [SMul N Y] [ProperlyDiscontinuousSMul N Y] {φ : M → N}
    (hφ : Function.Injective φ) (f : X →ₑ[φ] Y) (hf : Continuous f) :
    ProperlyDiscontinuousSMul M X where
  finite_disjoint_inter_image {K L} hK hL := by
    refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := N) (hK.image hf)
      (hL.image hf)).preimage hφ.injOn).subset ?_
    rintro m ⟨_, ⟨x, hx, rfl⟩, hxL⟩
    exact ⟨f (m • x), ⟨f x, ⟨x, hx, rfl⟩, (map_smulₛₗ f m x).symm⟩, ⟨m • x, hxL, rfl⟩⟩

/-- **Proper discontinuity pulls back along continuous equivariant maps.** If `f : X → Y` is
continuous and commutes with the actions of `G`, and `G` acts properly discontinuously on `Y`,
then `G` acts properly discontinuously on `X`: an element moving a compact `K` to meet a compact
`L` moves the compact `f '' K` to meet `f '' L`. -/
@[to_additive
/-- **Proper discontinuity pulls back along continuous equivariant maps.** If `f : X → Y` is
continuous and commutes with the additive actions of `G`, and `G` acts properly discontinuously
on `Y`, then `G` acts properly discontinuously on `X`. -/]
theorem Continuous.properlyDiscontinuousSMul {G X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SMul G X] [SMul G Y] [ProperlyDiscontinuousSMul G Y] {f : X → Y}
    (hf : Continuous f) (hsmul : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    ProperlyDiscontinuousSMul G X :=
  (⟨f, hsmul⟩ : X →ₑ[@id G] Y).properlyDiscontinuousSMul Function.injective_id hf

/-- **Proper discontinuity pulls back along injective maps of acting types.** If `f : M → N` is
injective, each `m` acts as `f m` does, and `N` acts properly discontinuously on `X`, then so does
`M`: the elements of `M` moving a compact `K` to meet a compact `L` form the preimage under `f` of
the finitely many such elements of `N`. -/
@[to_additive
/-- **Proper discontinuity pulls back along injective maps of acting types.** If `f : M → N` is
injective, each `m` acts as `f m` does, and `N` acts properly discontinuously on `X`, then so does
`M`. -/]
theorem Function.Injective.properlyDiscontinuousSMul {M N X : Type*} [TopologicalSpace X]
    [SMul M X] [SMul N X] [ProperlyDiscontinuousSMul N X] {f : M → N} (hf : Injective f)
    (hsmul : ∀ (m : M) (x : X), f m • x = m • x) : ProperlyDiscontinuousSMul M X :=
  (⟨id, fun m x ↦ (hsmul m x).symm⟩ : X →ₑ[f] X).properlyDiscontinuousSMul hf continuous_id

/-- **Proper discontinuity pushes forward along surjective maps of acting types.** If
`f : M → N` is surjective, each `f m` acts as `m` does, and `M` acts properly discontinuously on
`X`, then so does `N`: the elements of `N` moving a compact `K` to meet a compact `L` are images
of the finitely many such elements of `M`. -/
@[to_additive
/-- **Proper discontinuity pushes forward along surjective maps of acting types.** If
`f : M → N` is surjective, each `f m` acts as `m` does, and `M` acts properly discontinuously on
`X`, then so does `N`. -/]
theorem Function.Surjective.properlyDiscontinuousSMul {M N X : Type*} [TopologicalSpace X]
    [SMul M X] [SMul N X] [ProperlyDiscontinuousSMul M X] {f : M → N} (hf : Surjective f)
    (hsmul : ∀ (m : M) (x : X), f m • x = m • x) : ProperlyDiscontinuousSMul N X where
  finite_disjoint_inter_image {K L} hK hL := by
    refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := M) hK hL).image
      f).subset ?_
    intro n hn
    obtain ⟨m, rfl⟩ := hf n
    exact ⟨m, by simpa only [Set.mem_ofPred_eq, hsmul] using hn, rfl⟩

/-- A properly discontinuous action remains properly discontinuous on every invariant subset. -/
@[to_additive
/-- A properly discontinuous additive action remains properly discontinuous on every invariant
subset. -/]
instance SMulMemClass.properlyDiscontinuousSMul {G X S : Type*} [TopologicalSpace X] [SMul G X]
    [ProperlyDiscontinuousSMul G X] [SetLike S X] [SMulMemClass S G X] (s : S) :
    ProperlyDiscontinuousSMul G s :=
  continuous_subtypeVal.properlyDiscontinuousSMul fun _ _ ↦ rfl

namespace TauCeti

open scoped Pointwise in
/-- **Conjugation preserves proper discontinuity**: if `H'` is the conjugate `g H g⁻¹` of a
subgroup `H` acting properly discontinuously, then `H'` acts properly discontinuously, since
`g k g⁻¹` moves `K` to meet `L` exactly when `k` moves `g⁻¹ • K` to meet `g⁻¹ • L`. -/
theorem properlyDiscontinuousSMul_of_conjAct_smul_eq {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {H H' : Subgroup G} {g : G}
    [ProperlyDiscontinuousSMul H X] (h : ConjAct.toConjAct g • H = H') :
    ProperlyDiscontinuousSMul H' X := by
  subst h
  let φ : (ConjAct.toConjAct g • H : Subgroup G) → H := fun k ↦
    ⟨g⁻¹ * k * g, by
      have := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp k.property
      rwa [← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv] at this⟩
  have hφ : Function.Injective φ := fun a b hab ↦
    Subtype.ext <| mul_left_cancel <| mul_right_cancel <| congrArg Subtype.val hab
  exact MulActionHom.properlyDiscontinuousSMul hφ
    ⟨(g⁻¹ • ·), fun k x ↦ by simp [φ, Subgroup.smul_def, mul_smul]⟩
    (continuous_const_smul g⁻¹)

/-- **A properly discontinuous action has finite point stabilisers**, as a `Finite` instance.

Mathlib's `ProperlyDiscontinuousSMul.finite_stabilizer` (Alex Kontorovich and Heather Macbeth,
`Mathlib/Topology/Algebra/ConstMulAction.lean`) states this as `Set.Finite` of the stabiliser's
carrier. That form does not drive typeclass search, so a count through `Nat.card` — which is the
junk value `0` on an infinite type — has to bridge to `Finite` by hand at each use. This does it
once, for every properly discontinuous action.

The modular stabilisers need no further instance: Mathlib's
`Subgroup.IsArithmetic.properlyDiscontinuous` makes an arithmetic `𝒢 ≤ GL(2, ℝ)` act properly
discontinuously on `ℍ`, and `TauCeti.ModularGroup.properlyDiscontinuousSMul` does the same for
`SL(2, ℤ)` itself. Its module, `TauCeti.NumberTheory.ModularForms.ProperlyDiscontinuous`, also
re-exports `Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup`, whose instance passes proper
discontinuity to every subgroup, so with that import the point stabilisers of `SL(2, ℤ)` and of
each of its subgroups reach `Finite` through this instance. -/
@[to_additive
/-- **A properly discontinuous additive action has finite point stabilisers**, as a `Finite`
instance. Mathlib's `ProperlyDiscontinuousVAdd.finite_stabilizer` states it as `Set.Finite` of
the stabiliser's carrier, which does not drive typeclass search; this bridges it once. -/]
instance finite_stabilizer_of_properlyDiscontinuousSMul {G T : Type*} [Group G]
    [TopologicalSpace T] [MulAction G T] [ProperlyDiscontinuousSMul G T] (x : T) :
    Finite (MulAction.stabilizer G x) :=
  (ProperlyDiscontinuousSMul.finite_stabilizer x).to_subtype

open Set in
/-- **A properly discontinuous scalar family on a nonempty σ-compact space is countable.**
Each element carries a chosen point `x₀` into one of countably many compact sets `Kₙ`, and only
finitely many elements move `{x₀}` into a given `Kₙ`. -/
@[to_additive
/-- **A properly discontinuous additive scalar family on a nonempty σ-compact space is
countable.** -/]
theorem countable_of_properlyDiscontinuousSMul (G : Type*) {T : Type*} [TopologicalSpace T]
    [SMul G T] [ProperlyDiscontinuousSMul G T] [SigmaCompactSpace T]
    [Nonempty T] : Countable G := by
  obtain ⟨x₀⟩ := ‹Nonempty T›
  refine countable_univ_iff.mp <| (countable_iUnion fun n ↦
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) (isCompact_singleton (x := x₀))
      (isCompact_compactCovering T n)).countable).mono fun g _ ↦ ?_
  obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_compactCovering T ▸ mem_univ (g • x₀))
  exact mem_iUnion.mpr ⟨n, g • x₀, ⟨x₀, mem_singleton x₀, rfl⟩, hn⟩

section LocallyFinite

open scoped Pointwise

variable {Γ T : Type*} [TopologicalSpace T] [SMul Γ T] [ProperlyDiscontinuousSMul Γ T]
  {S : Set T}

/-- **The translates of a compact set under a properly discontinuous action are locally
finite**, in the sense of Katok (*Fuchsian groups, geodesic flows on surfaces of constant negative
curvature and symbolic coding of geodesics*, Clay Math. Proc. 10 (2010), Definition 8.2, p. 27):
every point has a neighbourhood meeting only finitely many of them. -/
@[to_additive
/-- **The translates of a compact set under a properly discontinuous additive action are locally
finite.** -/]
theorem locallyFinite_smul_of_isCompact [WeaklyLocallyCompactSpace T] (hS : IsCompact S) :
    LocallyFinite fun γ : Γ ↦ γ • S := fun x ↦
  let ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  ⟨K, hKx, properlyDiscontinuousSMul_iff.1 ‹_› hS hK⟩

end LocallyFinite

section IsClosedIUnion

open scoped Pointwise

variable {G T : Type*} [TopologicalSpace T] [Group G] [MulAction G T] [ContinuousConstSMul G T]
  [ProperlyDiscontinuousSMul G T] [WeaklyLocallyCompactSpace T] {S : Set T}

/-- **The union of the translates of a closed compact set under a properly discontinuous action
is closed.** -/
@[to_additive
/-- **The union of the translates of a closed compact set under a properly discontinuous additive
action is closed.** -/]
theorem isClosed_iUnion_smul_of_isCompact (hS : IsCompact S) (hS' : IsClosed S) :
    IsClosed (⋃ g : G, g • S) :=
  (locallyFinite_smul_of_isCompact hS).isClosed_iUnion fun g ↦ hS'.smul g

end IsClosedIUnion

end TauCeti

namespace TopologicalSpace.Opens

section SMul

variable (G : Type*) {X : Type*} [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [SMul G X] [ContinuousSMul G X]

/-- The **invariant core** of an open set `U` under a jointly continuous action of a compact space
`G`: the open set of points whose whole orbit lies in `U`. For a monoid action it is the largest
invariant open subset of `U` (`TopologicalSpace.Opens.invariantCore_le`,
`TopologicalSpace.Opens.smul_mem_invariantCore`, `TopologicalSpace.Opens.le_invariantCore_iff`),
and the monoid acts on it. -/
def invariantCore (U : Opens X) : Opens X :=
  ⟨{x | ∀ g : G, g • x ∈ U}, TauCeti.isOpen_setOf_forall_smul_mem U.isOpen⟩

variable {G}

@[simp]
theorem mem_invariantCore {U : Opens X} {x : X} : x ∈ U.invariantCore G ↔ ∀ g : G, g • x ∈ U :=
  Iff.rfl

/-- An open set lies in the invariant core of `U` exactly when every translate of it lies in `U`. -/
theorem le_invariantCore_iff {U V : Opens X} :
    V ≤ U.invariantCore G ↔ ∀ g : G, ∀ x ∈ V, g • x ∈ U :=
  ⟨fun h g _ hx ↦ mem_invariantCore.1 (h hx) g, fun h _ hx ↦ mem_invariantCore.2 fun g ↦ h g _ hx⟩

/-- Taking invariant cores preserves inclusions of open sets. -/
theorem invariantCore_mono : Monotone (invariantCore G : Opens X → Opens X) :=
  fun _ _ h ↦ le_invariantCore_iff.2 fun g _ hx ↦ h (mem_invariantCore.1 hx g)

end SMul

variable {G X : Type*} [Monoid G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

variable (G) in
/-- The invariant core of an open set is contained in it. -/
theorem invariantCore_le (U : Opens X) : U.invariantCore G ≤ U := fun x hx ↦ by
  simpa using mem_invariantCore.1 hx 1

/-- The invariant core of an open set is invariant. -/
theorem smul_mem_invariantCore {U : Opens X} {x : X} (hx : x ∈ U.invariantCore G) (g : G) :
    g • x ∈ U.invariantCore G :=
  mem_invariantCore.2 fun h ↦ by simpa [smul_smul] using mem_invariantCore.1 hx (h * g)

/-- An open set equals its invariant core exactly when it is invariant. -/
theorem invariantCore_eq_self_iff {U : Opens X} :
    U.invariantCore G = U ↔ ∀ g : G, ∀ x ∈ U, g • x ∈ U :=
  (invariantCore_le G U).ge_iff_eq.symm.trans le_invariantCore_iff

/-- A monoid acting continuously on `X` acts on the invariant core of every open subset. -/
instance (U : Opens X) : MulAction G (U.invariantCore G) where
  smul g x := ⟨g • (x : X), smul_mem_invariantCore x.property g⟩
  one_smul x := Subtype.ext (one_smul G (x : X))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : X))

/-- The action on the invariant core is the restriction of the action on `X`. -/
@[simp, norm_cast]
theorem coe_smul_invariantCore (U : Opens X) (g : G) (x : U.invariantCore G) :
    ((g • x : U.invariantCore G) : X) = g • (x : X) :=
  rfl

/-- The restricted action on the invariant core of an open set is jointly continuous. -/
instance continuousSMul_invariantCore (U : Opens X) : ContinuousSMul G (U.invariantCore G) :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := U.invariantCore G) continuous_id rfl

end TopologicalSpace.Opens

namespace TauCeti

open scoped Topology in
/-- **Invariant neighbourhoods of fixed points.** Under a jointly continuous action of a compact
monoid, every neighbourhood `s` of a fixed point `x` contains an invariant open neighbourhood of
`x`: the invariant core of the interior of `s`. -/
theorem exists_isOpen_forall_smul_mem_subset {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [ContinuousSMul G X] {x : X}
    (hx : ∀ g : G, g • x = x) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ (∀ g : G, ∀ y ∈ W, g • y ∈ W) ∧ W ⊆ s := by
  let U : TopologicalSpace.Opens X := ⟨interior s, isOpen_interior⟩
  refine ⟨U.invariantCore G, (U.invariantCore G).isOpen,
    TopologicalSpace.Opens.mem_invariantCore.2 fun g ↦ ?_,
    fun g _ hy ↦ TopologicalSpace.Opens.smul_mem_invariantCore hy g,
    fun _ hy ↦ interior_subset (TopologicalSpace.Opens.invariantCore_le G U hy)⟩
  rw [hx g]
  exact mem_interior_iff_mem_nhds.2 hs

end TauCeti
