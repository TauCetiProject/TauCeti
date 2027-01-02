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
public import Mathlib.Topology.Maps.Proper.Basic

import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.Clopen
import TauCeti.Algebra.Group.Action.Pointwise.Set
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.Topology.Clopen
import TauCeti.Topology.Compactness.Compact

/-!
# Transfer instances for restricted and properly discontinuous actions

This file records generic instances for actions on a topological space that typeclass search
cannot otherwise reach, and continuity of maps equal to fixed-element scalar actions.
A trivial action, fixing every point, is jointly continuous for any topologies.
A continuous monoid action on a Hausdorff space has closed fixed sets, both of single elements and
of the whole monoid, and a group action with continuous orbit maps on a `T₁` space has closed
point stabilisers. For a monoid acting by continuous maps, the closure of an orbit contains the
closure of the orbit of each of its points.
An action of a compact space with continuous orbit maps has compact orbits, and under a group
action of a compact space with continuous inverse action every compact set lies in an invariant
compact set.
If every orbit of a group action is open, then every orbit is also closed, and if a set meets only
finitely many orbits, all closed in that set, then every orbit is open and closed in that set.
Scaling by an element of a group acting by homeomorphisms, or by a nonzero element of a group with
zero acting by continuous scalar multiplications, commutes with taking the frontier.
Any `SetLike` subset of scalars (such as a submonoid or a subgroup) inherits `ContinuousConstSMul`
from an ambient scalar action, and the `ℕ`-action `IterateMulAct f` of a continuous map is by
continuous maps; and a properly discontinuous action has `Finite` point stabilisers.
It also records that a properly discontinuous scalar family on a nonempty σ-compact space is
countable, and that the translates of a compact set under it form a locally finite family.
Conversely, for a scalar action of a `T₁` topological space `G` with continuous orbit maps, local
finiteness of the translates of any nonempty set forces the topology on `G` to be discrete.
Likewise, a nonempty open set disjoint from all of its nontrivial translates forces the acting
group, with any topology for which the orbit maps are continuous, to be discrete.
A `T₁` topological group is also discrete if, for some point `x` whose orbit map is continuous at
`1`, only finitely many group elements move `x` into some neighbourhood of `x`.

## Main results

* `TauCeti.continuousSMul_of_forall_smul_eq_self`: a trivial action is jointly continuous.
* `TauCeti.continuousConstSMul_of_smul_apply`: an action on functions `I → S` given by
  `(g • ω) i = ω (φ g i)` is by continuous maps for the product topology.
* `SetLike.continuousConstSMul`: continuity in the point is inherited by any `SetLike` subset of
  scalars (in particular, submonoids and subgroups).
* `IterateMulAct.continuousConstSMul`: the iterates of a continuous map act by continuous maps.
* `Continuous.properlyDiscontinuousSMul`: proper discontinuity pulls back along a continuous
  equivariant map; in particular (`SMulMemClass.properlyDiscontinuousSMul`) it is inherited by
  every invariant subset.
* `SMulMemClass.properlyDiscontinuousSMul_iff`: proper discontinuity on an invariant subset, in
  terms of the compact sets of the ambient space contained in it.
* `Function.Injective.properlyDiscontinuousSMul`: proper discontinuity pulls back along an
  injective map of acting types that is compatible with the actions.
* `MulActionHom.properlyDiscontinuousSMul`: both at once, proper discontinuity pulls back along a
  continuous map equivariant along an injective map of acting types.
* `Function.Surjective.properlyDiscontinuousSMul`: proper discontinuity pushes forward along a
  surjective map of acting types that is compatible with the actions.
* `IsProperMap.properlyDiscontinuousSMul_of_surjective`: proper discontinuity pushes forward along
  a surjective proper equivariant map.
* `TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq`: a conjugate `g H g⁻¹` of a
  properly discontinuous subgroup `H` acts properly discontinuously if `x ↦ g⁻¹ • x` is continuous.
* `TauCeti.isOpen_setOf_forall_smul_mem`: under a continuous action of a compact space, the
  points whose whole orbit lies in an open set form an open set.
* `TopologicalSpace.Opens.invariantCore`: the largest invariant open subset of an open set, under
  a continuous action of a compact monoid, together with the restricted continuous action on it.
* `TauCeti.exists_isOpen_forall_smul_mem_subset`: under a continuous action of a compact monoid,
  every neighbourhood of a fixed point contains an invariant open neighbourhood.
* `TauCeti.exists_isOpen_forall_smul_mem_subset_of_eventually`: for a group acting by
  homeomorphisms, a point has an invariant open neighbourhood in any set containing the orbits of
  all nearby points.
* `Continuous.isCompact_orbit`: every orbit of a compact space with continuous orbit map is
  compact.
* `IsCompact.exists_isCompact_superset_forall_smul_mem_iff`: under a group action of a compact
  space with continuous inverse action, every compact set lies in an invariant compact set.
* `Continuous.isSigmaCompact_orbit`: every orbit of a σ-compact space with continuous orbit map is
  σ-compact.
* `MulAction.closure_orbit_subset_closure_orbit`: if `y` lies in the closure of the orbit of `x`,
  so does the closure of the orbit of `y`.
* `TauCeti.isClosed_orbit_of_isLocallyClosed_of_forall_mem_closure`: a locally closed orbit is
  closed if its point lies in the closure of the orbit of each point of its closure.
* `IsClosed.stabilizer` shows that a closed set has a closed stabilizer if inversion
  and all orbit maps are continuous.
* `TauCeti.isClosed_stabilizer`: the stabilizer of a point with continuous orbit map in a `T₁`
  space is closed.
* `TauCeti.isClosed_orbit_of_forall_isOpen_orbit`: if every orbit of a group action is open,
  then every orbit is closed.
* `Set.Finite.isClopen_preimage_val_orbit`: if a set meets finitely many orbits, all
  closed in that set, then every orbit is open and closed in the set.
* `TauCeti.frontier_smul` and `TauCeti.frontier_smul₀`: under an action by continuous scalar
  multiplications, `frontier (c • s) = c • frontier s` for group elements and nonzero elements of a
  group with zero.
* `TauCeti.specializes_iff_orbit_subset_closure_orbit`: in the orbit space of a group acting by
  homeomorphisms, `q ⤳ q'` exactly when the orbit `q'` lies in the closure of the orbit `q`, with
  the additive form `TauCeti.specializes_iff_addOrbit_subset_closure_addOrbit`.
* `TauCeti.finite_stabilizer_of_properlyDiscontinuousSMul`: a properly discontinuous action has
  finite point stabilisers, as an instance rather than as `Set.Finite` of the carrier.
* `ProperlyDiscontinuousSMul.finite_setOf_smul_mem`: only finitely many scalars of a properly
  discontinuous action move a given point into a given compact set; if they all do, there are only
  finitely many scalars (`ProperlyDiscontinuousSMul.finite_of_forall_smul_mem`).
* `TauCeti.countable_of_properlyDiscontinuousSMul`: a properly discontinuous scalar family on a
  nonempty σ-compact space is countable.
* `TauCeti.locallyFinite_smul_of_isCompact`: under a properly discontinuous action on a weakly
  locally compact space, the translates of a compact set form a locally finite family.
* `TauCeti.discreteTopology_of_locallyFinite_smul`: if the translates of a nonempty set under an
  action with continuous orbit maps are locally finite, then the acting group is discrete.
* `TauCeti.isClosed_iUnion_smul_of_isCompact`: the union of the translates of a closed compact set
  under such an action of a group is closed.
* `TauCeti.discreteTopology_of_disjoint_smul`: if a group acts with continuous orbit maps and a
  nonempty open set is disjoint from every translate by a nonidentity element, then the acting
  group is discrete.
* `TauCeti.discreteTopology_of_finite_setOf_smul_mem`: if only finitely many elements of a `T₁`
  topological group move a point into some neighbourhood of it, and the orbit map of the point is
  continuous at `1`, then the group is discrete.
-/

public section

namespace TauCeti

open Topology
open scoped Pointwise

/-- The stabilizer of a closed set is closed if all orbit maps and inversion are continuous. -/
theorem _root_.IsClosed.stabilizer {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace X] {s : Set X} (hs : IsClosed s)
    (hc : ∀ x ∈ s, Continuous fun g : G ↦ g • x) :
    IsClosed (MulAction.stabilizer G s : Set G) := by
  have h : IsClosed {g : G | Set.MapsTo (g • ·) s s} :=
    hs.setOfPred_mapsTo hc
  convert h.inter (h.preimage continuous_inv) using 1
  ext g
  exact TauCeti.mem_stabilizer_set_iff_mapsTo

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
theorem _root_.Continuous.isCompact_orbit {G X : Type*} [SMul G X] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] {x : X} (hx : Continuous fun g : G ↦ g • x) :
    IsCompact (MulAction.orbit G x) :=
  isCompact_range hx

/-- **Compact sets lie in invariant compact sets.** If a compact space `G` with a group structure
acts on a topological space `X` and the inverse action `(g, x) ↦ g⁻¹ • x` is continuous, then every
compact set `K` is contained in a compact set invariant under the action, namely its saturation
`G • K`. -/
theorem _root_.IsCompact.exists_isCompact_superset_forall_smul_mem_iff {G X : Type*} [Group G]
    [MulAction G X] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (hc : Continuous fun p : G × X ↦ p.1⁻¹ • p.2) :
    ∃ K' : Set X, IsCompact K' ∧ K ⊆ K' ∧ ∀ (g : G) x, g • x ∈ K' ↔ x ∈ K' := by
  refine ⟨(Set.univ : Set G) • K, ?_,
    fun x hx ↦ Set.mem_univ_smul_iff.2 ⟨1, by rwa [one_smul]⟩,
    fun g _ ↦ Set.smul_mem_univ_smul_iff g⟩
  -- The saturation is the image of the compact set `G × K` under the inverse action.
  convert (isCompact_univ.prod hK).image hc using 1
  ext x
  rw [Set.mem_univ_smul_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨(g, g • x), ⟨Set.mem_univ _, hg⟩, inv_smul_smul g x⟩
  · rintro ⟨⟨g, y⟩, hy, rfl⟩
    exact ⟨g, by simpa only [smul_inv_smul] using hy.2⟩

/-- An orbit of a σ-compact space is σ-compact if the orbit map is continuous. -/
@[to_additive isSigmaCompact_addOrbit
/-- An additive orbit of a σ-compact space is σ-compact if the orbit map is continuous. -/]
theorem _root_.Continuous.isSigmaCompact_orbit {G X : Type*} [SMul G X] [TopologicalSpace G]
    [SigmaCompactSpace G] [TopologicalSpace X] {x : X} (hx : Continuous fun g : G ↦ g • x) :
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

/-- For a monoid acting by continuous maps, if `y` lies in the closure of the orbit of `x`, then so
does the closure of the orbit of `y`. -/
@[to_additive /-- For an additive monoid acting by continuous maps, if `y` lies in the closure of
the orbit of `x`, then so does the closure of the orbit of `y`. -/]
theorem _root_.MulAction.closure_orbit_subset_closure_orbit {M X : Type*} [Monoid M]
    [TopologicalSpace X] [MulAction M X] [ContinuousConstSMul M X] {x y : X}
    (h : y ∈ closure (MulAction.orbit M x)) :
    closure (MulAction.orbit M y) ⊆ closure (MulAction.orbit M x) :=
  closure_minimal (Set.range_subset_iff.2 fun c ↦
    smul_closure_orbit_subset c x (Set.smul_mem_smul_set h)) isClosed_closure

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
are closed in `s`, then every orbit is open and closed in `s`: inside `s`, the orbits meeting `s`
form a finite pairwise disjoint closed cover. -/
@[to_additive isClopen_preimage_val_addOrbit
/-- If a set `s` meets only finitely many orbits of an additive group action, and the orbits of
its points are closed in `s`, then every orbit is open and closed in `s`. -/]
theorem _root_.Set.Finite.isClopen_preimage_val_orbit {G X : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] {s : Set X} (hfin : (MulAction.orbit G '' s).Finite)
    (hclosed : ∀ y ∈ s, IsClosed ((↑) ⁻¹' MulAction.orbit G y : Set s)) (x : X) :
    IsClopen ((↑) ⁻¹' MulAction.orbit G x : Set s) := by
  by_cases h : ∃ y : s, (y : X) ∈ MulAction.orbit G x
  · obtain ⟨y, hy⟩ := h
    have : Finite (MulAction.orbit G '' s) := hfin.to_subtype
    rw [← MulAction.orbit_eq_iff.2 hy]
    refine isClopen_of_finite_pairwiseDisjoint_closed_cover
      (U := fun O : MulAction.orbit G '' s ↦ ((↑) ⁻¹' O.val : Set s))
      (fun ⟨_, q, hq, hO⟩ ↦ hO ▸ hclosed q hq) ?_ ?_
      ⟨MulAction.orbit G y, Set.mem_image_of_mem _ y.property⟩
    · intro O₁ O₂ hne
      exact (MulAction.orbit.pairwiseDisjoint (Set.image_subset_range _ _ O₁.property)
        (Set.image_subset_range _ _ O₂.property) (mt Subtype.ext hne)).preimage _
    · refine Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.2
        ⟨⟨MulAction.orbit G z, Set.mem_image_of_mem _ z.property⟩, MulAction.mem_orbit_self _⟩
  · convert isClopen_empty
    exact Set.eq_empty_of_forall_notMem fun y hy ↦ h ⟨y, hy⟩

/-- For a group acting by homeomorphisms, scaling by an element commutes with taking the frontier,
as Mathlib's `interior_smul` and `closure_smul` do for interior and closure. -/
@[to_additive
/-- For an additive group acting by homeomorphisms, translating by an element commutes with taking
the frontier, as Mathlib's `interior_vadd` and `closure_vadd` do for interior and closure. -/]
theorem frontier_smul {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [ContinuousConstSMul G X] (c : G) (s : Set X) :
    frontier (c • s) = c • frontier s :=
  ((Homeomorph.smul c).image_frontier s).symm

/-- For a group with zero acting by continuous scalar multiplications, scaling by a nonzero element
commutes with taking the frontier, as Mathlib's `interior_smul₀` and `closure_smul₀'` do for
interior and closure. -/
theorem frontier_smul₀ {G₀ X : Type*} [GroupWithZero G₀] [MulAction G₀ X] [TopologicalSpace X]
    [ContinuousConstSMul G₀ X] {c : G₀} (hc : c ≠ 0) (s : Set X) :
    frontier (c • s) = c • frontier s :=
  ((Homeomorph.smulOfNeZero c hc).image_frontier s).symm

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

/-- **Discreteness from finitely many returns to a neighbourhood.** A `T₁` topological group is
discrete if it acts on a topological space with an orbit map at a point `x` which is continuous at
`1`, and only finitely many of its elements move `x` into some neighbourhood `U` of `x`. No element
of the group is assumed to act by a continuous map. -/
@[to_additive
/-- **Discreteness from finitely many returns to a neighbourhood.** A `T₁` additive topological
group is discrete if it acts on a topological space with an orbit map at a point `x` which is
continuous at `0`, and only finitely many of its elements move `x` into some neighbourhood `U` of
`x`. -/]
theorem discreteTopology_of_finite_setOf_smul_mem {G X : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [T1Space G] [TopologicalSpace X] [MulAction G X] {x : X} {U : Set X}
    (hcont : ContinuousAt (fun g : G ↦ g • x) 1) (hU : U ∈ 𝓝 x)
    (h : {g : G | g • x ∈ U}.Finite) : DiscreteTopology G :=
  discreteTopology_of_isOpen_singleton_one <|
    isOpen_singleton_of_finite_mem_nhds 1 (hcont.preimage_mem_nhds (by rwa [one_smul])) h

/-- Any `SetLike` subset of scalars inherits continuity in the point from an ambient continuous
action. -/
@[to_additive
  /-- Any `SetLike` subset of additive scalars inherits continuity in the point from an ambient
  continuous additive action. -/]
instance (priority := low) _root_.SetLike.continuousConstSMul {S M X : Type*} [SetLike S M]
    [TopologicalSpace X] [SMul M X] [ContinuousConstSMul M X] (s : S) :
    ContinuousConstSMul s X :=
  Topology.IsInducing.id.continuousConstSMul Subtype.val rfl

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

/-- **Proper discontinuity pushes forward along surjective proper equivariant maps.** If `f : X → Y`
is proper and surjective and commutes with the actions of `G`, and `G` acts properly discontinuously
on `X`, then `G` acts properly discontinuously on `Y`: an element moving a compact `K` to meet a
compact `L` moves the compact `f ⁻¹' K` to meet `f ⁻¹' L`. -/
@[to_additive
/-- **Proper discontinuity pushes forward along surjective proper equivariant maps.** If `f : X → Y`
is proper and surjective and commutes with the additive actions of `G`, and `G` acts properly
discontinuously on `X`, then `G` acts properly discontinuously on `Y`. -/]
theorem IsProperMap.properlyDiscontinuousSMul_of_surjective {G X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SMul G X] [SMul G Y] [ProperlyDiscontinuousSMul G X] {f : X → Y}
    (hf : IsProperMap f) (hs : Function.Surjective f)
    (hsmul : ∀ (g : G) (x : X), f (g • x) = g • f x) : ProperlyDiscontinuousSMul G Y where
  finite_disjoint_inter_image {K L} hK hL := by
    refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
      (hf.isCompact_preimage hK) (hf.isCompact_preimage hL)).subset ?_
    rintro g ⟨_, ⟨y, hy, rfl⟩, hyL⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨g • x, ⟨x, hy, rfl⟩, Set.mem_preimage.2 (by rwa [hsmul])⟩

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

/-- An action is properly discontinuous on an invariant subset `s` exactly when, for all compact
sets `K` and `L` of the ambient space contained in `s`, only finitely many scalars move `K` to
meet `L`. -/
@[to_additive
/-- An additive action is properly discontinuous on an invariant subset `s` exactly when, for all
compact sets `K` and `L` of the ambient space contained in `s`, only finitely many elements of the
acting type move `K` to meet `L`. -/]
theorem SMulMemClass.properlyDiscontinuousSMul_iff {G X S : Type*} [TopologicalSpace X] [SMul G X]
    [SetLike S X] [SMulMemClass S G X] (s : S) :
    ProperlyDiscontinuousSMul G s ↔ ∀ K L : Set X, IsCompact K → IsCompact L →
      K ⊆ s → L ⊆ s → {g : G | ((g • ·) '' K ∩ L).Nonempty}.Finite := by
  constructor
  · intro h K L hK hL hKs hLs
    have key {A : Set X} (hA : IsCompact A) (hAs : A ⊆ s) : IsCompact ((↑) ⁻¹' A : Set s) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hA fun x hx ↦ ⟨⟨x, hAs hx⟩, rfl⟩
    refine (h.finite_disjoint_inter_image (key hK hKs) (key hL hLs)).subset ?_
    rintro g ⟨_, ⟨x, hx, rfl⟩, hgx⟩
    exact ⟨g • ⟨x, hKs hx⟩, ⟨⟨x, hKs hx⟩, hx, rfl⟩, by rwa [Set.mem_preimage, SetLike.val_smul]⟩
  · refine fun h ↦ ⟨fun {K L} hK hL ↦ ?_⟩
    refine (h _ _ (hK.image continuous_subtypeVal) (hL.image continuous_subtypeVal)
      (Subtype.coe_image_subset _ K) (Subtype.coe_image_subset _ L)).subset ?_
    rintro g ⟨_, ⟨x, hx, rfl⟩, hgx⟩
    exact ⟨g • (x : X), ⟨x, ⟨x, hx, rfl⟩, rfl⟩, ⟨g • x, hgx, SetLike.val_smul s g x⟩⟩

namespace TauCeti

open scoped Pointwise in
/-- If `x ↦ g⁻¹ • x` is continuous and `H` acts properly discontinuously, then its conjugate
`H'` by `g` acts properly discontinuously. Indeed,
`g k g⁻¹` moves `K` to meet `L` exactly when `k` moves `g⁻¹ • K` to meet `g⁻¹ • L`. -/
theorem properlyDiscontinuousSMul_of_conjAct_smul_eq {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] {H H' : Subgroup G} {g : G}
    [ProperlyDiscontinuousSMul H X] (h : ConjAct.toConjAct g • H = H')
    (hg : Continuous fun x : X ↦ g⁻¹ • x) :
    ProperlyDiscontinuousSMul H' X := by
  subst h
  exact MulActionHom.properlyDiscontinuousSMul
    (Subgroup.equivSMul (ConjAct.toConjAct g) H).symm.injective
    ⟨(g⁻¹ • ·), fun k x ↦ by
      obtain ⟨a, rfl⟩ := (Subgroup.equivSMul (ConjAct.toConjAct g) H).surjective k
      simp [Subgroup.smul_def, ConjAct.toConjAct_smul, mul_smul]⟩
    hg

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

/-- Under a properly discontinuous action, only finitely many scalars move a given point into a
given compact set. -/
@[to_additive
/-- Under a properly discontinuous additive action, only finitely many elements of the acting type
move a given point into a given compact set. -/]
theorem _root_.ProperlyDiscontinuousSMul.finite_setOf_smul_mem {Γ T : Type*} [TopologicalSpace T]
    [SMul Γ T] [ProperlyDiscontinuousSMul Γ T] {K : Set T} (hK : IsCompact K) (x : T) :
    {γ : Γ | γ • x ∈ K}.Finite :=
  (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (isCompact_singleton (x := x)) hK).subset
    fun γ hγ ↦ ⟨γ • x, Set.mem_image_of_mem _ (Set.mem_singleton x), hγ⟩

/-- A type acting properly discontinuously is finite if some orbit stays in a compact set. -/
@[to_additive
/-- A type with a properly discontinuous additive action is finite if some orbit stays in a compact
set. -/]
theorem _root_.ProperlyDiscontinuousSMul.finite_of_forall_smul_mem {Γ T : Type*}
    [TopologicalSpace T] [SMul Γ T] [ProperlyDiscontinuousSMul Γ T] {K : Set T} (hK : IsCompact K)
    {x : T} (hx : ∀ γ : Γ, γ • x ∈ K) : Finite Γ :=
  Set.finite_univ_iff.1 <|
    (ProperlyDiscontinuousSMul.finite_setOf_smul_mem hK x).subset fun γ _ ↦ hx γ

open Set in
/-- **A properly discontinuous scalar family on a nonempty σ-compact space is countable.**
Each element carries a chosen point `x₀` into one of countably many compact sets `Kₙ`, and only
finitely many elements move `x₀` into a given `Kₙ`. -/
@[to_additive
/-- **A properly discontinuous additive scalar family on a nonempty σ-compact space is
countable.** -/]
theorem countable_of_properlyDiscontinuousSMul (G : Type*) {T : Type*} [TopologicalSpace T]
    [SMul G T] [ProperlyDiscontinuousSMul G T] [SigmaCompactSpace T]
    [Nonempty T] : Countable G := by
  obtain ⟨x₀⟩ := ‹Nonempty T›
  refine countable_univ_iff.mp <| (countable_iUnion fun n ↦
    (ProperlyDiscontinuousSMul.finite_setOf_smul_mem (Γ := G)
      (isCompact_compactCovering T n) x₀).countable).mono fun g _ ↦ ?_
  obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_compactCovering T ▸ mem_univ (g • x₀))
  exact mem_iUnion.mpr ⟨n, hn⟩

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

open scoped Topology in
/-- **Invariant neighbourhoods from small orbits.** Let a group act by homeomorphisms. If the orbits
of all points near `x` lie in `s`, then `x` has an invariant open neighbourhood contained in `s`:
the interior of the set of points whose orbit lies in `s`. For a jointly continuous action of a
compact monoid see `TauCeti.exists_isOpen_forall_smul_mem_subset` above. -/
theorem exists_isOpen_forall_smul_mem_subset_of_eventually {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] {x : X} {s : Set X}
    (hs : ∀ᶠ y in 𝓝 x, ∀ g : G, g • y ∈ s) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ (∀ g : G, ∀ y ∈ W, g • y ∈ W) ∧ W ⊆ s := by
  refine ⟨interior {y | ∀ g : G, g • y ∈ s}, isOpen_interior, mem_interior_iff_mem_nhds.2 hs,
    fun g y hy ↦ ?_, fun y hy ↦ by simpa using interior_subset hy 1⟩
  rw [mem_interior_iff_mem_nhds] at hy ⊢
  have h := (continuous_const_smul g⁻¹).continuousAt (x := g • y)
  rw [ContinuousAt, inv_smul_smul] at h
  filter_upwards [h hy] with z hz k
  simpa [mul_smul] using hz (k * g)

end TauCeti
