/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Irreducible
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Topology.PathComponent
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Connected.CardComponents
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Clopen
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Connected.Basic

/-!
# Connected components

This file records general topological properties of connected components, and of the quotient of a
space by them.

## Main declarations

* `TauCeti.preconnectedSpace_iff_subsingleton_connectedComponents`: a space is preconnected
  exactly when it has at most one connected component.
* `ConnectedComponents.carrierIn`: the ambient carrier of a connected component of a subtype,
  together with its characterization, connectedness, and partition properties.
* `IsOpen.isOpen_carrierIn`, `IsOpen.frontier_carrierIn_subset`,
  `IsOpen.countable_connectedComponents`: in a locally connected space, the components of an open
  set are open, have frontier in the frontier of the set, and are countably many if the space is
  separable.
* `IsOpen.tsum_tsum_frontier_carrierIn_le`: if the components of an open set have pairwise
  disjoint closures, a sum over the frontier of the set bounds the sums over their frontiers.
* `TauCeti.finite_connectedComponents_iff_finite_image_connectedComponentIn`: a subspace has
  finitely many components exactly when there are finitely many distinct ambient carriers.

* `TauCeti.finite_connectedComponents_of_isPreconnected_of_iUnion_eq`: the union of finitely
  many preconnected sets has finitely many connected components.
* `ConnectedComponents.instMulActionOfContinuousConstSMul`: an action by continuous maps descends
  to connected components.
* `ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq`: points of a set lie in the same
  connected component of the subspace exactly when they have the same component in the set.
* `IsClopen.preimage_image_connectedComponentsMk`, `IsClopen.image_connectedComponentsMk`: a clopen
  set is saturated for the connected-components equivalence relation and has clopen image in
  `ConnectedComponents X`.
* `ConnectedComponents.clopensEquiv`: the clopen subsets of the space of connected components
  correspond to the clopen subsets of the space, by taking preimages.
* `ConnectedComponents.opens`: in a locally connected space, the connected component indexed by a
  point of the quotient, as an open set; these open sets are connected and partition the space.
* `IsPreconnected.eq_connectedComponent_of_isClopen`: a preconnected clopen set is the connected
  component of each of its points.
* `Homeomorph.image_connectedComponent`: a homeomorphism maps a connected component onto
  the connected component of the image point, and `Homeomorph.connectedComponentsCongr`: so it
  induces a homeomorphism of the spaces of connected components.
* `TauCeti.frontier_connectedComponentIn_subset_compl_interior` and
  `TauCeti.frontier_connectedComponentIn_subset_compl`: in a locally connected space, a connected
  component of a set has its frontier outside the interior of that set (hence in the complement of
  an open set).
* `TauCeti.encard_range_connectedComponentIn_le`: if every component of a set meets `A`, the
  number of distinct nonempty components is at most the cardinality of `A`.
* `TauCeti.frontier_connectedComponentIn_sdiff_subset_compl_interior_union_closure`,
  `TauCeti.frontier_connectedComponentIn_sdiff_subset_closure`,
  `IsOpen.frontier_connectedComponentIn_sdiff_subset_closure`, and
  `IsClosed.frontier_connectedComponentIn_sdiff_subset`: a connected component of `Ω \ K` has its
  frontier in `(interior Ω)ᶜ ∪ closure K` (hence in `closure K`, or in `K` for closed `K`, when
  its frontier lies in `interior Ω`).
* `IsOpen.exists_subset_forall_connectedComponentIn_inter_nonempty`: in a locally connected
  space, an open set `U ⊇ K` contains an open neighbourhood `U'` of `K` all of whose
  connected components meet `K`.
* `IsOpen.joinedIn_of_mem_connectedComponentIn`: in a locally path-connected space, a point of an
  open set is joined to each point of its component by a path inside that component.
* `IsPreconnected.connectedComponentIn_eq_of_closure_inter_subset`: a preconnected set which is
  closed in a set `F` and is the part of `F` in an open set is the connected component in `F` of
  each of its points.
* `Continuous.range_eq_connectedComponentIn_of_eq_inter`: a continuous image of a compact
  preconnected space that is relatively open in a set is a connected component of that set.
* `IsPreconnected.subset_connectedComponentIn_of_inter_closure_subset`: a preconnected set through
  a point of an open set `U` lies in the component of that point in `U`, as soon as it meets the
  closure of that component only inside `U`.
* `IsPreconnected.exists_mem_inter_closure_connectedComponentIn_sdiff`: a component of `U \ S`
  that is not all of a preconnected `U` has closure meeting `S ∩ U`.
* `Set.closure_connectedComponentIn_inter_self`: a component is closed relative to its set.
* `TauCeti.connectedComponent_eq_or_eq_of_forall_isClopen`: two points meeting every nonempty
  clopen set represent all connected components.
* `IsClosed.connectedComponentIn`: a connected component of a closed set is closed.
* `TauCeti.exists_isClopen_between_connectedComponent`: in a compact Hausdorff space, a clopen set
  sits between the connected component of a point and any open set containing it.
* `IsClosed.exists_isOpen_isCompact_closure_disjoint_frontier`: in a locally compact Hausdorff
  space, a compact connected component of a closed set `F` has an open neighbourhood with compact
  closure whose frontier misses `F`.
* `Continuous.exists_isOpen_forall_isCompact_inter_preimage_singleton`: in a locally compact
  Hausdorff space, a compact connected component of a level of a continuous map has an open
  neighbourhood meeting every level in a compact set.
* `Topology.IsInducing.image_connectedComponentIn_preimage`: a connected component of `F`
  contained in the range of an inducing map `f` is the image of the connected component of the
  preimage of `F`, for instance in a subspace containing it.
* `Topology.IsInducing.preimage_connectedComponentIn`: for an inducing map into `F` whose range
  contains the connected component of `F` through `f y`, that component pulls back to the connected
  component of `y`.
* `TauCeti.isClopen_connectedComponentIn_compl`: a component of `X \ K` that starts outside a
  neighbourhood `L` of `K` and misses its frontier is clopen.
* `TauCeti.connectedComponentIn_compl_inter_frontier_nonempty`: in a preconnected, locally
  connected Hausdorff space, a component of `X \ L` with noncompact closure crosses the frontier of
  every compact neighbourhood of a nonempty closed `L`.
* `TauCeti.exists_finset_connectedComponentIn_compl_eq`: only finitely many components of `X \ K`
  cross the frontier of a compact neighbourhood of a closed set `K`.
* `Set.Nonempty.exists_mem_closure_connectedComponentIn_compl_inter_frontier`: in a preconnected,
  locally connected space, the closure of a complementary component of a nonempty set meets the
  frontier of the set.
* `IsPreconnected.union_connectedComponentIn_compl`: in a preconnected, locally connected space, a
  preconnected set together with a complementary component is preconnected.
* `TauCeti.connectedComponentIn_eq_of_lt`: a preconnected set on which a function stays on one
  side of a value it never takes is a connected component.
* `TauCeti.connectedComponentIn_compl_Icc_eq_Ioi`, `TauCeti.connectedComponentIn_compl_Icc_eq_Iio`:
  the components of the complement of a closed interval are the two open half-lines.
* `TauCeti.isPreconnected_compl_of_isPreconnected_frontier`: in a preconnected space, an open set
  with preconnected frontier has preconnected complement.
* `TauCeti.isPreconnected_compl_of_isDiscrete`: removing from a preconnected space a closed
  discrete set, each point of which has small connected punctured neighbourhoods, leaves it
  preconnected.
* `IsPreconnected.sdiff_of_isDiscrete`: relative version for removing a relatively closed discrete
  set from a preconnected subset `U`.
* `TauCeti.instT1SpaceConnectedComponents`: the connected-components quotient of any topological
  space is a T1 space.
* `TauCeti.connectedComponentsSigmaHomeomorph`: a space whose connected components form a
  discrete space, for example a locally connected space, is homeomorphic to the disjoint union of
  its connected components.
* `TauCeti.finite_connectedComponents_of_finite_irreducibleComponents`: finiteness of the
  irreducible components implies finiteness of the connected components.
* `Continuous.finite_connectedComponents_of_surjective`: a continuous surjection preserves
  finiteness of the connected-component quotient.
* `IsClopen.finite_connectedComponents`: a clopen subspace of a space with finitely many
  connected components has finitely many connected components.
* `TauCeti.natCard_connectedComponents_eq_of_iUnion_eq_univ`: a space covered by finitely many
  pairwise disjoint closed connected sets has exactly as many connected components as sets.
* `TauCeti.connectedComponentIn_eq_of_natCard_eq_two`: if a set with exactly two connected
  components is split into two disjoint nonempty open sets, these are its components.
* `IsPreconnected.connectedComponentIn_union_eq_left`: a preconnected open set `u`, separated by a
  disjoint open set `v`, is a connected component of `u ∪ v`.
* `IsPreconnected.connectedComponentIn_iUnion_eq`: a preconnected member of a pairwise disjoint
  family of open sets is a connected component of their union.
* `ConnectedComponents.equivOfIsOpenOfIsConnected`: the connected components of a union of
  pairwise disjoint open connected sets are indexed by these sets.
* `TauCeti.locallyFinite_connectedComponentIn_iff`: the distinct nonempty connected components of
  `s` are locally finite if and only if every point has a neighborhood meeting only finitely many
  components.
* `LocallyFinite.finite_image_connectedComponentIn_of_isCompact`: if the distinct nonempty
  connected components of `s` are locally finite, only finitely many meet any compact set.
* `Set.Finite.isOpen_preimage_connectedComponentIn_inter`,
  `Set.Finite.connectedComponentIn_inter_mem_nhdsWithin`: when `s ∩ U` has finitely many connected
  components, each component is relatively open in `s` (for open `U`) and belongs to `𝓝[s] x` (for
  `U ∈ 𝓝 x`).

## Attribution

The `mk_eq_mk_iff_mem_connectedComponentIn`, `carrierIn`, and `subset_carrierIn` material is
adapted from `Mei/Topology/Connected/Adjacency.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), at
`9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0).
Original copyright (c) 2026 Mei contributors; original author: Codex.

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`):
`finite_connectedComponents_of_isPreconnected_of_iUnion_eq`.
-/

public section

open Function Set Topology

universe u

variable {X : Type u} [TopologicalSpace X]

namespace ConnectedComponents

variable {G X : Type*} [Monoid G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- An action by continuous maps induces an action on connected components. -/
noncomputable instance instMulActionOfContinuousConstSMul :
    MulAction G (ConnectedComponents X) where
  smul g := (continuous_const_smul g : Continuous (fun x : X ↦ g • x)).connectedComponentsMap
  one_smul x := by
    obtain ⟨x, rfl⟩ := surjective_coe x
    exact congrArg ConnectedComponents.mk (one_smul G x)
  mul_smul g h x := by
    obtain ⟨x, rfl⟩ := surjective_coe x
    exact congrArg ConnectedComponents.mk (mul_smul g h x)

/-- The action on components sends the component of a point to that of its translate. -/
@[simp]
theorem smul_mk (g : G) (x : X) :
    g • ConnectedComponents.mk x = ConnectedComponents.mk (g • x) := (rfl)

/-- Each fixed element still acts continuously on the quotient space of components. -/
instance : ContinuousConstSMul G (ConnectedComponents X) where
  continuous_const_smul g :=
    (continuous_const_smul g : Continuous (fun x : X ↦ g • x)).connectedComponentsMap_continuous

end ConnectedComponents

namespace ConnectedComponents

/-- Two points of a set `F` define the same connected component of the subspace `F` exactly when
they have the same connected component in `F`. -/
theorem coe_eq_coe_iff_connectedComponentIn_eq {F : Set X} {a b : X} (ha : a ∈ F) (hb : b ∈ F) :
    ((⟨a, ha⟩ : F) : ConnectedComponents F) = (⟨b, hb⟩ : F) ↔
      connectedComponentIn F a = connectedComponentIn F b := by
  rw [connectedComponentIn_eq_image ha, connectedComponentIn_eq_image hb,
    Subtype.val_injective.image_injective.eq_iff, coe_eq_coe]

/-- Two points of a set represent the same connected component exactly when the first point lies
in the connected component of the second in `F`. -/
theorem mk_eq_mk_iff_mem_connectedComponentIn {F : Set X} {x y : F} :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      x.val ∈ connectedComponentIn F y.val := by
  rw [connectedComponentIn_eq_image y.property, Subtype.val_injective.mem_set_image, coe_eq_coe']

section Carrier

variable {s : Set X}

/-- The ambient carrier of a connected component of a subset. -/
def carrierIn (c : ConnectedComponents s) : Set X :=
  Subtype.val '' {x : s | ConnectedComponents.mk x = c}

/-- The ambient carrier is the ambient image of the quotient fibre. -/
theorem carrierIn_def (c : ConnectedComponents s) :
    c.carrierIn = Subtype.val '' {x : s | ConnectedComponents.mk x = c} := (rfl)

/-- A point belongs to a component's ambient carrier exactly when it lies in
the subset and represents that component. -/
theorem mem_carrierIn_iff {c : ConnectedComponents s} {x : X} :
    x ∈ c.carrierIn ↔ ∃ hx : x ∈ s, ConnectedComponents.mk ⟨x, hx⟩ = c := by
  rw [carrierIn, Subtype.coe_image]
  rfl

/-- At a represented component the carrier is the actual `connectedComponentIn`. -/
@[simp, grind =]
theorem carrierIn_mk (x : s) :
    (ConnectedComponents.mk x).carrierIn = connectedComponentIn s x.val := by
  rw [carrierIn, connectedComponentIn_eq_image x.property,
    ← connectedComponents_preimage_singleton]
  rfl

/-- A component's ambient carrier lies in its defining subset. -/
theorem carrierIn_subset (c : ConnectedComponents s) : c.carrierIn ⊆ s := by
  intro x hx
  exact (mem_carrierIn_iff.mp hx).choose

/-- The ambient carrier of every connected component is nonempty. -/
theorem carrierIn_nonempty (c : ConnectedComponents s) : c.carrierIn.Nonempty := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact ⟨x.val, by rw [carrierIn_mk]; exact mem_connectedComponentIn x.property⟩

/-- The ambient carrier of a connected component is preconnected. -/
theorem isPreconnected_carrierIn (c : ConnectedComponents s) : IsPreconnected c.carrierIn := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [carrierIn_mk]
  exact isPreconnected_connectedComponentIn

/-- The ambient carrier of a connected component is connected. -/
theorem isConnected_carrierIn (c : ConnectedComponents s) : IsConnected c.carrierIn :=
  ⟨carrierIn_nonempty c, isPreconnected_carrierIn c⟩

/-- A component's ambient carrier is the connected component in `s` of any of its points. -/
theorem carrierIn_eq_connectedComponentIn {c : ConnectedComponents s} {x : X}
    (hx : x ∈ c.carrierIn) : c.carrierIn = connectedComponentIn s x := by
  obtain ⟨hx, rfl⟩ := mem_carrierIn_iff.mp hx
  exact carrierIn_mk _

/-- A point lies in the carriers of at most one connected component of a subset. -/
theorem eq_of_mem_carrierIn {c c' : ConnectedComponents s} {z : X} (hz : z ∈ c.carrierIn)
    (hz' : z ∈ c'.carrierIn) : c = c' := by
  obtain ⟨_, rfl⟩ := mem_carrierIn_iff.mp hz
  obtain ⟨_, rfl⟩ := mem_carrierIn_iff.mp hz'
  rfl

/-- Distinct connected components have distinct ambient carriers. -/
@[grind inj]
theorem carrierIn_injective : Function.Injective (@carrierIn X _ s) := by
  intro c d h
  obtain ⟨x, hx⟩ := carrierIn_nonempty c
  exact eq_of_mem_carrierIn hx (h ▸ hx)

/-- Ambient carriers are equal exactly when the components are equal. -/
@[simp]
theorem carrierIn_inj {c d : ConnectedComponents s} : c.carrierIn = d.carrierIn ↔ c = d :=
  carrierIn_injective.eq_iff

/-- Distinct connected components have disjoint ambient carriers. -/
theorem pairwise_disjoint_carrierIn :
    Pairwise (Disjoint on (carrierIn (s := s))) := by
  intro c d hcd
  exact disjoint_left.mpr fun _ hc hd => hcd (eq_of_mem_carrierIn hc hd)

/-- The ambient carriers of the connected components cover the subset. -/
@[simp]
theorem iUnion_carrierIn : (⋃ c : ConnectedComponents s, c.carrierIn) = s := by
  ext x
  simp only [mem_iUnion, mem_carrierIn_iff]
  constructor
  · rintro ⟨c, hx, -⟩
    exact hx
  · intro hx
    exact ⟨ConnectedComponents.mk ⟨x, hx⟩, hx, rfl⟩

/-- In a locally connected space, the connected components of an open set are open. -/
theorem _root_.IsOpen.isOpen_carrierIn [LocallyConnectedSpace X] (hs : IsOpen s)
    (c : ConnectedComponents s) : IsOpen c.carrierIn := by
  obtain ⟨x, rfl⟩ := surjective_coe c
  rw [carrierIn_mk]
  exact hs.connectedComponentIn

/-- In a separable locally connected space, an open set has countably many connected
components. -/
theorem _root_.IsOpen.countable_connectedComponents [LocallyConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] (hs : IsOpen s) : Countable (ConnectedComponents s) :=
  pairwise_disjoint_carrierIn.countable_of_isOpen_disjoint hs.isOpen_carrierIn carrierIn_nonempty

end Carrier

/-- A subspace has finitely many connected components exactly when its points determine
only finitely many distinct ambient component sets. -/
theorem _root_.TauCeti.finite_connectedComponents_iff_finite_image_connectedComponentIn
    {s : Set X} : Finite (ConnectedComponents s) ↔ (connectedComponentIn s '' s).Finite := by
  rw [← finite_range_iff (carrierIn_injective (s := s)),
    ← (surjective_coe (X := s)).range_comp carrierIn, image_eq_range]
  simp [Function.comp_def]

/-- A clopen subset is saturated for the connected-components equivalence relation: pulling its
image in `ConnectedComponents X` back along `ConnectedComponents.mk` recovers `s`. -/
theorem _root_.IsClopen.preimage_image_connectedComponentsMk {s : Set X} (hs : IsClopen s) :
    mk ⁻¹' (mk '' s) = s :=
  (connectedComponents_preimage_image s).trans hs.biUnion_connectedComponent_eq

/-- The image of a clopen subset under `ConnectedComponents.mk` is clopen in
`ConnectedComponents X`. -/
theorem _root_.IsClopen.image_connectedComponentsMk {s : Set X} (hs : IsClopen s) :
    IsClopen (mk '' s) :=
  isQuotientMap_coe.isClopen_preimage.mp (hs.preimage_image_connectedComponentsMk.symm ▸ hs)

open TopologicalSpace in
/-- The clopen subsets of `ConnectedComponents X` are in order-preserving bijection with the clopen
subsets of `X`, by taking preimages under the quotient map `ConnectedComponents.mk`. Its inverse
sends a clopen set to its image, a clopen set being a union of connected components. -/
def clopensEquiv : Clopens (ConnectedComponents X) ≃o Clopens X where
  toFun U := ⟨mk ⁻¹' U, U.isClopen.preimage continuous_coe⟩
  invFun V := ⟨mk '' V, V.isClopen.image_connectedComponentsMk⟩
  left_inv _ := Clopens.ext <| image_preimage_eq _ surjective_coe
  right_inv V := Clopens.ext V.isClopen.preimage_image_connectedComponentsMk
  map_rel_iff' := surjective_coe.preimage_subset_preimage_iff

open TopologicalSpace in
@[simp]
theorem coe_clopensEquiv (U : Clopens (ConnectedComponents X)) :
    (clopensEquiv U : Set X) = mk ⁻¹' U :=
  (rfl)

open TopologicalSpace in
@[simp]
theorem coe_clopensEquiv_symm (V : Clopens X) :
    (clopensEquiv.symm V : Set (ConnectedComponents X)) = mk '' V :=
  (rfl)

open TopologicalSpace in
@[simp]
theorem mem_clopensEquiv {U : Clopens (ConnectedComponents X)} {x : X} :
    x ∈ clopensEquiv U ↔ mk x ∈ U :=
  Iff.rfl

open TopologicalSpace in
/-- A point lies in a clopen set exactly when its connected component lies in the corresponding
clopen set of components. -/
@[simp]
theorem mk_mem_clopensEquiv_symm {V : Clopens X} {x : X} :
    mk x ∈ clopensEquiv.symm V ↔ x ∈ V := by
  rw [← mem_clopensEquiv, OrderIso.apply_symm_apply]

section Opens

open TopologicalSpace

variable [LocallyConnectedSpace X]

/-- In a locally connected space, the connected component indexed by `C`, as an open set. It is
the fibre of the quotient map `ConnectedComponents.mk` over `C`. -/
def opens (C : ConnectedComponents X) : Opens X :=
  ⟨ConnectedComponents.mk ⁻¹' {C}, (isOpen_discrete {C}).preimage continuous_coe⟩

@[simp]
theorem mem_opens {C : ConnectedComponents X} {x : X} :
    x ∈ C.opens ↔ ConnectedComponents.mk x = C :=
  Iff.rfl

theorem coe_opens (C : ConnectedComponents X) :
    (C.opens : Set X) = ConnectedComponents.mk ⁻¹' {C} :=
  (rfl)

/-- The open set of the component of `x` is the connected component of `x`. -/
@[simp]
theorem coe_opens_mk (x : X) :
    ((mk x : ConnectedComponents X).opens : Set X) = connectedComponent x :=
  connectedComponents_preimage_singleton

/-- Each connected component of a locally connected space is clopen. -/
theorem isClopen_opens (C : ConnectedComponents X) : IsClopen (C.opens : Set X) :=
  (isClopen_discrete {C}).preimage continuous_coe

/-- A connected component of a locally connected space, as an open subspace, is connected. -/
instance connectedSpace_opens (C : ConnectedComponents X) : ConnectedSpace C.opens := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  have h : IsConnected ((mk x : ConnectedComponents X).opens : Set X) := by
    rw [coe_opens_mk]
    exact isConnected_connectedComponent
  exact isConnected_iff_connectedSpace.1 h

/-- Distinct connected components are disjoint. -/
theorem pairwise_disjoint_opens :
    Pairwise (Disjoint on (opens : ConnectedComponents X → Opens X)) :=
  fun _ _ h ↦ Opens.coe_disjoint.mp <| disjoint_left.mpr fun _ hC hD ↦ h (hC.symm.trans hD)

/-- The connected components cover the space. -/
@[simp]
theorem iSup_opens : ⨆ C : ConnectedComponents X, C.opens = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨mk x, rfl⟩

end Opens

end ConnectedComponents

/-- Two points of a preconnected subset of `s` represent the same connected component of `s`. -/
theorem IsPreconnected.connectedComponents_mk_eq {s A : Set X} (hA : IsPreconnected A)
    (hAs : A ⊆ s) {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    ConnectedComponents.mk (⟨x, hAs hx⟩ : s) = ConnectedComponents.mk ⟨y, hAs hy⟩ :=
  ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr
    (hA.subset_connectedComponentIn hy hAs hx)

/-- A preconnected subset of `s` lies in the ambient carrier of any component of `s` containing
one of its points. -/
theorem IsPreconnected.subset_carrierIn {s A : Set X} (hA : IsPreconnected A)
    (hAs : A ⊆ s) {z : X} (hz : z ∈ A) {c : ConnectedComponents s}
    (hzc : z ∈ c.carrierIn) : A ⊆ c.carrierIn := by
  obtain ⟨hzs, rfl⟩ := ConnectedComponents.mem_carrierIn_iff.mp hzc
  rw [ConnectedComponents.carrierIn_mk]
  exact hA.subset_connectedComponentIn hz hAs

/-- A preconnected clopen set is the connected component of each of its points. -/
theorem IsPreconnected.eq_connectedComponent_of_isClopen {s : Set X} (hs : IsPreconnected s)
    (hsc : IsClopen s) {x : X} (hx : x ∈ s) : s = connectedComponent x :=
  (hs.subset_connectedComponent hx).antisymm (hsc.connectedComponent_subset hx)

namespace Homeomorph

/-- A homeomorphism maps a connected component onto the connected component of the image point. -/
@[simp]
theorem image_connectedComponent {Y : Type*} [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    e '' connectedComponent x = connectedComponent (e x) :=
  e.isQuotientMap.image_connectedComponent (fun y => by simpa using isConnected_singleton) x

/-- A homeomorphism induces a homeomorphism of the spaces of connected components. -/
noncomputable def connectedComponentsCongr {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ₜ ConnectedComponents Y :=
  e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y ↦ by
    rw [← e.image_symm, Set.image_singleton]
    exact isConnected_singleton

/-- The map underlying `Homeomorph.connectedComponentsCongr e` is the one induced by `e`. -/
@[simp]
theorem coe_connectedComponentsCongr {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ⇑e.connectedComponentsCongr = e.continuous.connectedComponentsMap := (rfl)

/-- `Homeomorph.connectedComponentsCongr e` sends the component of `x` to that of `e x`. -/
theorem connectedComponentsCongr_mk {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    e.connectedComponentsCongr (ConnectedComponents.mk x) = ConnectedComponents.mk (e x) := (rfl)

/-- The inverse of `Homeomorph.connectedComponentsCongr e` is induced by `e.symm`. -/
@[simp]
theorem connectedComponentsCongr_symm {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    e.connectedComponentsCongr.symm = e.symm.connectedComponentsCongr :=
  Homeomorph.ext <| ConnectedComponents.surjective_coe.forall.2 fun y ↦ by simp [symm_apply_eq]

end Homeomorph

namespace TauCeti

/-- **A space is preconnected exactly when it has at most one connected component.** -/
theorem preconnectedSpace_iff_subsingleton_connectedComponents :
    PreconnectedSpace X ↔ Subsingleton (ConnectedComponents X) := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ preconnectedSpace_iff_connectedComponent.mpr
    fun x ↦ eq_univ_of_forall fun y ↦ ?_⟩
  exact ConnectedComponents.coe_eq_coe'.mp (Subsingleton.elim (y : ConnectedComponents X) x)

/-- Restricting a connected component to a set covered by preconnected pieces selects exactly
those pieces contained in the component. The pieces need not be disjoint. -/
theorem connectedComponentIn_inter_eq_sUnion {s U : Set X} {𝒞 : Set (Set X)}
    (hc : ∀ t ∈ 𝒞, IsPreconnected t) (hcover : ⋃₀ 𝒞 = s ∩ U) (x : X) :
    connectedComponentIn s x ∩ U = ⋃₀ {t ∈ 𝒞 | t ⊆ connectedComponentIn s x} := by
  have hsub {t : Set X} (ht : t ∈ 𝒞) : t ⊆ s ∩ U :=
    hcover ▸ subset_sUnion_of_mem ht
  apply Subset.antisymm
  · intro y hy
    have hy' : y ∈ s ∩ U := ⟨connectedComponentIn_subset s x hy.1, hy.2⟩
    obtain ⟨t, ht, hyt⟩ := mem_sUnion.1 (hcover.symm ▸ hy')
    refine mem_sUnion.2 ⟨t, ⟨ht, ?_⟩, hyt⟩
    rw [connectedComponentIn_eq hy.1]
    exact (hc t ht).subset_connectedComponentIn hyt ((hsub ht).trans inter_subset_left)
  · rintro y ⟨t, ⟨ht, htc⟩, hyt⟩
    exact ⟨htc hyt, (hsub ht hyt).2⟩

/-- A finite cover by preconnected sets meets only finitely many components of any containing
set. No openness or disjointness of the covering sets is required. -/
theorem _root_.Set.Finite.image_connectedComponentIn_sUnion {s : Set X} {𝒞 : Set (Set X)}
    (h𝒞 : 𝒞.Finite) (hc : ∀ t ∈ 𝒞, IsPreconnected t) (hsub : ⋃₀ 𝒞 ⊆ s) :
    (connectedComponentIn s '' ⋃₀ 𝒞).Finite := by
  rw [sUnion_eq_biUnion, image_iUnion₂]
  refine h𝒞.biUnion fun t ht ↦ Set.Subsingleton.finite ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hts : t ⊆ s := (subset_sUnion_of_mem ht).trans hsub
  exact connectedComponentIn_eq ((hc t ht).subset_connectedComponentIn hx hts hy)

/-- **The frontier of a connected component of a set misses its interior.** In a locally connected
space, no frontier point of `connectedComponentIn F x` lies in `interior F`. -/
theorem frontier_connectedComponentIn_subset_compl_interior [LocallyConnectedSpace X] {F : Set X}
    (x : X) : frontier (connectedComponentIn F x) ⊆ (interior F)ᶜ := by
  intro y hy hyF
  obtain ⟨V, ⟨hVo, hyV, hVc⟩, hVF⟩ :=
    (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp (isOpen_interior.mem_nhds hyF)
  obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hy.1 V hVo hyV
  have hVsub : V ⊆ connectedComponentIn F x := by
    rw [connectedComponentIn_eq hzC]
    exact hVc.isPreconnected.subset_connectedComponentIn hzV (hVF.trans interior_subset)
  exact hy.2 (hVo.subset_interior_iff.mpr hVsub hyV)

/-- **The frontier of a connected component of an open set misses the set.** Equivalently,
`frontier (connectedComponentIn F x) ∩ F = ∅`: the component is clopen in `F`. -/
theorem frontier_connectedComponentIn_subset_compl [LocallyConnectedSpace X] {F : Set X}
    (hF : IsOpen F) (x : X) : frontier (connectedComponentIn F x) ⊆ Fᶜ := by
  simpa only [hF.interior_eq] using frontier_connectedComponentIn_subset_compl_interior (F := F) x

/-- In a locally connected space, the frontier of a connected component of an open set lies in the
frontier of the set. -/
theorem _root_.IsOpen.frontier_carrierIn_subset [LocallyConnectedSpace X] {s : Set X}
    (hs : IsOpen s) (c : ConnectedComponents s) : frontier c.carrierIn ⊆ frontier s := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [ConnectedComponents.carrierIn_mk, hs.frontier_eq]
  exact fun t ht => ⟨closure_mono (connectedComponentIn_subset _ _) ht.1,
    frontier_connectedComponentIn_subset_compl hs x ht⟩

/-- If distinct connected components of an open set `s` have disjoint closures, then the sum of `f`
over the frontier of `s` is at least the sum, over the components, of the sums over their
frontiers. -/
theorem _root_.IsOpen.tsum_tsum_frontier_carrierIn_le [LocallyConnectedSpace X] {s : Set X}
    {α : Type*} [AddCommMonoid α] [CompleteLattice α] [CanonicallyOrderedAdd α]
    [TopologicalSpace α] [SupConvergenceClass α] [T3Space α] [ContinuousAdd α]
    [IsOrderedAddMonoid α] [OrderClosedTopology α] (hs : IsOpen s)
    (hd : Pairwise fun c d : ConnectedComponents s =>
      Disjoint (closure c.carrierIn) (closure d.carrierIn)) (f : X → α) :
    ∑' c : ConnectedComponents s, ∑' t : frontier c.carrierIn, f t ≤ ∑' t : frontier s, f t := by
  rw [← tsum_iUnion fun c _ d _ hcd =>
    (hd hcd).mono frontier_subset_closure frontier_subset_closure]
  exact tsum_mono_subtype f (iUnion_subset hs.frontier_carrierIn_subset)

/-- If every connected component of `S` meets `A`, then the number of distinct nonempty
connected components of `S` is at most the cardinality of `A`. -/
theorem encard_range_connectedComponentIn_le {S A : Set X}
    (hmeet : ∀ z ∈ S, (connectedComponentIn S z ∩ A).Nonempty) :
    (range fun z : S ↦ connectedComponentIn S z).encard ≤ A.encard := by
  have hsub : (range fun z : S ↦ connectedComponentIn S z) ⊆ connectedComponentIn S '' A := by
    rintro _ ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨a, ha, haA⟩ := hmeet z hz
    exact ⟨a, haA, (connectedComponentIn_eq ha).symm⟩
  exact (encard_le_encard hsub).trans (encard_image_le _ _)

/-- In a locally connected space, the frontier of a component in the complement of a set lies
in that set's frontier. -/
theorem frontier_connectedComponentIn_compl_subset_frontier [LocallyConnectedSpace X] {A : Set X}
    (x : X) : frontier (connectedComponentIn Aᶜ x) ⊆ frontier A := by
  intro y hy
  refine ⟨?_, ?_⟩
  · simpa only [interior_compl, compl_compl] using
      frontier_connectedComponentIn_subset_compl_interior (F := Aᶜ) x hy
  · simpa only [closure_compl, mem_compl_iff] using
      closure_mono (connectedComponentIn_subset Aᶜ x) (frontier_subset_closure hy)

/-- A complementary component of a nonempty set in a preconnected space has nonempty frontier. -/
theorem nonempty_frontier_connectedComponentIn_compl [PreconnectedSpace X] {A : Set X}
    (hA : A.Nonempty) {x : X} (hx : x ∈ Aᶜ) : (frontier (connectedComponentIn Aᶜ x)).Nonempty := by
  refine nonempty_frontier_iff.mpr ⟨⟨x, mem_connectedComponentIn hx⟩, ?_⟩
  intro heq
  obtain ⟨a, ha⟩ := hA
  exact connectedComponentIn_subset Aᶜ x (heq.symm ▸ mem_univ a) ha

/-- The closure of a connected component in a set meets that set exactly in the component. -/
@[simp]
theorem _root_.Set.closure_connectedComponentIn_inter_self (s : Set X) (x : X) :
    closure (connectedComponentIn s x) ∩ s = connectedComponentIn s x := by
  by_cases hx : x ∈ s
  · refine Subset.antisymm (fun y hy ↦ ?_)
      (subset_inter subset_closure (connectedComponentIn_subset s x))
    have hcc : (⟨y, hy.2⟩ : s) ∈ closure (connectedComponent (⟨x, hx⟩ : s)) := by
      rw [closure_subtype, ← connectedComponentIn_eq_image hx]
      exact hy.1
    rw [connectedComponentIn_eq_image hx]
    exact ⟨⟨y, hy.2⟩, isClosed_connectedComponent.closure_subset hcc, rfl⟩
  · simp [connectedComponentIn_eq_empty hx]

/-- The closure of a complementary component of a nonempty set in a preconnected, locally connected
space meets the frontier of the set. -/
theorem _root_.Set.Nonempty.exists_mem_closure_connectedComponentIn_compl_inter_frontier
    [LocallyConnectedSpace X] [PreconnectedSpace X] {K : Set X} (hK : K.Nonempty) {y : X}
    (hy : y ∈ Kᶜ) :
    ∃ a, a ∈ closure (connectedComponentIn Kᶜ y) ∩ frontier K := by
  obtain ⟨a, ha⟩ := nonempty_frontier_connectedComponentIn_compl hK hy
  exact ⟨a, frontier_subset_closure ha,
    frontier_connectedComponentIn_compl_subset_frontier (A := K) y ha⟩

/-- In a preconnected, locally connected space, a preconnected set together with any complementary
component is preconnected. -/
theorem _root_.IsPreconnected.union_connectedComponentIn_compl [LocallyConnectedSpace X]
    [PreconnectedSpace X] {K : Set X} (hKpre : IsPreconnected K) (y : X) :
    IsPreconnected (K ∪ connectedComponentIn Kᶜ y) := by
  by_cases hyK : y ∈ K
  · rw [connectedComponentIn_eq_empty (by simpa using hyK), union_empty]
    exact hKpre
  by_cases hKne : K.Nonempty
  · obtain ⟨a, haCl, haFrontK⟩ :=
      hKne.exists_mem_closure_connectedComponentIn_compl_inter_frontier hyK
    have haKU : a ∈ K ∪ connectedComponentIn Kᶜ y := by
      by_cases haK : a ∈ K
      · exact Or.inl haK
      · exact Or.inr ((Set.closure_connectedComponentIn_inter_self Kᶜ y).subset
          ⟨haCl, by simpa using haK⟩)
    have hKa : IsPreconnected (insert a K) :=
      hKpre.subset_closure (subset_insert a K)
        (insert_subset (frontier_subset_closure haFrontK) subset_closure)
    have h := hKa.union_of_mem_of_mem_closure isPreconnected_connectedComponentIn
      (mem_insert_iff.mpr (Or.inl rfl)) haCl
    rwa [insert_union, insert_eq_of_mem haKU] at h
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    simpa [connectedComponentIn_univ] using isPreconnected_univ

/-- A component of a larger set contained in a smaller set is a component of the smaller set. -/
theorem connectedComponentIn_eq_of_mem_of_subset {S T : Set X} {x y : X}
    (hST : S ⊆ T) (hx : x ∈ connectedComponentIn T y) (hC : connectedComponentIn T y ⊆ S) :
    connectedComponentIn S x = connectedComponentIn T y := by
  refine Subset.antisymm ?_ (isPreconnected_connectedComponentIn.subset_connectedComponentIn hx hC)
  rw [connectedComponentIn_eq hx]
  exact connectedComponentIn_mono x hST

/-- In a locally connected space, the frontier of a connected component of `Ω \ K` lies in
`(interior Ω)ᶜ ∪ closure K`. -/
theorem frontier_connectedComponentIn_sdiff_subset_compl_interior_union_closure
    [LocallyConnectedSpace X] {Ω K : Set X} (x : X) :
    frontier (connectedComponentIn (Ω \ K) x) ⊆ (interior Ω)ᶜ ∪ closure K := by
  have h := frontier_connectedComponentIn_subset_compl_interior (F := Ω \ K) x
  rwa [sdiff_eq, interior_inter, interior_compl, compl_inter, compl_compl] at h

/-- In a locally connected space, if the frontier of a connected component of `Ω \ K` lies in
`interior Ω`, then it lies in `closure K`. -/
theorem frontier_connectedComponentIn_sdiff_subset_closure [LocallyConnectedSpace X] {Ω K : Set X}
    {x : X} (hfr : frontier (connectedComponentIn (Ω \ K) x) ⊆ interior Ω) :
    frontier (connectedComponentIn (Ω \ K) x) ⊆ closure K := fun _ hy ↦
  (frontier_connectedComponentIn_sdiff_subset_compl_interior_union_closure x hy).resolve_left
    (not_not.mpr (hfr hy))

/-- If the connected component of `x` in `Ω \ K` has closure contained in an open set `Ω` of a
locally connected space, then its frontier lies in `closure K`. -/
theorem _root_.IsOpen.frontier_connectedComponentIn_sdiff_subset_closure [LocallyConnectedSpace X]
    {Ω K : Set X} (hΩ : IsOpen Ω) {x : X} (hcl : closure (connectedComponentIn (Ω \ K) x) ⊆ Ω) :
    frontier (connectedComponentIn (Ω \ K) x) ⊆ closure K :=
  TauCeti.frontier_connectedComponentIn_sdiff_subset_closure
    (frontier_subset_closure.trans (hΩ.interior_eq.symm ▸ hcl))

/-- For a closed set `K` in a locally connected space, if the frontier of a connected component of
`Ω \ K` lies in `interior Ω`, then it lies in `K`. -/
theorem _root_.IsClosed.frontier_connectedComponentIn_sdiff_subset [LocallyConnectedSpace X]
    {Ω K : Set X} (hK : IsClosed K) {x : X}
    (hfr : frontier (connectedComponentIn (Ω \ K) x) ⊆ interior Ω) :
    frontier (connectedComponentIn (Ω \ K) x) ⊆ K :=
  (frontier_connectedComponentIn_sdiff_subset_closure hfr).trans hK.closure_subset

/-- In a locally connected space, every open set `U` containing `K` has an open subset
`U' ⊆ U` containing `K`, each of whose connected components meets `K`. -/
theorem _root_.IsOpen.exists_subset_forall_connectedComponentIn_inter_nonempty
    [LocallyConnectedSpace X] {K U : Set X} (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ U' ⊆ U, IsOpen U' ∧ K ⊆ U' ∧ ∀ x ∈ U', (connectedComponentIn U' x ∩ K).Nonempty := by
  refine ⟨⋃ y ∈ K, connectedComponentIn U y,
    iUnion₂_subset fun y _ => connectedComponentIn_subset U y,
    isOpen_biUnion fun y _ => hU.connectedComponentIn,
    fun y hy => mem_biUnion hy (mem_connectedComponentIn (hKU hy)), fun x hx => ?_⟩
  obtain ⟨y, hyK, hxy⟩ := mem_iUnion₂.1 hx
  -- The component of `y` in `U` is a preconnected subset of the union through `x`.
  exact ⟨y, isPreconnected_connectedComponentIn.subset_connectedComponentIn hxy
    (subset_biUnion_of_mem (u := fun y => connectedComponentIn U y) hyK)
    (mem_connectedComponentIn (hKU hyK)), hyK⟩

/-- **Points of a component of an open set are joined inside it.** In a locally path-connected
space, the connected component of `x` in an open set `U` is open and connected, hence path
connected, so it joins `x` to each of its points. -/
theorem _root_.IsOpen.joinedIn_of_mem_connectedComponentIn [LocallyPathConnectedSpace X]
    {U : Set X} (hU : IsOpen U) {x y : X} (hy : y ∈ connectedComponentIn U x) :
    JoinedIn (connectedComponentIn U x) x y := by
  by_cases hx : x ∈ U
  · exact (hU.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hx)).joinedIn x (mem_connectedComponentIn hx) y hy
  · simp [connectedComponentIn_eq_empty hx] at hy

/-- **Trapping a preconnected set in a component of an open set.** Let `U` be open in a locally
connected space and let `C` be the connected component of `x ∈ U` in `U`. A preconnected set `A`
through `x` lies in `C` as soon as it meets the closure of `C` only inside `U`. This weakens the
hypothesis `A ⊆ U` of `IsPreconnected.subset_connectedComponentIn`. -/
theorem _root_.IsPreconnected.subset_connectedComponentIn_of_inter_closure_subset
    [LocallyConnectedSpace X] {A U : Set X} {x : X} (hA : IsPreconnected A)
    (hU : IsOpen U) (hxA : x ∈ A) (hxU : x ∈ U)
    (h : A ∩ closure (_root_.connectedComponentIn U x) ⊆ U) :
    A ⊆ _root_.connectedComponentIn U x := by
  refine hA.subset_of_closure_inter_subset hU.connectedComponentIn
    ⟨x, hxA, mem_connectedComponentIn hxU⟩ fun y hy => ?_
  by_contra hyC
  have hfr : y ∈ frontier (_root_.connectedComponentIn U x) :=
    ⟨hy.1, by rwa [hU.connectedComponentIn.interior_eq]⟩
  exact frontier_connectedComponentIn_subset_compl hU x hfr (h ⟨hy.2, hy.1⟩)

/-- **A proper component of a cut set reaches the cut.** Let `U` be preconnected and let `U \ S`
be open in a locally connected space. If the connected component of `z` in `U \ S` misses some
point of `U`, then its closure meets `S ∩ U`. -/
theorem _root_.IsPreconnected.exists_mem_inter_closure_connectedComponentIn_sdiff
    [LocallyConnectedSpace X] {U S : Set X} {z u : X} (hU : IsPreconnected U)
    (hUS : IsOpen (U \ S)) (hz : z ∈ U \ S) (hu : u ∈ U)
    (huz : u ∉ _root_.connectedComponentIn (U \ S) z) :
    ∃ p ∈ S ∩ U, p ∈ closure (_root_.connectedComponentIn (U \ S) z) := by
  by_contra! h
  exact huz (hU.subset_connectedComponentIn_of_inter_closure_subset hUS hz.1 hz
    (fun p hp => ⟨hp.1, fun hpS => h p ⟨hpS, hp.1⟩ hp.2⟩) hu)

/-- **A relatively clopen preconnected set is a connected component.** Let `S` be a preconnected
set which is closed in a set `F` (that is, `closure S ∩ F ⊆ S`) and is the part `U ∩ F` of `F`
lying in an open set `U`. Then `S` is the connected component in `F` of each of its points. -/
theorem _root_.IsPreconnected.connectedComponentIn_eq_of_closure_inter_subset
    {F S U : Set X} {x : X} (hS : IsPreconnected S) (hx : x ∈ S) (hU : IsOpen U)
    (hUF : U ∩ F = S) (hSc : closure S ∩ F ⊆ S) :
    connectedComponentIn F x = S := by
  refine subset_antisymm (fun z hz ↦ ?_)
    (hS.subset_connectedComponentIn hx (hUF ▸ inter_subset_right))
  have hzF : z ∈ F := connectedComponentIn_subset F x hz
  -- the component meets the open sets `U` and `(closure S)ᶜ` disjointly, and meets `U` at `x`
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn U
      (closure S)ᶜ hU isClosed_closure.isOpen_compl
      (fun w hw ↦ (em (w ∈ U)).imp id fun hwU hwS ↦
        hwU (hUF ▸ hSc ⟨hwS, connectedComponentIn_subset F x hw⟩).1)
      (eq_empty_of_forall_notMem fun w ⟨hw, hwU, hwS⟩ ↦
        hwS (subset_closure (hUF ▸ ⟨hwU, connectedComponentIn_subset F x hw⟩))) with hCU | hCS
  · exact hUF ▸ ⟨hCU hz, hzF⟩
  · exact absurd (subset_closure hx) (hCS (mem_connectedComponentIn (hUF ▸ hx).2))

/-- In a Hausdorff space, a continuous image of a compact preconnected space that is
relatively open in a set is the connected component of each of its points in that set. -/
theorem _root_.Continuous.range_eq_connectedComponentIn_of_eq_inter
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [PreconnectedSpace P] [T2Space X]
    {e : P → X} (he : Continuous e) {F U : Set X} (hU : IsOpen U)
    (hrange : range e = U ∩ F) (q : P) : range e = connectedComponentIn F (e q) := by
  refine ((isPreconnected_range he).connectedComponentIn_eq_of_closure_inter_subset
    (mem_range_self q) hU hrange.symm ?_).symm
  rw [(isCompact_range he).isClosed.closure_eq]
  exact inter_subset_left

/-- If every nonempty clopen set contains one of two fixed points, every connected component
is the component of one of those points. -/
theorem connectedComponent_eq_or_eq_of_forall_isClopen (a b x : X)
    (h : ∀ s : Set X, IsClopen s → s.Nonempty → a ∈ s ∨ b ∈ s) :
    connectedComponent x = connectedComponent a ∨ connectedComponent x = connectedComponent b := by
  by_cases hc : IsPreconnected (univ : Set X)
  · let : PreconnectedSpace X := ⟨hc⟩
    simp
  obtain ⟨s, t, hs, ht, hsn, htn, hst, hstU⟩ := isClopen_univ.not_isPreconnected_iff.mp hc
  have hconn {s t : Set X} (hs : IsClopen s) (ht : IsClopen t) (htn : t.Nonempty)
      (hst : Disjoint s t) : IsPreconnected s := by
    refine hs.isPreconnected_iff.mpr fun u v hu hv hun hvn huv heq ↦ ?_
    have h₁ := h u hu hun
    have h₂ := h v hv hvn
    have h₃ := h t ht htn
    simp only [disjoint_left] at hst huv
    grind
  have hsC {y : X} (hy : y ∈ s) : connectedComponent y = s :=
    (hs.connectedComponent_subset hy).antisymm ((hconn hs ht htn hst).subset_connectedComponent hy)
  have htC {y : X} (hy : y ∈ t) : connectedComponent y = t :=
    (ht.connectedComponent_subset hy).antisymm
      ((hconn ht hs hsn hst.symm).subset_connectedComponent hy)
  have hx : x ∈ s ∪ t := hstU ▸ mem_univ x
  rcases hx with hx | hx
  · rcases h s hs hsn with ha | hb
    · exact .inl ((hsC hx).trans (hsC ha).symm)
    · exact .inr ((hsC hx).trans (hsC hb).symm)
  · rcases h t ht htn with ha | hb
    · exact .inl ((htC hx).trans (htC ha).symm)
    · exact .inr ((htC hx).trans (htC hb).symm)

/-- A connected component of a closed set is closed. -/
protected theorem _root_.IsClosed.connectedComponentIn {F : Set X} {x : X} (hF : IsClosed F) :
    IsClosed (connectedComponentIn F x) := by
  refine closure_subset_iff_isClosed.mp fun y hy => ?_
  by_cases hx : x ∈ F
  · exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset F x) hF) hy
  · rw [connectedComponentIn_eq_empty hx, closure_empty] at hy
    exact hy.elim

/-- Removing a connected component from a closed, locally connected subspace leaves a
closed set in the ambient space. -/
protected theorem _root_.IsClosed.sdiff_connectedComponentIn {D : Set X} (hD : IsClosed D)
    [LocallyConnectedSpace D] (p : X) : IsClosed (D \ connectedComponentIn D p) := by
  by_cases hp : p ∈ D
  · let pD : D := ⟨p, hp⟩
    have himage := image_compl_eq_range_sdiff_image Subtype.val_injective (connectedComponent pD)
    rw [Subtype.range_coe, ← connectedComponentIn_eq_image hp] at himage
    rw [← himage]
    exact hD.isClosedMap_subtypeVal _ isOpen_connectedComponent.isClosed_compl
  · simpa only [connectedComponentIn_eq_empty hp, sdiff_empty] using hD

/-- In a compact Hausdorff space, a clopen set sits between the connected component of a point and
any open set containing that component. -/
theorem exists_isClopen_between_connectedComponent [T2Space X] [CompactSpace X] (x : X)
    {U : Set X} (hU : IsOpen U) (h : connectedComponent x ⊆ U) :
    ∃ s : Set X, IsClopen s ∧ connectedComponent x ⊆ s ∧ s ⊆ U := by
  obtain ⟨u, hu⟩ := hU.isClosed_compl.isCompact
    |>.elim_finite_subfamily_closed (fun s : {s : Set X // IsClopen s ∧ x ∈ s} => s.val)
      (fun s => s.property.1.1) (by
        rw [← connectedComponent_eq_iInter_isClopen, disjoint_compl_left_iff_subset]
        exact h)
  have hs : IsClopen (⋂ i ∈ u, i.val) := isClopen_biInter_finset fun i _ => i.property.1
  exact ⟨_, hs, hs.connectedComponent_subset (mem_iInter₂.mpr fun i _ => i.property.2),
    disjoint_compl_left_iff_subset.mp hu⟩

/-- **A compact component of a closed set is cut out by an open set.** In a locally compact
Hausdorff space, if the connected component of `x` in a closed set `F` is compact, then it has an
open neighbourhood `V` with compact closure whose frontier misses `F`. -/
theorem _root_.IsClosed.exists_isOpen_isCompact_closure_disjoint_frontier [T2Space X]
    [LocallyCompactSpace X] {F : Set X} (hF : IsClosed F) {x : X}
    (hx : IsCompact (connectedComponentIn F x)) :
    ∃ V, IsOpen V ∧ connectedComponentIn F x ⊆ V ∧ IsCompact (closure V) ∧
      Disjoint (frontier V) F := by
  by_cases hxF : x ∈ F
  swap
  · exact ⟨∅, isOpen_empty, by simp [connectedComponentIn_eq_empty hxF], by simp, by simp⟩
  -- a compact neighbourhood `Y` of the component inside `F`, in which the component is the same
  obtain ⟨W, hWo, hQW, -, hWc⟩ :=
    exists_open_between_and_isCompact_closure hx isOpen_univ (subset_univ _)
  set Y := F ∩ closure W
  have hxY : x ∈ Y := ⟨hxF, subset_closure (hQW (mem_connectedComponentIn hxF))⟩
  have hQY : connectedComponentIn Y x = connectedComponentIn F x :=
    (connectedComponentIn_mono x inter_subset_left).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hxF)
        fun y hy => ⟨connectedComponentIn_subset _ _ hy, subset_closure (hQW hy)⟩)
  have : CompactSpace Y := isCompact_iff_compactSpace.mp (hWc.inter_left hF)
  set y : Y := ⟨x, hxY⟩
  have himage : ((↑) : Y → X) '' connectedComponent y = connectedComponentIn F x := by
    rw [← connectedComponentIn_eq_image hxY, hQY]
  -- a clopen subset `s` of `Y` around `y` already cuts the component down into `W`
  obtain ⟨s, hs, hys, hsW⟩ := exists_isClopen_between_connectedComponent y
    (hWo.preimage continuous_subtypeVal)
    fun z hz => hQW (himage ▸ mem_image_of_mem _ hz)
  obtain ⟨O, hOo, hOs⟩ := isOpen_induced_iff.mp hs.isOpen
  -- a neighbourhood `V` of the image of `s` whose closure stays in `W ∩ O`
  obtain ⟨V, hVo, hsV, hVWO, hVc⟩ := exists_open_between_and_isCompact_closure
    (hs.isClosed.isCompact.image continuous_subtypeVal) (hWo.inter hOo)
    (image_subset_iff.mpr fun z hz => ⟨hsW hz, by rw [← hOs] at hz; exact hz⟩)
  refine ⟨V, hVo, ?_, hVc, disjoint_left.mpr fun z hz hzF => ?_⟩
  · rw [← himage]
    exact (image_mono hys).trans hsV
  · -- a frontier point of `V` in `F` lies in `Y ∩ O`, hence in the image of `s ⊆ V`
    have hzWO := hVWO hz.1
    have hzs : (⟨z, hzF, subset_closure hzWO.1⟩ : Y) ∈ s := by
      rw [← hOs]
      exact hzWO.2
    exact hz.2 (by rw [hVo.interior_eq]; exact hsV ⟨_, hzs, rfl⟩)

/-- **A compact component of a level set has a neighbourhood with compact levels.** In a locally
compact Hausdorff space, if the connected component of `x` in the level `f⁻¹(f x)` of a continuous
map `f` to a Hausdorff space is compact, then it has an open neighbourhood `W` which meets every
level `f⁻¹(c)` of `f` in a compact set. -/
theorem _root_.Continuous.exists_isOpen_forall_isCompact_inter_preimage_singleton [T2Space X]
    [LocallyCompactSpace X] {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    (hf : Continuous f) {x : X} (hx : IsCompact (connectedComponentIn (f ⁻¹' {f x}) x)) :
    ∃ W, IsOpen W ∧ connectedComponentIn (f ⁻¹' {f x}) x ⊆ W ∧
      ∀ c, IsCompact (W ∩ f ⁻¹' {c}) := by
  obtain ⟨V, hVo, hLV, hVc, hVF⟩ :=
    (isClosed_singleton.preimage hf).exists_isOpen_isCompact_closure_disjoint_frontier hx
  -- the values of `f` on the frontier of `V` form a compact set that misses `f x`; removing its
  -- preimage from `V` leaves an open set whose levels are closed in the compact `closure V`
  have hK : IsCompact (f '' frontier V) :=
    (hVc.of_isClosed_subset isClosed_frontier frontier_subset_closure).image hf
  refine ⟨V ∩ f ⁻¹' (f '' frontier V)ᶜ, hVo.inter (hK.isClosed.isOpen_compl.preimage hf),
    fun y hy ↦ ⟨hLV hy, ?_⟩, fun c ↦ ?_⟩
  · rintro ⟨z, hz, hzy⟩
    exact disjoint_left.mp hVF hz (hzy.trans (connectedComponentIn_subset _ _ hy))
  by_cases hc : c ∈ f '' frontier V
  · convert isCompact_empty
    exact eq_empty_of_forall_notMem fun y h ↦ h.1.2 (by rwa [mem_singleton_iff.1 h.2])
  · -- a point of `closure V` in the level `c` is not on the frontier, so it lies in `V`
    have heq : V ∩ f ⁻¹' (f '' frontier V)ᶜ ∩ f ⁻¹' {c} = closure V ∩ f ⁻¹' {c} := by
      ext y
      refine ⟨fun h ↦ ⟨subset_closure h.1.1, h.2⟩, fun ⟨hyV, hyc⟩ ↦ ?_⟩
      have hyc' : f y = c := hyc
      have hyV' : y ∈ V := by
        by_contra h
        exact hc ⟨y, by rw [hVo.frontier_eq]; exact ⟨hyV, h⟩, hyc'⟩
      exact ⟨⟨hyV', fun ⟨z, hz, hzy⟩ ↦ hc ⟨z, hz, hzy.trans hyc'⟩⟩, hyc⟩
    rw [heq]
    exact hVc.inter_right (isClosed_singleton.preimage hf)

/-- **Connected components seen from a subspace containing them.** If the connected component of
`f y` in `F` lies in the range of an inducing map `f`, then it is the image of the connected
component of `y` in the preimage of `F`. For the inclusion of a subspace `s`, this is the connected
component of the preimage of `F` in `s`. -/
theorem _root_.Topology.IsInducing.image_connectedComponentIn_preimage {Y : Type*}
    [TopologicalSpace Y] {f : Y → X} (hf : IsInducing f) {F : Set X} {y : Y}
    (hs : connectedComponentIn F (f y) ⊆ range f) :
    f '' connectedComponentIn (f ⁻¹' F) y = connectedComponentIn F (f y) := by
  by_cases hyF : f y ∈ F
  · refine ((hf.continuous.continuousOn.image_connectedComponentIn_subset
      (mem_preimage.2 hyF)).trans
        (connectedComponentIn_mono _ (image_preimage_subset _ _))).antisymm ?_
    -- the component in `F` is preconnected in `Y`, so it lies in the component of the preimage
    have hpre : IsPreconnected (f ⁻¹' connectedComponentIn F (f y)) :=
      hf.isPreconnected_image.mp (by
        rw [image_preimage_eq_of_subset hs]
        exact isPreconnected_connectedComponentIn)
    calc connectedComponentIn F (f y)
        = f '' (f ⁻¹' connectedComponentIn F (f y)) := (image_preimage_eq_of_subset hs).symm
      _ ⊆ _ := image_mono (hpre.subset_connectedComponentIn (mem_connectedComponentIn hyF)
          (preimage_mono (connectedComponentIn_subset F _)))
  · rw [connectedComponentIn_eq_empty hyF,
      connectedComponentIn_eq_empty (mt mem_preimage.1 hyF),
      image_empty]

/-- **Connected components of a subspace of a set.** If an inducing map `f` takes values in `F`
and its range contains the connected component of `f y` in `F`, then the preimage of that
component is the connected component of `y`. For the inclusion of a subspace `s ⊆ F` containing
the connected component in `F` of a point of `s`, that component, read in `s`, is the point's
connected component in `s`. -/
theorem _root_.Topology.IsInducing.preimage_connectedComponentIn {Y : Type*}
    [TopologicalSpace Y] {f : Y → X} (hf : IsInducing f) {F : Set X} {y : Y}
    (hF : range f ⊆ F) (hs : connectedComponentIn F (f y) ⊆ range f) :
    f ⁻¹' connectedComponentIn F (f y) = connectedComponent y := by
  have himage := hf.image_connectedComponentIn_preimage hs
  rw [preimage_eq_univ_iff.2 hF, connectedComponentIn_univ] at himage
  refine ((preimage_mono himage.ge).trans fun z ⟨w, hw, hwz⟩ ↦ ?_).antisymm
    (himage ▸ subset_preimage_image _ _)
  -- points with the same image are inseparable, and a connected component is closed
  exact ((hf.inseparable_iff.1 (hwz ▸ Inseparable.rfl)).mem_closed_iff
    isClosed_connectedComponent).2 hw

/-- **A complementary component missing the frontier of a neighbourhood is clopen.** Let `K` be a
closed set lying in the interior of a set `L`. If the component of a point `y ∉ L` in `X \ K`
misses the frontier of `L`, then it stays outside `L`, so its frontier, which lies in `K`, is empty:
the component is clopen in `X`. -/
theorem isClopen_connectedComponentIn_compl [LocallyConnectedSpace X] {K L : Set X}
    (hK : IsClosed K) (hKL : K ⊆ interior L) {y : X} (hyL : y ∉ L)
    (hfr : ¬(connectedComponentIn Kᶜ y ∩ frontier L).Nonempty) :
    IsClopen (connectedComponentIn Kᶜ y) := by
  set C := connectedComponentIn Kᶜ y
  have hyC : y ∈ C := mem_connectedComponentIn fun hyK ↦ hyL (interior_subset (hKL hyK))
  -- `C` misses `frontier L`, so it lies in the disjoint open sets `(closure L)ᶜ` and `interior L`;
  -- being preconnected and containing `y ∉ L`, it lies in the first.
  have hyc : y ∉ closure L := fun hy ↦ hfr ⟨y, hyC, hy, fun hyi ↦ hyL (interior_subset hyi)⟩
  have hCL' : C ⊆ (closure L)ᶜ :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union
      isClosed_closure.isOpen_compl isOpen_interior
      (disjoint_compl_left.mono_right interior_subset_closure) (fun w hw ↦ by
        by_cases hwc : w ∈ closure L
        · exact Or.inr (by_contra fun hi ↦ hfr ⟨w, hw, hwc, hi⟩)
        · exact Or.inl hwc) ⟨y, hyC, hyc⟩
  have hCL : C ⊆ Lᶜ := fun z hz hzL ↦ hCL' hz (subset_closure hzL)
  refine isClopen_iff_frontier_eq_empty.2 (eq_empty_of_forall_notMem fun w hw ↦ ?_)
  have hwK : w ∈ K := by
    simpa using frontier_connectedComponentIn_subset_compl hK.isOpen_compl y hw
  have hw' : w ∈ closure Lᶜ := closure_mono hCL (frontier_subset_closure hw)
  rw [closure_compl] at hw'
  exact hw' (hKL hwK)

/-- **An unbounded complementary component crosses the frontier of every compact neighbourhood.**
In a preconnected, locally connected Hausdorff space, let `L` be a nonempty closed set lying in the
interior of a compact set `M`. If the component of `x` in `X \ L` has noncompact closure, then it
meets the frontier of `M`. -/
theorem connectedComponentIn_compl_inter_frontier_nonempty [T2Space X]
    [LocallyConnectedSpace X] [PreconnectedSpace X] {L M : Set X} (hL : IsClosed L)
    (hM : IsCompact M) (hLM : L ⊆ interior M) (hLne : L.Nonempty) {x : X}
    (hx : ¬IsCompact (closure (connectedComponentIn Lᶜ x))) :
    (connectedComponentIn Lᶜ x ∩ frontier M).Nonempty := by
  -- Otherwise the component lies inside `M`, where its closure is compact, or outside `M`, where
  -- it is clopen in the whole space, hence equal to it, although it misses `L`.
  set C := connectedComponentIn Lᶜ x
  by_contra hCfr
  have hCfr' (w : X) (hwC : w ∈ C) : w ∉ frontier M := fun hw ↦ hCfr ⟨w, hwC, hw⟩
  have hxC : x ∈ C :=
    mem_connectedComponentIn (notMem_of_not_isCompact_closure_connectedComponentIn_compl hx)
  by_cases hxM : x ∈ M
  · -- Inside `M`, the component has compact closure.
    have hCM : C ⊆ interior M :=
      isPreconnected_connectedComponentIn.subset_of_closure_inter_subset isOpen_interior
        ⟨x, hxC, (mem_interior_iff_notMem_frontier hxM).2 (hCfr' x hxC)⟩
        fun w ⟨hw, hwC⟩ ↦ (mem_interior_iff_notMem_frontier
          (hM.isClosed.closure_subset (closure_mono interior_subset hw))).2 (hCfr' w hwC)
    exact hx (hM.of_isClosed_subset isClosed_closure
      (closure_minimal (hCM.trans interior_subset) hM.isClosed))
  · -- Outside `M`, the component is clopen, so it is the whole space, which meets `L`.
    obtain ⟨y, hy⟩ := hLne
    have hCu : C = univ :=
      (isClopen_connectedComponentIn_compl hL hLM hxM hCfr).eq_univ ⟨x, hxC⟩
    have hyC : y ∈ C := hCu ▸ mem_univ y
    exact connectedComponentIn_subset Lᶜ x hyC hy

/-- **Finitely many complementary components cross a compact frontier.** If `K` is a closed set
lying in the interior of a compact set `L`, there is a finite set `F` such that every component of
`X \ K` meeting the frontier of `L` is the component of a point of `F`. -/
theorem exists_finset_connectedComponentIn_compl_eq [T2Space X] [LocallyConnectedSpace X]
    {K L : Set X} (hK : IsClosed K) (hL : IsCompact L) (hKL : K ⊆ interior L) :
    ∃ F : Finset X, ∀ y, (connectedComponentIn Kᶜ y ∩ frontier L).Nonempty →
      ∃ z ∈ F, connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ y := by
  have hfrK : frontier L ⊆ Kᶜ := fun y hy hyK ↦ hy.2 (hKL hyK)
  obtain ⟨F, -, hcover⟩ := (hL.of_isClosed_subset isClosed_frontier
    hL.isClosed.frontier_subset).elim_nhds_subcover (connectedComponentIn Kᶜ)
      fun y hy ↦ hK.isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn (hfrK hy))
  refine ⟨F, fun y ⟨w, hwC, hwL⟩ ↦ ?_⟩
  obtain ⟨z, hzF, hwz⟩ := mem_iUnion₂.1 (hcover hwL)
  exact ⟨z, hzF, (connectedComponentIn_eq hwz).trans (connectedComponentIn_eq hwC).symm⟩

/-- **A strict superlevel set cuts out a connected component.** Let `φ` be continuous on `D` and
never equal to `c` there. A preconnected subset `H ⊆ D` containing every point of `D` where `φ`
exceeds `c` is the connected component in `D` of any of its points `z` with `c < φ z`: by the
intermediate value theorem, that component cannot reach a point where `φ` is below `c`. -/
theorem connectedComponentIn_eq_of_lt {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] {D H : Set X} {z : X} {φ : X → α} {c : α} (hH : IsPreconnected H)
    (hHD : H ⊆ D) (hz : z ∈ H) (hzc : c < φ z) (hφ : ContinuousOn φ D)
    (hDne : ∀ q ∈ D, φ q ≠ c) (hmem : ∀ q ∈ D, c < φ q → q ∈ H) :
    connectedComponentIn D z = H := by
  apply Subset.antisymm
  · intro q hq
    have hqD : q ∈ D := connectedComponentIn_subset D z hq
    apply hmem q hqD
    rcases lt_or_gt_of_ne (hDne q hqD) with hqlt | hqgt
    · have hzC : z ∈ connectedComponentIn D z := mem_connectedComponentIn (hHD hz)
      obtain ⟨p, hpC, hpc⟩ := isPreconnected_connectedComponentIn.intermediate_value hq hzC
        (hφ.mono (connectedComponentIn_subset D z)) ⟨hqlt.le, hzc.le⟩
      exact (hDne p (connectedComponentIn_subset D z hpC) hpc).elim
    · exact hqgt
  · exact hH.subset_connectedComponentIn hz hHD

/-- The component of `[a, b]ᶜ` containing a point above `b` is the half-line `(b, ∞)`. -/
theorem connectedComponentIn_compl_Icc_eq_Ioi {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] {a b x : α} (hab : a ≤ b)
    (hx : b < x) : connectedComponentIn (Icc a b)ᶜ x = Ioi b := by
  refine Subset.antisymm (fun y hy => ?_)
    (isPreconnected_Ioi.subset_connectedComponentIn hx fun y hy h => not_lt.2 h.2 hy)
  by_contra hyb
  have hya : y < a := not_le.1 fun hay => connectedComponentIn_subset _ _ hy ⟨hay, not_lt.1 hyb⟩
  exact connectedComponentIn_subset _ _ (isPreconnected_connectedComponentIn.Icc_subset hy
    (mem_connectedComponentIn fun h => not_lt.2 h.2 hx) ⟨(hya.trans_le hab).le, hx.le⟩)
    ⟨hab, le_rfl⟩

/-- The component of `[a, b]ᶜ` containing a point below `a` is the half-line `(-∞, a)`. -/
theorem connectedComponentIn_compl_Icc_eq_Iio {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] {a b x : α} (hab : a ≤ b)
    (hx : x < a) : connectedComponentIn (Icc a b)ᶜ x = Iio a := by
  refine Subset.antisymm (fun y hy => ?_)
    (isPreconnected_Iio.subset_connectedComponentIn hx fun y hy h => not_lt.2 h.1 hy)
  by_contra hya
  have hyb : b < y := not_le.1 fun hyb => connectedComponentIn_subset _ _ hy ⟨not_lt.1 hya, hyb⟩
  exact connectedComponentIn_subset _ _ (isPreconnected_connectedComponentIn.Icc_subset
    (mem_connectedComponentIn fun h => not_lt.2 h.1 hx) hy ⟨hx.le, (hab.trans_lt hyb).le⟩)
    ⟨le_rfl, hab⟩

/-- **Points outside the set occur arbitrarily close to a component minimum from the left.** In a
densely ordered conditionally complete linear order, let `a` be the least point of a connected
component of `S`. If `a` has nontrivial left neighborhoods, that is, if `a` is not the least
element of the order, then there are points outside `S` arbitrarily close to `a` on the left. -/
theorem frequently_notMem_nhdsLT_of_isLeast_connectedComponentIn {α : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    {S : Set α} {t a : α} [(𝓝[<] a).NeBot] (ha : IsLeast (connectedComponentIn S t) a) :
    ∃ᶠ s in 𝓝[<] a, s ∉ S := by
  refine Filter.not_eventually.1 fun hev => ?_
  obtain ⟨b₀, hb₀⟩ : (Iio a).Nonempty := Filter.nonempty_of_mem (f := 𝓝[<] a) self_mem_nhdsWithin
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hb₀).1 hev
  have haS : a ∈ S := connectedComponentIn_subset S t ha.1
  have hIoc : Ioc b a ⊆ connectedComponentIn S t := by
    rw [connectedComponentIn_eq ha.1]
    refine isPreconnected_Ioc.subset_connectedComponentIn ⟨hb, le_rfl⟩ fun s hs => ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hsa
    · exact haS
    · exact hsub ⟨hs.1, hsa⟩
  obtain ⟨m, hbm, hma⟩ := exists_between hb
  exact (ha.2 (hIoc ⟨hbm, hma.le⟩)).not_gt hma

/-- In a preconnected space, let `t` and `t'` be closed sets covering the complement of a set `U`
whose frontier is nonempty, and disjoint on `Uᶜ`. If `t'` misses the frontier of `U`, then it
misses `Uᶜ`. -/
private theorem compl_inter_eq_empty_of_frontier_inter_eq_empty [PreconnectedSpace X] {U : Set X}
    {p : X} (hp : p ∈ frontier U) {t t' : Set X} (ht : IsClosed t) (ht' : IsClosed t')
    (hcov : Uᶜ ⊆ t ∪ t') (hdisj : Uᶜ ∩ (t ∩ t') = ∅) (hft' : frontier U ∩ t' = ∅) :
    Uᶜ ∩ t' = ∅ := by
  -- a point of `t'` in the closure of `U` lies in its interior, as `t'` misses the frontier
  have hint {x : X} (hxt' : x ∈ t') (hxc : x ∈ closure U) : x ∈ interior U :=
    of_not_not fun hxi ↦ (eq_empty_iff_forall_notMem.1 hft') x
      ⟨(⟨hxc, hxi⟩ : x ∈ closure U \ interior U), hxt'⟩
  have hcl : Uᶜ ∩ t' = (interior U)ᶜ ∩ t' := by
    ext x
    exact ⟨fun hx ↦ ⟨fun hxi ↦ hx.1 (interior_subset hxi), hx.2⟩,
      fun hx ↦ ⟨fun hxU ↦ hx.1 (hint hx.2 (subset_closure hxU)), hx.2⟩⟩
  have hop : Uᶜ ∩ t' = (closure U)ᶜ ∩ tᶜ := by
    ext x
    refine ⟨fun hx ↦ ⟨fun hxc ↦ hx.1 (interior_subset (hint hx.2 hxc)), fun hxt ↦ ?_⟩,
      fun hx ↦ ?_⟩
    · exact (eq_empty_iff_forall_notMem.1 hdisj) x ⟨hx.1, hxt, hx.2⟩
    · have hxU : x ∉ U := fun hxU ↦ hx.1 (subset_closure hxU)
      exact ⟨hxU, (hcov hxU).resolve_left hx.2⟩
  have hclo : IsClopen (Uᶜ ∩ t') :=
    ⟨hcl ▸ isOpen_interior.isClosed_compl.inter ht',
      hop ▸ isClosed_closure.isOpen_compl.inter ht.isOpen_compl⟩
  by_contra hne
  have huniv := hclo.eq_univ (ne_empty_iff_nonempty.1 hne)
  exact (eq_empty_iff_forall_notMem.1 hft') p ⟨hp, (huniv ▸ mem_univ p : p ∈ Uᶜ ∩ t').2⟩

/-- **An open set with preconnected frontier has preconnected complement**, in a preconnected
space.

Openness is needed: in `ℝ` the frontier of `{0}` is `{0}`, while `{0}ᶜ` is disconnected. -/
theorem isPreconnected_compl_of_isPreconnected_frontier [PreconnectedSpace X] {U : Set X}
    (hU : IsOpen U) (hf : IsPreconnected (frontier U)) : IsPreconnected Uᶜ := by
  rcases (frontier U).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rcases frontier_eq_empty_iff.mp h with rfl | rfl
    · simpa using isPreconnected_univ
    · simpa using isPreconnected_empty
  have hfU : frontier U ⊆ Uᶜ := fun x hx ↦ by rw [hU.frontier_eq] at hx; exact hx.2
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov ⟨a, haU, hat⟩ ⟨b, hbU, hbt'⟩
  by_contra hne
  have hdisj : Uᶜ ∩ (t ∩ t') = ∅ := not_nonempty_iff_eq_empty.1 hne
  have hboth : ¬((frontier U ∩ t).Nonempty ∧ (frontier U ∩ t').Nonempty) := fun ⟨h1, h2⟩ ↦ by
    obtain ⟨x, hx⟩ := isPreconnected_closed_iff.1 hf t t' ht ht' (hfU.trans hcov) h1 h2
    exact (eq_empty_iff_forall_notMem.1 hdisj) x ⟨hfU hx.1, hx.2⟩
  by_cases hft' : (frontier U ∩ t').Nonempty
  · have hft : frontier U ∩ t = ∅ := not_nonempty_iff_eq_empty.1 fun h ↦ hboth ⟨h, hft'⟩
    exact (eq_empty_iff_forall_notMem.1 (compl_inter_eq_empty_of_frontier_inter_eq_empty hp
      ht' ht (by rwa [union_comm]) (by rwa [inter_comm t' t]) hft)) a ⟨haU, hat⟩
  · exact (eq_empty_iff_forall_notMem.1 (compl_inter_eq_empty_of_frontier_inter_eq_empty hp
      ht ht' hcov hdisj (not_nonempty_iff_eq_empty.1 hft'))) b ⟨hbU, hbt'⟩

/-- Let `s` be a closed set and, for each `x ∈ s`, let `V x` be a neighbourhood of `x` whose
punctured version `V x \ {x}` avoids `s`. Removing `s` from an open set `w` and adjoining the
points `x ∈ s` with `V x \ {x} ⊆ w` gives an open set. -/
private theorem isOpen_sdiff_union_setOf {s : Set X} (hs : IsClosed s) {V : X → Set X}
    (hVn : ∀ x ∈ s, V x ∈ 𝓝 x) (hVs : ∀ x ∈ s, V x \ {x} ⊆ sᶜ) {w : Set X} (hw : IsOpen w) :
    IsOpen (w \ s ∪ {x | x ∈ s ∧ V x \ {x} ⊆ w}) := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  rcases hy with hy | ⟨hys, hyw⟩
  · exact Filter.mem_of_superset ((hw.inter hs.isOpen_compl).mem_nhds hy) subset_union_left
  · refine Filter.mem_of_superset (hVn y hys) fun z hz ↦ ?_
    rcases eq_or_ne z y with rfl | hzy
    · exact Or.inr ⟨hys, hyw⟩
    · exact Or.inl ⟨hyw ⟨hz, hzy⟩, hVs y hys ⟨hz, hzy⟩⟩

/-- **Removing a closed discrete set keeps a space preconnected**, provided each removed point
has arbitrarily small neighbourhoods whose punctured versions are connected.

The hypothesis on the punctured neighbourhoods is what fails in `ℝ`, where removing `0`
disconnects the line. -/
theorem isPreconnected_compl_of_isDiscrete [PreconnectedSpace X] {s : Set X} (hs : IsClosed s)
    (hd : IsDiscrete s) (h : ∀ x ∈ s, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x})) :
    IsPreconnected sᶜ := by
  have hV : ∀ x ∈ s, ∃ V ∈ 𝓝 x, V \ {x} ⊆ sᶜ ∧ IsConnected (V \ {x}) := by
    intro x hx
    obtain ⟨u, hu, hus⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hd x hx
    have hxu : x ∈ u := (hus.symm ▸ mem_singleton x : x ∈ u ∩ s).1
    obtain ⟨V, hV, hVu, hc⟩ := h x hx u (hu.mem_nhds hxu)
    refine ⟨V, hV, fun y hy hys ↦ hy.2 ?_, hc⟩
    simpa [← hus] using And.intro (hVu hy.1) hys
  choose! V hVn hVs hVc using hV
  -- The punctured neighbourhood of a removed point lies on one side of a separation of `sᶜ`;
  -- putting the point on that side separates the whole space, so one side is empty.
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hdisj
  have hside (x : X) (hx : x ∈ s) : V x \ {x} ⊆ u ∨ V x \ {x} ⊆ v :=
    isPreconnected_iff_subset_of_disjoint.1 (hVc x hx).isPreconnected u v hu hv
      ((hVs x hx).trans hcov) (subset_empty_iff.1 <| hdisj ▸ inter_subset_inter_left _ (hVs x hx))
  have hnot (x : X) (hx : x ∈ s) (hxu : V x \ {x} ⊆ u) (hxv : V x \ {x} ⊆ v) : False := by
    obtain ⟨z, hz⟩ := (hVc x hx).nonempty
    exact (eq_empty_iff_forall_notMem.1 hdisj) z ⟨hVs x hx hz, hxu hz, hxv hz⟩
  -- Extending each side by the removed points whose punctured neighbourhood it contains
  -- separates the whole space.
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ _ _
    (isOpen_sdiff_union_setOf hs hVn hVs hu)
    (isOpen_sdiff_union_setOf hs hVn hVs hv)
    (fun y _ ↦ by
      by_cases hys : y ∈ s
      · exact (hside y hys).imp (fun h ↦ Or.inr ⟨hys, h⟩) fun h ↦ Or.inr ⟨hys, h⟩
      · exact (hcov hys).imp (fun h ↦ Or.inl ⟨h, hys⟩) fun h ↦ Or.inl ⟨h, hys⟩)
    (by
      refine eq_empty_iff_forall_notMem.2 fun y ⟨_, hyu, hyv⟩ ↦ ?_
      rcases hyu with hyu | hyu <;> rcases hyv with hyv | hyv
      · exact (eq_empty_iff_forall_notMem.1 hdisj) y ⟨hyu.2, hyu.1, hyv.1⟩
      · exact (hyu.2 hyv.1).elim
      · exact (hyv.2 hyu.1).elim
      · exact hnot y hyu.1 hyu.2 hyv.2) with h | h
  · exact Or.inl fun y hy ↦ ((h (mem_univ y)).resolve_right fun h' ↦ hy h'.1).1
  · exact Or.inr fun y hy ↦ ((h (mem_univ y)).resolve_right fun h' ↦ hy h'.1).1

/-- **Removing a relatively closed discrete set keeps a set preconnected**, provided each removed
point of `U` has arbitrarily small neighbourhoods in `U` whose punctured versions are connected. -/
theorem _root_.IsPreconnected.sdiff_of_isDiscrete {U s : Set X} (hUc : IsPreconnected U)
    (hs : IsClosed (Subtype.val ⁻¹' s : Set U)) (hd : IsDiscrete (Subtype.val ⁻¹' s : Set U))
    (h : ∀ x : U, x.val ∈ s → ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ W ∧ IsConnected (V \ {x})) :
    IsPreconnected (U \ s) := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hUc
  have hc : IsPreconnected (Subtype.val ⁻¹' s : Set U)ᶜ :=
    isPreconnected_compl_of_isDiscrete hs hd h
  have himage : Subtype.val '' (Subtype.val ⁻¹' s : Set U)ᶜ = U \ s := by
    rw [image_compl_preimage, Subtype.range_val]
  rw [← himage]
  exact hc.image _ continuous_subtypeVal.continuousOn

/-- The quotient of a topological space by its connected components is a T1 space. -/
instance instT1SpaceConnectedComponents : T1Space (ConnectedComponents X) :=
  ⟨fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [← ConnectedComponents.isQuotientMap_coe.isClosed_preimage,
      connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent⟩

/-- If a subset has only finitely many connected components, each component is relatively
open in that subset. No local connectedness of the ambient space is required. -/
theorem _root_.Set.Finite.isOpen_preimage_connectedComponentIn {s : Set X}
    (hs : (connectedComponentIn s '' s).Finite) (x : X) :
    IsOpen ((Subtype.val : s → X) ⁻¹' connectedComponentIn s x) := by
  classical
  by_cases hx : x ∈ s
  · have : Finite (ConnectedComponents s) :=
      finite_connectedComponents_iff_finite_image_connectedComponentIn.2 hs
    have hopen := ConnectedComponents.discreteTopology_iff.1
      (inferInstance : DiscreteTopology (ConnectedComponents s)) (⟨x, hx⟩ : s)
    simpa only [connectedComponentIn_eq_image hx,
      Subtype.val_injective.preimage_image] using hopen
  · simp [connectedComponentIn_eq_empty hx]

/-- A fibre of the quotient to connected components is path-connected when the ambient space is
locally path-connected. -/
instance instPathConnectedSpaceConnectedComponentsFiber [LocallyPathConnectedSpace X]
    (C : ConnectedComponents X) :
    PathConnectedSpace (ConnectedComponents.mk ⁻¹' {C} : Set X) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  rw [connectedComponents_preimage_singleton, ← pathComponent_eq_connectedComponent]
  infer_instance

/-- A fibre of the quotient to connected components is locally path-connected when the ambient
space is locally path-connected. -/
instance instLocallyPathConnectedSpaceConnectedComponentsFiber [LocallyPathConnectedSpace X]
    (C : ConnectedComponents X) :
    LocallyPathConnectedSpace (ConnectedComponents.mk ⁻¹' {C} : Set X) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  rw [connectedComponents_preimage_singleton, ← pathComponent_eq_connectedComponent]
  infer_instance

/-- **A space whose connected components form a discrete space is the disjoint union of its
connected components.** This applies to locally connected spaces and to spaces with finitely many
connected components.

The summand indexed by `C : ConnectedComponents X` is the fibre of the canonical quotient map
over `C`, so this decomposition does not require choosing representatives. -/
noncomputable def connectedComponentsSigmaHomeomorph [DiscreteTopology (ConnectedComponents X)] :
    (Σ C : ConnectedComponents X, (ConnectedComponents.mk ⁻¹' {C} : Set X)) ≃ₜ X := by
  let e : (Σ C : ConnectedComponents X, (ConnectedComponents.mk ⁻¹' {C} : Set X)) ≃ X :=
    Equiv.sigmaPreimageEquiv ConnectedComponents.mk
  exact e.toHomeomorphOfContinuousOpen
    (continuous_sigma fun _ ↦ continuous_subtypeVal)
    (isOpenMap_sigma.mpr fun C ↦
      ((isOpen_discrete {C}).preimage ConnectedComponents.continuous_coe).isOpenMap_subtypeVal)

@[simp]
theorem connectedComponentsSigmaHomeomorph_apply [DiscreteTopology (ConnectedComponents X)]
    (z : Σ C : ConnectedComponents X, (ConnectedComponents.mk ⁻¹' {C} : Set X)) :
    connectedComponentsSigmaHomeomorph z = z.2 :=
  (rfl)

@[simp]
theorem connectedComponentsSigmaHomeomorph_symm_apply
    [DiscreteTopology (ConnectedComponents X)] (x : X) :
    connectedComponentsSigmaHomeomorph.symm x =
      ⟨ConnectedComponents.mk x, ⟨x, Set.mem_singleton _⟩⟩ :=
  (rfl)

/-- A continuous surjection from a space with finitely many connected components has a target
with finitely many connected components. -/
theorem _root_.Continuous.finite_connectedComponents_of_surjective
    {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (hsurj : Surjective f) [Finite (ConnectedComponents X)] :
    Finite (ConnectedComponents Y) :=
  Finite.of_surjective _ (hf.connectedComponentsMap_surjective hsurj)

/-- A clopen subspace of a space with finitely many connected components has finitely many
connected components. -/
theorem _root_.IsClopen.finite_connectedComponents [Finite (ConnectedComponents X)] {s : Set X}
    (hs : IsClopen s) : Finite (ConnectedComponents s) :=
  hs.isOpen.isOpenMap_subtypeVal.finite_connectedComponents_of_finite_preimage_singleton
    hs.isClosed.isClosedMap_subtypeVal continuous_subtypeVal
    fun _ ↦ (Set.finite_singleton _).preimage Subtype.val_injective.injOn

/-- A set that is the union of finitely many preconnected sets has finitely many
connected components. -/
theorem finite_connectedComponents_of_isPreconnected_of_iUnion_eq
    {X I : Type*} [TopologicalSpace X] [Finite I] {S : Set X} (U : I → Set X)
    (hconnected : ∀ i, IsPreconnected (U i)) (hcover : ⋃ i, U i = S) :
    Finite (ConnectedComponents S) := by
  apply finite_connectedComponents_iff_finite_image_connectedComponentIn.mpr
  have hfin := (finite_range U).image_connectedComponentIn_sUnion (s := S)
    (by rintro _ ⟨i, rfl⟩; exact hconnected i) (by rw [sUnion_range, hcover])
  simpa only [sUnion_range, hcover] using hfin

/-- A space with finitely many irreducible components has finitely many connected components. -/
theorem finite_connectedComponents_of_finite_irreducibleComponents
    (h : (irreducibleComponents X).Finite) : Finite (ConnectedComponents X) := by
  let C : Set (ConnectedComponents X) :=
    ⋃ Z ∈ irreducibleComponents X, ConnectedComponents.mk '' Z
  have hC : C.Finite := h.biUnion fun Z hZ =>
    Set.Subsingleton.finite <| by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [ConnectedComponents.coe_eq_coe']
      exact hZ.1.isConnected.isPreconnected.subset_connectedComponent hy hx
  apply Finite.of_finite_univ
  rw [← Set.eq_univ_of_forall]
  · exact hC
  · intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact Set.mem_biUnion (irreducibleComponent_mem_irreducibleComponents x)
      ⟨x, mem_irreducibleComponent, rfl⟩

/-- A space covered by finitely many pairwise disjoint closed connected sets has exactly as many
connected components as sets: the sets are its connected components. -/
theorem natCard_connectedComponents_eq_of_iUnion_eq_univ {ι : Type*} [Finite ι] {U : ι → Set X}
    (hclosed : ∀ i, IsClosed (U i)) (hdisj : Pairwise (Disjoint on U))
    (hunion : ⋃ i, U i = univ) (hconn : ∀ i, IsConnected (U i)) :
    Nat.card (ConnectedComponents X) = Nat.card ι := by
  have hclopen : ∀ i, IsClopen (U i) :=
    isClopen_of_finite_pairwiseDisjoint_closed_cover hclosed hdisj hunion
  have (i : ι) : Unique (ConnectedComponents (U i)) :=
    have := isPreconnected_iff_preconnectedSpace.1 (hconn i).isPreconnected
    have := (hconn i).nonempty.to_subtype
    uniqueOfSubsingleton (ConnectedComponents.mk (Classical.arbitrary _))
  exact Nat.card_congr ((ConnectedComponents.equivOfIsClopen hclopen hdisj hunion).trans
    (Equiv.sigmaUnique ι _))

/-- If a set `s` has exactly two connected components and is the union of two disjoint nonempty
open sets `u` and `v`, then `u` is one of these components: it is the connected component in `s`
of each of its points. -/
theorem connectedComponentIn_eq_of_natCard_eq_two {s u v : Set X}
    (hs : Nat.card (ConnectedComponents s) = 2) (hu : IsOpen u) (hv : IsOpen v)
    (huv : Disjoint u v) (hsuv : u ∪ v = s) (hv' : v.Nonempty) {x : X} (hx : x ∈ u) :
    connectedComponentIn s x = u := by
  -- The component of a point of `u` lies in `u`.
  have hsu {z : X} (hz : z ∈ u) : connectedComponentIn s z ⊆ u :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv huv
      (hsuv ▸ connectedComponentIn_subset s z)
      ⟨z, mem_connectedComponentIn (hsuv ▸ Or.inl hz), hz⟩
  obtain ⟨y, hy⟩ := hv'
  have hxs : x ∈ s := hsuv ▸ Or.inl hx
  have hys : y ∈ s := hsuv ▸ Or.inr hy
  -- Points of `u` and `v` lie in different components, which are therefore the only two.
  have hne (z : X) (hz : z ∈ u) (hzs : z ∈ s) :
      ((⟨z, hzs⟩ : s) : ConnectedComponents s) ≠ (⟨y, hys⟩ : s) := fun h ↦ by
    rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq] at h
    exact huv.notMem_of_mem_left (hsu hz (h ▸ mem_connectedComponentIn hys)) hy
  obtain ⟨c, -, hc⟩ := (Nat.card_eq_two_iff' ((⟨y, hys⟩ : s) : ConnectedComponents s)).1 hs
  refine (hsu hx).antisymm fun z hz ↦ ?_
  have hzs : z ∈ s := hsuv ▸ Or.inl hz
  have hzx := (hc _ (hne z hz hzs)).trans (hc _ (hne x hx hxs)).symm
  rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq] at hzx
  exact hzx ▸ mem_connectedComponentIn hzs

/-- A preconnected open set `u`, disjoint from an open set `v`, is a connected component of
`u ∪ v`: it is the component in `u ∪ v` of each of its points. -/
theorem _root_.IsPreconnected.connectedComponentIn_union_eq_left {u v : Set X}
    (hu' : IsPreconnected u) (hu : IsOpen u) (hv : IsOpen v) (huv : Disjoint u v) {x : X}
    (hx : x ∈ u) : connectedComponentIn (u ∪ v) x = u :=
  (isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv huv
      (connectedComponentIn_subset _ x) ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩).antisymm
    (hu'.subset_connectedComponentIn hx subset_union_left)

/-- A preconnected member `U k` of a pairwise disjoint family of open sets is a connected component
of their union: it is the component in `⋃ i, U i` of each of its points. -/
theorem _root_.IsPreconnected.connectedComponentIn_iUnion_eq {ι : Type*} {U : ι → Set X} {k : ι}
    (hk : IsPreconnected (U k)) (hU : ∀ i, IsOpen (U i)) (hdisj : Pairwise (Disjoint on U))
    {x : X} (hx : x ∈ U k) : connectedComponentIn (⋃ i, U i) x = U k :=
  (isPreconnected_connectedComponentIn.subset_of_subset_iUnion hU hdisj
      (connectedComponentIn_subset _ x)
      ⟨x, mem_connectedComponentIn (subset_iUnion U k hx), hx⟩).antisymm
    (hk.subset_connectedComponentIn hx (subset_iUnion U k))

section DisjointOpenCover

variable {ι : Type*} {s : Set X} {U : ι → Set X} (hopen : ∀ i, IsOpen (U i))
  (hdisj : Pairwise (Disjoint on U)) (hunion : ⋃ i, U i = s) (hconn : ∀ i, IsConnected (U i))

include hopen hdisj hunion hconn in
/-- **The components of a disjoint union of open connected sets.** If `s` is the union of a
pairwise disjoint family `U` of open connected sets, then the connected components of `s` are
indexed by `U`: the component of `i` has the carrier `U i`
(`ConnectedComponents.carrierIn_equivOfIsOpenOfIsConnected_symm_apply`). This is
`ConnectedComponents.equivOfIsClopenOfIsConnected` for the traces of the `U i` on `s`. -/
noncomputable def _root_.ConnectedComponents.equivOfIsOpenOfIsConnected :
    ConnectedComponents s ≃ ι :=
  have hsub (i : ι) : U i ⊆ s := hunion ▸ subset_iUnion U i
  -- In `s`, the complement of the trace of `U i` is the trace of the other `U j`.
  have hcompl (i : ι) : (((↑) : s → X) ⁻¹' U i)ᶜ = (↑) ⁻¹' ⋃ (j) (_ : j ≠ i), U j := by
    ext ⟨x, hx⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hunion ▸ hx)
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, exists_prop]
    exact ⟨fun h ↦ ⟨j, fun hji ↦ h (hji ▸ hj), hj⟩,
      fun ⟨l, hl, hxl⟩ hxi ↦ (hdisj hl).notMem_of_mem_left hxl hxi⟩
  ConnectedComponents.equivOfIsClopenOfIsConnected (U := fun i ↦ ((↑) : s → X) ⁻¹' U i)
    (fun i ↦ ⟨isOpen_compl_iff.1 (hcompl i ▸
        (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hopen j).preimage continuous_subtypeVal),
      (hopen i).preimage continuous_subtypeVal⟩)
    (fun _ _ hij ↦ (hdisj hij).preimage _)
    (by rw [← preimage_iUnion, hunion, Subtype.coe_preimage_self])
    fun i ↦ by
      obtain ⟨x, hx⟩ := (hconn i).nonempty
      refine ⟨⟨⟨x, hsub i hx⟩, hx⟩, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
      rw [Subtype.image_preimage_coe, inter_eq_right.2 (hsub i)]
      exact (hconn i).isPreconnected

/-- A point of `U i` lies in the connected component of `s` indexed by `i`. -/
theorem _root_.ConnectedComponents.equivOfIsOpenOfIsConnected_mk {i : ι} (x : s)
    (hx : (x : X) ∈ U i) :
    ConnectedComponents.equivOfIsOpenOfIsConnected hopen hdisj hunion hconn (.mk x) = i := by
  rw [ConnectedComponents.equivOfIsOpenOfIsConnected]
  exact ConnectedComponents.equivOfIsClopenOfIsConnected_mk _ _ _ _ x hx

/-- The connected component of `s` indexed by `i` is `U i`. -/
@[simp]
theorem _root_.ConnectedComponents.carrierIn_equivOfIsOpenOfIsConnected_symm_apply (i : ι) :
    ((ConnectedComponents.equivOfIsOpenOfIsConnected hopen hdisj hunion hconn).symm i).carrierIn =
      U i := by
  obtain ⟨x, hx⟩ := (hconn i).nonempty
  subst hunion
  rw [(Equiv.symm_apply_eq _).2 (ConnectedComponents.equivOfIsOpenOfIsConnected_mk hopen hdisj rfl
      hconn ⟨x, mem_iUnion_of_mem i hx⟩ hx).symm, ConnectedComponents.carrierIn_mk]
  exact (hconn i).isPreconnected.connectedComponentIn_iUnion_eq hopen hdisj hx

end DisjointOpenCover

/-- The distinct nonempty components meeting `U`, viewed as sets, are exactly the components
of points in `s ∩ U`. -/
@[simp]
theorem image_val_setOf_connectedComponentIn_inter_nonempty (s U : Set X) :
    Subtype.val '' {C : connectedComponentIn s '' s | ((C : Set X) ∩ U).Nonempty} =
      connectedComponentIn s '' (s ∩ U) := by
  apply Subset.antisymm
  · rintro _ ⟨C, ⟨y, hyC, hyU⟩, rfl⟩
    obtain ⟨z, _, hzC⟩ := C.property
    have hy : y ∈ connectedComponentIn s z := hzC ▸ hyC
    exact ⟨y, ⟨connectedComponentIn_subset s z hy, hyU⟩,
      (connectedComponentIn_eq hy).symm.trans hzC⟩
  · rintro _ ⟨y, ⟨hys, hyU⟩, rfl⟩
    exact ⟨⟨connectedComponentIn s y, y, hys, rfl⟩,
      ⟨y, mem_connectedComponentIn hys, hyU⟩, rfl⟩

/-- Finiteness of the distinct component indices meeting `U` is equivalent to finiteness of
the components of points in `s ∩ U`. -/
@[simp]
theorem finite_setOf_connectedComponentIn_inter_nonempty_iff {s U : Set X} :
    {C : connectedComponentIn s '' s | ((C : Set X) ∩ U).Nonempty}.Finite ↔
      (connectedComponentIn s '' (s ∩ U)).Finite := by
  rw [← image_val_setOf_connectedComponentIn_inter_nonempty,
    finite_image_iff Subtype.val_injective.injOn]

/-- The family of distinct nonempty connected components of a set `s` is locally finite in the
ambient space if and only if every point has a neighborhood meeting only finitely many components
of `s`. -/
theorem locallyFinite_connectedComponentIn_iff {s : Set X} :
    LocallyFinite (fun C : (connectedComponentIn s '' s) ↦ (C : Set X)) ↔
      ∀ x, ∃ U ∈ 𝓝 x, (connectedComponentIn s '' (s ∩ U)).Finite := by
  simp only [LocallyFinite, finite_setOf_connectedComponentIn_inter_nonempty_iff]

/-- If the distinct nonempty connected components of `s` form a locally finite family, then only
finitely many of them meet any compact set `K`. -/
theorem _root_.LocallyFinite.finite_image_connectedComponentIn_of_isCompact {s K : Set X}
    (hlf : LocallyFinite (fun C : (connectedComponentIn s '' s) ↦ (C : Set X)))
    (hK : IsCompact K) :
    (connectedComponentIn s '' (s ∩ K)).Finite := by
  simpa only [finite_setOf_connectedComponentIn_inter_nonempty_iff] using
    hlf.finite_nonempty_inter_compact hK

/-- If `U` is a neighborhood of `x ∈ s` such that `s ∩ U` has only finitely many connected
components, then the connected component of `x` in `s ∩ U` belongs to `𝓝[s] x`. -/
theorem _root_.Set.Finite.connectedComponentIn_inter_mem_nhdsWithin {s U : Set X}
    (hfin : (connectedComponentIn (s ∩ U) '' (s ∩ U)).Finite) {x : X} (hx : x ∈ s)
    (hU : U ∈ 𝓝 x) :
    connectedComponentIn (s ∩ U) x ∈ 𝓝[s] x := by
  obtain ⟨O, hOo, hO⟩ := isOpen_induced_iff.1 (hfin.isOpen_preimage_connectedComponentIn x)
  have hCeq : connectedComponentIn (s ∩ U) x = s ∩ (U ∩ O) := by
    apply Set.eq_of_preimage_val_eq_of_subset (connectedComponentIn_subset _ _)
      (inter_subset_inter_right s inter_subset_left)
    simpa only [← inter_assoc, Subtype.preimage_coe_self_inter] using hO.symm
  have hxC : x ∈ connectedComponentIn (s ∩ U) x :=
    mem_connectedComponentIn ⟨hx, mem_of_mem_nhds hU⟩
  rw [hCeq]
  exact inter_mem_nhdsWithin s (Filter.inter_mem hU (hOo.mem_nhds (hCeq ▸ hxC).2.2))

/-- If `s ∩ U` has finitely many connected components for an open set `U`, then every connected
component of `s ∩ U` is relatively open in `s`. -/
theorem _root_.Set.Finite.isOpen_preimage_connectedComponentIn_inter {s U : Set X}
    (hfin : (connectedComponentIn (s ∩ U) '' (s ∩ U)).Finite) (hUo : IsOpen U) (x : X) :
    IsOpen ((Subtype.val : s → X) ⁻¹' connectedComponentIn (s ∩ U) x) := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  rw [mem_preimage] at hy
  rw [nhds_subtype_eq_comap_nhdsWithin, connectedComponentIn_eq hy]
  exact Filter.preimage_mem_comap (hfin.connectedComponentIn_inter_mem_nhdsWithin y.property
    (hUo.mem_nhds (connectedComponentIn_subset _ _ hy).2))

end TauCeti
