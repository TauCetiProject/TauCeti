/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.ConnectedComponents

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Connected.CardComponents
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocalAtTarget
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Preconnected
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Connected.TotallyDisconnected

/-!
# Connectedness of topological groups

This file derives connectedness of a group from preconnectedness of a subgroup and its coset
quotient, and develops the identity component `Subgroup.connectedComponentOfOne G` of a topological
group `G`: it is a closed, connected, normal subgroup, equal to `G` exactly when `G` is connected,
it lies in every open subgroup, continuous homomorphisms preserve it, a continuous homomorphism with
totally disconnected range is trivial on it, a continuous homomorphism from a connected group with
open range is onto it, and the quotient of `G` by it is totally disconnected.
Thus a group whose quotient by its identity component is compact is an extension of a profinite
group by a connected one, and a compact, locally connected group has finitely many components.
A group with a totally disconnected open subgroup is totally disconnected.
Twenty-three of these results also have additive versions, for the identity component
`AddSubgroup.connectedComponentOfZero` of an additive topological group:
`Subgroup.coe_connectedComponentOfOne`, `Subgroup.mem_connectedComponentOfOne_iff`,
`Subgroup.connectedComponentOfOne_le_of_isOpen`, `Subgroup.totallyDisconnectedSpace_of_isOpen`,
`Subgroup.connectedComponentOfOne_eq_top`, `Subgroup.connectedComponentOfOne_eq_top_iff`,
`Subgroup.connectedSpace_iff_subsingleton_quotient_connectedComponentOfOne`,
`Subgroup.smul_connectedComponentOfOne`, `Subgroup.connectedComponentOfOne_eq_bot`,
`Subgroup.connectedSpace_connectedComponentOfOne`, `Subgroup.compactSpace_connectedComponentOfOne`,
`Subgroup.locallyCompactSpace_connectedComponentOfOne`,
`Subgroup.finite_quotient_connectedComponentOfOne`, `Subgroup.map_connectedComponentOfOne_le`,
`Subgroup.map_connectedComponentOfOne_eq_of_isOpenMap`,
`MonoidHom.range_eq_connectedComponentOfOne`, `Subgroup.isClosed_connectedComponentOfOne`,
`Subgroup.normal_connectedComponentOfOne`, `ContinuousMonoidHom.connectedComponentOfOne_le_ker`,
`ContinuousMonoidHom.connectedComponentOfOne_le_ker_of_finite_range`,
`QuotientGroup.totallyDisconnectedSpace_connectedComponentOfOne`,
`MonoidHom.map_connectedComponentOfOne_eq_of_finite_ker` and
`Subgroup.map_ambientConnectedComponentOfOne_comap`.
Finally, the image of a path connected subgroup under a continuous homomorphism is path connected.

## Main results

* `Subgroup.ambientConnectedComponentOfOne_eq_map` identifies the ambient identity
  component of a subgroup with the image of its identity component under inclusion.
* `Subgroup.sigmaCompactSpace_ambientConnectedComponentOfOne` gives σ-compactness
  of this image for a σ-compact subgroup.

* `Subgroup.connectedSpace_of_quotient`: a group with continuous left translations is
  connected when a subgroup and the corresponding coset quotient are preconnected.
* `Subgroup.connectedComponentOfOne_le_of_isOpen`: an open subgroup contains the identity
  component.
* `Subgroup.totallyDisconnectedSpace_of_isOpen`: a group with a totally disconnected open subgroup
  is totally disconnected.
* `Subgroup.ambientConnectedComponentOfOne`: the identity component of a subgroup, as a subgroup of
  the ambient group, with carrier `connectedComponentIn H 1`; it is closed when `H` is,
  compact when `H` is, and preserved by continuous self-maps of `G` that preserve `H` and fix `1`
  (`Subgroup.mapsTo_ambientConnectedComponentOfOne`). The connected component of `x ∈ H` in `H` is
  the coset `x • H⁰` (`Subgroup.mem_connectedComponentIn_iff`).
* `Subgroup.mem_ambientConnectedComponentOfOne_conj_iff`: the identity component of a conjugate
  subgroup `g H g⁻¹` is the conjugate of the identity component of `H`.
* `TauCeti.exists_pow_mem_connectedComponentOfOne`: in a group with finitely many connected
  components, some positive power of each element lies in the identity component.
* `Subgroup.connectedSpace_connectedComponentOfOne`,
  `Subgroup.compactSpace_connectedComponentOfOne`: the identity component is connected, and compact
  when the group is.
* `Subgroup.connectedComponentOfOne_eq_top_iff`: the identity component is the whole group exactly
  when the group is connected.
* `Subgroup.connectedSpace_iff_subsingleton_quotient_connectedComponentOfOne`: the group is
  connected exactly when its quotient by the identity component is trivial.
* `Subgroup.smul_connectedComponentOfOne`: the coset `g • G⁰` is the connected component of `g`.
* `Subgroup.connectedComponentOfOne_eq_bot`: a totally disconnected group has trivial identity
  component.
* `Subgroup.finite_quotient_connectedComponentOfOne`: a compact, locally connected group has
  finitely many connected components.
* `Subgroup.locallyCompactSpace_connectedComponentOfOne`: the identity component of a locally
  compact group is locally compact.
* `Subgroup.closure_eq_connectedComponentOfOne_of_mem_nhds_one_of_subset`: a neighbourhood of
  `1` inside the identity component generates it.
* `Subgroup.closure_eq_top_of_mem_nhds_one`: a preconnected topological group is generated by any
  neighbourhood of `1`.
* `Submonoid.eq_top_of_mem_nhds_one`: in a preconnected topological group a submonoid that is a
  neighbourhood of `1` is the whole group.
* `Submonoid.eq_top_of_isClosed_of_finite_cover_of_pow_mem` gives a criterion for a closed submonoid
  in terms of a finite cover by translates. It uses only continuous left translations.
* `Joined.inv_mul_mem_connectedComponentOfOne`: elements joined by a path differ by an element of
  the identity component.
* `Subgroup.mem_connectedComponentOfOne_iff_joined`: in a locally path-connected group, the
  identity component consists of the elements joined to `1` by a path.
* `Subgroup.map_connectedComponentOfOne_le`: a continuous homomorphism maps the identity
  component into the identity component.
* `Subgroup.map_connectedComponentOfOne_eq_of_isOpenMap`: a continuous open homomorphism from a
  locally connected group maps the identity component onto the identity component.
* `ContinuousMonoidHom.mem_connectedComponentOfOne`: a continuous homomorphism from a
  preconnected monoid takes values in the identity component.
* `ContinuousMonoidHom.connectedComponentOfOne_le_ker`: a continuous homomorphism with totally
  disconnected range is trivial on the identity component. By
  `ContinuousMonoidHom.connectedComponentOfOne_le_ker_of_finite_range` this applies to continuous
  homomorphisms with finite range to a `T₁` monoid.
* `MonoidHom.range_eq_connectedComponentOfOne` and
  `AddMonoidHom.range_eq_connectedComponentOfZero`: a continuous homomorphism with open range,
  whose kernel and the identity component of its source generate the source, is onto the identity
  component of its target.
* `MonoidHom.map_connectedComponentOfOne_eq_of_finite_ker`: an open continuous homomorphism with
  finite kernel maps the identity component onto the identity component.
* `Subgroup.map_ambientConnectedComponentOfOne_comap`: such a homomorphism `f`, open as a map onto
  its range, maps the identity component of `f⁻¹(C)` onto that of `C ∩ f(G)`.
* `Subgroup.exists_isPreconnected_of_mem_ambientConnectedComponentOfOne`: for commuting σ-compact
  subgroups `A` and `N` with finite intersection whose product is a Hausdorff Baire space, an
  element of the identity component of `C ∩ A N` is the product of a pair in a connected set of
  pairs that contains `(1, 1)` and has all its products in `C`.
* `IsPreconnected.commute_fst_of_forall_commute_mul`: for normal subgroups `A` and `N` with totally
  disconnected intersection, an element that commutes with the products of the pairs in a connected
  subset of `A × N` containing `(1, 1)` commutes with their first components.
* `ContinuousMulEquiv.map_connectedComponentOfOne`: a continuous multiplicative equivalence maps
  the identity component onto the identity component.
* `ContinuousMulEquiv.connectedComponentOfOneCongr`: the isomorphism `G⁰ ≃ₜ* G'⁰` of identity
  components induced by an isomorphism `G ≃ₜ* G'`.
* `QuotientGroup.totallyDisconnectedSpace_connectedComponentOfOne`: the quotient of a
  topological group by its identity component is totally disconnected.
* `Subgroup.pathConnectedSpace_map`: a continuous homomorphism maps a path connected subgroup
  onto a path connected subgroup.

## References

* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis I*, Theorem 7.3.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 7.14 (a connected Lie group
  is generated by any neighbourhood of the identity; the argument is purely topological).
-/

public section

open Set
open scoped Topology

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousConstSMul G G]

/-- A group with continuous left translations is connected when a subgroup and its coset quotient
are preconnected. -/
theorem _root_.Subgroup.connectedSpace_of_quotient (H : Subgroup G) [PreconnectedSpace H]
    [PreconnectedSpace (G ⧸ H)] : ConnectedSpace G := by
  rw [connectedSpace_iff_univ]
  -- Each fiber of the quotient projection is a left translate of `H`.
  have hfiber : ∀ q : G ⧸ H, IsConnected (QuotientGroup.mk ⁻¹' {q}) := by
    intro q
    refine QuotientGroup.induction_on q ?_
    intro g
    have hrange : IsConnected (Set.range fun h : H => g * (h : G)) :=
      ⟨Set.range_nonempty _,
        isPreconnected_range ((continuous_const_smul g).comp continuous_subtypeVal)⟩
    convert hrange using 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_range]
    constructor
    · intro hx
      have hxH : g⁻¹ * x ∈ H := by
        simpa only [mul_inv_rev, inv_inv] using H.inv_mem (QuotientGroup.eq.mp hx)
      exact ⟨⟨g⁻¹ * x, hxH⟩, by simp⟩
    · rintro ⟨h, rfl⟩
      apply QuotientGroup.eq.mpr
      convert H.inv_mem h.property using 1
      simp
  -- Pull connectedness of the whole quotient back through the quotient projection.
  have hquot : IsConnected (Set.univ : Set (G ⧸ H)) :=
    ⟨Set.univ_nonempty, isPreconnected_univ⟩
  have huniv := (QuotientGroup.isQuotientMap_mk H).isCoinducing.isConnected_preimage_of_isClosed
    hfiber isClosed_univ hquot
  simpa using huniv

section IdentityComponent

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The underlying set of the identity component is the connected component of `1`. -/
@[to_additive (attr := simp) /-- The underlying set of the identity component of an additive
topological group is the connected component of `0`. -/]
theorem _root_.Subgroup.coe_connectedComponentOfOne :
    (Subgroup.connectedComponentOfOne G : Set G) = connectedComponent 1 :=
  (rfl)

/-- An element lies in the identity component exactly when it lies in the connected component
of `1`. -/
@[to_additive (attr := simp) /-- An element lies in the identity component of an additive
topological group exactly when it lies in the connected component of `0`. -/]
theorem _root_.Subgroup.mem_connectedComponentOfOne_iff {g : G} :
    g ∈ Subgroup.connectedComponentOfOne G ↔ g ∈ connectedComponent 1 :=
  Iff.rfl

/-- The identity component of a topological group is closed. -/
@[to_additive /-- The identity component of an additive topological group is closed. -/]
instance _root_.Subgroup.isClosed_connectedComponentOfOne :
    IsClosed (Subgroup.connectedComponentOfOne G : Set G) :=
  isClosed_connectedComponent

/-- The identity component of a topological group is normal. -/
@[to_additive /-- The identity component of an additive topological group is normal. -/]
instance _root_.Subgroup.normal_connectedComponentOfOne :
    (Subgroup.connectedComponentOfOne G).Normal where
  conj_mem n hn g := by
    -- Conjugation is a homeomorphism fixing `1`, so it preserves its connected component.
    have h := (IsTopologicalGroup.continuous_conj g).mapsTo_connectedComponent 1 hn
    rwa [mul_one, mul_inv_cancel] at h

/-- An open subgroup of a topological group contains the identity component. -/
@[to_additive /-- An open subgroup of an additive topological group contains the identity
component. -/]
theorem _root_.Subgroup.connectedComponentOfOne_le_of_isOpen {H : Subgroup G}
    (hH : IsOpen (H : Set G)) : Subgroup.connectedComponentOfOne G ≤ H :=
  -- An open subgroup is also closed, so the connected component of `1` cannot leave it.
  fun _ hg ↦ IsClopen.connectedComponent_subset ⟨H.isClosed_of_isOpen hH, hH⟩ H.one_mem hg

/-- A topological group with a totally disconnected open subgroup `H` is totally disconnected: the
connected component of `1` lies in `H`, where it is preconnected, hence a single point. -/
@[to_additive /-- An additive topological group with a totally disconnected open additive subgroup
`H` is totally disconnected. -/]
theorem _root_.Subgroup.totallyDisconnectedSpace_of_isOpen {H : Subgroup G}
    (hH : IsOpen (H : Set G)) [TotallyDisconnectedSpace H] : TotallyDisconnectedSpace G := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  have hsub : connectedComponent (1 : G) ⊆ Set.range ((↑) : H → G) := by
    rw [Subtype.range_coe, ← Subgroup.coe_connectedComponentOfOne]
    exact Subgroup.connectedComponentOfOne_le_of_isOpen hH
  have hpre : IsPreconnected (((↑) : H → G) ⁻¹' connectedComponent 1) :=
    isPreconnected_connectedComponent.preimage_of_isOpenMap Subtype.val_injective
      hH.isOpenMap_subtypeVal hsub
  refine Set.Subsingleton.eq_singleton_of_mem (fun x hx y hy ↦ ?_) mem_connectedComponent
  obtain ⟨x, rfl⟩ := hsub hx
  obtain ⟨y, rfl⟩ := hsub hy
  exact congrArg Subtype.val (hpre.subsingleton hx hy)

/-- The identity component of a subgroup `H`, as a subgroup of the ambient group: the image of
the identity component of `H` under the inclusion. -/
@[to_additive /-- The connected component of zero in an additive subgroup,
viewed as a subgroup of the ambient group. -/]
def _root_.Subgroup.ambientConnectedComponentOfOne (H : Subgroup G) : Subgroup G :=
  (Subgroup.connectedComponentOfOne H).map H.subtype

/-- Unfold the ambient identity component as the image under the inclusion. -/
@[to_additive /-- Unfold the ambient connected component of zero as the image under the
inclusion. -/]
theorem _root_.Subgroup.ambientConnectedComponentOfOne_eq_map (H : Subgroup G) :
    H.ambientConnectedComponentOfOne = (Subgroup.connectedComponentOfOne H).map H.subtype := (rfl)

/-- Membership in the identity component of a subgroup `H`, viewed in the ambient group. -/
@[to_additive (attr := simp)]
theorem _root_.Subgroup.mem_ambientConnectedComponentOfOne {H : Subgroup G} {g : G} :
    g ∈ H.ambientConnectedComponentOfOne ↔
      ∃ x ∈ Subgroup.connectedComponentOfOne H, (x : G) = g :=
  Subgroup.mem_map

/-- The carrier of `Subgroup.ambientConnectedComponentOfOne H` is the connected component of `1`
in `H`. -/
@[to_additive (attr := simp)]
theorem _root_.Subgroup.coe_ambientConnectedComponentOfOne (H : Subgroup G) :
    (H.ambientConnectedComponentOfOne : Set G) = connectedComponentIn (H : Set G) 1 := by
  rw [connectedComponentIn_eq_image H.one_mem]
  exact Subgroup.coe_map _ _

/-- The identity component of a subgroup is contained in it. -/
@[to_additive]
theorem _root_.Subgroup.ambientConnectedComponentOfOne_le (H : Subgroup G) :
    H.ambientConnectedComponentOfOne ≤ H :=
  Subgroup.map_subtype_le _

/-- The identity component of a subgroup is preconnected. -/
@[to_additive]
theorem _root_.Subgroup.isPreconnected_ambientConnectedComponentOfOne (H : Subgroup G) :
    IsPreconnected (H.ambientConnectedComponentOfOne : Set G) := by
  rw [Subgroup.coe_ambientConnectedComponentOfOne]
  exact isPreconnected_connectedComponentIn

@[to_additive]
instance _root_.Subgroup.connectedSpace_ambientConnectedComponentOfOne (H : Subgroup G) :
    ConnectedSpace H.ambientConnectedComponentOfOne :=
  isConnected_iff_connectedSpace.mp
    ⟨⟨1, H.ambientConnectedComponentOfOne.one_mem⟩,
      H.isPreconnected_ambientConnectedComponentOfOne⟩

/-- The ambient identity component of a σ-compact subgroup is σ-compact. -/
instance _root_.Subgroup.sigmaCompactSpace_ambientConnectedComponentOfOne (H : Subgroup G)
    [SigmaCompactSpace H] : SigmaCompactSpace H.ambientConnectedComponentOfOne := by
  apply isSigmaCompact_iff_sigmaCompactSpace.mp
  rw [Subgroup.ambientConnectedComponentOfOne_eq_map, Subgroup.coe_map]
  exact IsSigmaCompact.image (continuous_subtypeVal : Continuous (Subtype.val : H → G))
    (isSigmaCompact_iff_sigmaCompactSpace.mpr
      (Subgroup.isClosed_connectedComponentOfOne (G := H)).sigmaCompactSpace)

@[to_additive]
instance _root_.Subgroup.connectedSpace_topologicalClosure (U : Subgroup G) [ConnectedSpace U] :
    ConnectedSpace U.topologicalClosure := by
  have hU : IsConnected (U : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  apply isConnected_iff_connectedSpace.mp
  rw [Subgroup.topologicalClosure_coe]
  exact hU.closure

/-- Every connected subgroup of `H` lies in its identity component. -/
@[to_additive]
theorem _root_.Subgroup.le_ambientConnectedComponentOfOne {U H : Subgroup G}
    [ConnectedSpace U] (h : U ≤ H) : U ≤ H.ambientConnectedComponentOfOne := by
  rw [← SetLike.coe_subset_coe, Subgroup.coe_ambientConnectedComponentOfOne]
  have hU : IsPreconnected (U : Set G) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  exact hU.subset_connectedComponentIn U.one_mem (SetLike.coe_subset_coe.mpr h)

/-- A continuous map from a preconnected space into a subgroup `H` that takes the value `1` takes
all its values in the identity component of `H`. -/
@[to_additive /-- A continuous map from a preconnected space into an additive subgroup `H` that
takes the value `0` takes all its values in the identity component of `H`. -/]
theorem _root_.Subgroup.mem_ambientConnectedComponentOfOne_of_continuous {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] {H : Subgroup G} {f : X → G} (hf : Continuous f)
    (hfH : ∀ x, f x ∈ H) {x₀ : X} (h1 : f x₀ = 1) (x : X) :
    f x ∈ H.ambientConnectedComponentOfOne := by
  rw [← SetLike.mem_coe, Subgroup.coe_ambientConnectedComponentOfOne]
  exact (isPreconnected_range hf).subset_connectedComponentIn ⟨x₀, h1⟩
    (Set.range_subset_iff.2 hfH) ⟨x, rfl⟩

/-- The identity component of a closed subgroup is closed. -/
@[to_additive]
theorem _root_.Subgroup.isClosed_ambientConnectedComponentOfOne {H : Subgroup G}
    (hH : IsClosed (H : Set G)) : IsClosed (H.ambientConnectedComponentOfOne : Set G) := by
  rw [Subgroup.coe_ambientConnectedComponentOfOne]
  exact hH.connectedComponentIn

/-- The identity component of a compact subgroup is compact. -/
@[to_additive]
theorem _root_.Subgroup.isCompact_ambientConnectedComponentOfOne {H : Subgroup G}
    (hH : IsCompact (H : Set G)) : IsCompact (H.ambientConnectedComponentOfOne : Set G) := by
  rw [Subgroup.coe_ambientConnectedComponentOfOne]
  exact hH.connectedComponentIn 1

/-- A continuous self-map of `G` that maps a subgroup `H` into itself and fixes `1` maps the
identity component of `H` into itself. -/
theorem _root_.Subgroup.mapsTo_ambientConnectedComponentOfOne {H : Subgroup G} {f : G → G}
    (hf : Continuous f) (hfH : Set.MapsTo f H H) (hf1 : f 1 = 1) :
    Set.MapsTo f H.ambientConnectedComponentOfOne H.ambientConnectedComponentOfOne := by
  rw [Subgroup.coe_ambientConnectedComponentOfOne]
  have h := (hf.continuousOn.mapsTo_connectedComponentIn H.one_mem).mono_right
    (connectedComponentIn_mono _ (Set.mapsTo_iff_image_subset.1 hfH))
  rwa [hf1] at h

open scoped Pointwise in
/-- **Components of a subgroup are cosets of its identity component**: for `x ∈ H`, `y` lies in the
connected component of `x` in `H` if and only if `x⁻¹ * y` lies in the identity component of `H`. -/
@[to_additive /-- For `x ∈ H`, `y` lies in the connected component of `x` in the additive subgroup
`H` if and only if `-x + y` lies in the identity component of `H`. -/]
theorem _root_.Subgroup.mem_connectedComponentIn_iff {H : Subgroup G} {x y : G} (hx : x ∈ H) :
    y ∈ connectedComponentIn (H : Set G) x ↔ x⁻¹ * y ∈ H.ambientConnectedComponentOfOne := by
  have hH : Homeomorph.mulLeft x⁻¹ '' (H : Set G) = H := by
    simpa only [Homeomorph.coe_mulLeft, ← Set.image_smul, smul_eq_mul] using
      smul_coe_set (inv_mem hx)
  have h := (Homeomorph.mulLeft x⁻¹).image_connectedComponentIn (s := (H : Set G)) hx
  rw [hH] at h
  simp only [Homeomorph.coe_mulLeft, inv_mul_cancel] at h
  rw [← SetLike.mem_coe, Subgroup.coe_ambientConnectedComponentOfOne, ← h,
    (mul_right_injective x⁻¹).mem_set_image]

/-- **Identity components of conjugate subgroups.** If the members of `K` are the conjugates
`g x g⁻¹` of the members `x` of `H`, then the members of the identity component of `K` are the
conjugates of the members of the identity component of `H`. -/
theorem _root_.Subgroup.mem_ambientConnectedComponentOfOne_conj_iff {H K : Subgroup G} {g : G}
    (hK : ∀ x, x ∈ K ↔ g⁻¹ * x * g ∈ H) {x : G} :
    x ∈ K.ambientConnectedComponentOfOne ↔ g⁻¹ * x * g ∈ H.ambientConnectedComponentOfOne := by
  -- Conjugation `x ↦ g⁻¹ x g` is a homeomorphism carrying `K` onto `H` and fixing `1`.
  let e : G ≃ₜ G := (Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g)
  have he (y : G) : e y = g⁻¹ * y * g := rfl
  have hKH : e '' (K : Set G) = H := by
    ext y
    rw [e.image_eq_preimage_symm, Set.mem_preimage, SetLike.mem_coe, hK, ← he, e.apply_symm_apply,
      SetLike.mem_coe]
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, Subgroup.coe_ambientConnectedComponentOfOne,
    Subgroup.coe_ambientConnectedComponentOfOne, ← he, ← e.injective.mem_set_image,
    e.image_connectedComponentIn K.one_mem, hKH, he 1, mul_one, inv_mul_cancel]

/-- Every element that normalizes a subgroup also normalizes its identity component. -/
theorem _root_.Subgroup.normalizer_le_normalizer_ambientConnectedComponentOfOne
    (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤
      Subgroup.normalizer (H.ambientConnectedComponentOfOne : Set G) := by
  rw [Subgroup.le_normalizer_iff]
  intro g hg
  have h : MapsTo (MulAut.conj g) H H := fun _ hx ↦ (Subgroup.mem_normalizer_iff.mp hg _).mp hx
  exact Subgroup.mapsTo_ambientConnectedComponentOfOne
    (IsTopologicalGroup.continuous_conj g) h (by simp)

open scoped Pointwise in
/-- In a topological group with finitely many connected components, some positive power of each
element lies in the identity component. -/
theorem exists_pow_mem_connectedComponentOfOne [Finite (ConnectedComponents G)] (p : G) :
    ∃ m : ℕ, 0 < m ∧ p ^ m ∈ Subgroup.connectedComponentOfOne G := by
  -- Two powers `p ^ i` and `p ^ j` with `i < j` lie in the same component, so `p ^ (j - i)` lies
  -- in the component of `1`.
  have key (i j : ℕ) (hij : i < j)
      (h : ConnectedComponents.mk (p ^ i) = ConnectedComponents.mk (p ^ j)) :
      ∃ m : ℕ, 0 < m ∧ p ^ m ∈ Subgroup.connectedComponentOfOne G := by
    refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
    have hj : p ^ j ∈ p ^ i • connectedComponent (1 : G) := by
      rw [smul_connectedComponent, mul_one]
      exact ConnectedComponents.coe_eq_coe.1 h ▸ mem_connectedComponent
    have heq : (p ^ i)⁻¹ • p ^ j = p ^ (j - i) := by
      rw [smul_eq_mul, inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' hij.le]
    rw [Subgroup.mem_connectedComponentOfOne_iff, ← heq]
    exact Set.mem_smul_set_iff_inv_smul_mem.1 hj
  obtain ⟨i, j, hij, h⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun k : ℕ ↦ ConnectedComponents.mk (p ^ k)
  rcases hij.lt_or_gt with hij | hij
  · exact key i j hij h
  · exact key j i hij h.symm

/-- In a preconnected topological group the identity component is the whole group. -/
@[to_additive (attr := simp) /-- In a preconnected additive topological group the identity
component is the whole group. -/]
theorem _root_.Subgroup.connectedComponentOfOne_eq_top [PreconnectedSpace G] :
    Subgroup.connectedComponentOfOne G = ⊤ :=
  Subgroup.coe_eq_univ.mp
    ((Subgroup.coe_connectedComponentOfOne (G := G)).trans
      (PreconnectedSpace.connectedComponent_eq_univ 1))

/-- The identity component of a topological group is the whole group exactly when the group is
connected. -/
@[to_additive /-- The identity component of an additive topological group is the whole group
exactly when the group is connected. -/]
theorem _root_.Subgroup.connectedComponentOfOne_eq_top_iff :
    Subgroup.connectedComponentOfOne G = ⊤ ↔ ConnectedSpace G := by
  refine ⟨fun h ↦ connectedSpace_iff_connectedComponent.mpr ⟨1, ?_⟩,
    fun _ ↦ Subgroup.connectedComponentOfOne_eq_top⟩
  rw [← Subgroup.coe_connectedComponentOfOne, h, Subgroup.coe_top]

/-- A topological group is connected exactly when its quotient by the identity component is
trivial. -/
@[to_additive /-- An additive topological group is connected exactly when its quotient by the
identity component is trivial. -/]
theorem _root_.Subgroup.connectedSpace_iff_subsingleton_quotient_connectedComponentOfOne :
    ConnectedSpace G ↔ Subsingleton (G ⧸ Subgroup.connectedComponentOfOne G) := by
  rw [QuotientGroup.subsingleton_iff, Subgroup.connectedComponentOfOne_eq_top_iff]

open scoped Pointwise in
/-- The left coset `g • G⁰` of the identity component is the connected component of `g`. -/
@[to_additive /-- The coset `g +ᵥ G⁰` of the identity component of an additive topological group
is the connected component of `g`. -/]
theorem _root_.Subgroup.smul_connectedComponentOfOne (g : G) :
    g • (Subgroup.connectedComponentOfOne G : Set G) = connectedComponent g := by
  rw [Subgroup.coe_connectedComponentOfOne, smul_connectedComponent, mul_one]

/-- The identity component of a totally disconnected topological group is trivial. -/
@[to_additive (attr := simp) /-- The identity component of a totally disconnected additive
topological group is trivial. -/]
theorem _root_.Subgroup.connectedComponentOfOne_eq_bot [TotallyDisconnectedSpace G] :
    Subgroup.connectedComponentOfOne G = ⊥ :=
  SetLike.coe_injective (by
    rw [Subgroup.coe_connectedComponentOfOne, connectedComponent_eq_singleton, Subgroup.coe_bot])

/-- The identity component of a topological group is connected. -/
@[to_additive /-- The identity component of an additive topological group is connected. -/]
instance _root_.Subgroup.connectedSpace_connectedComponentOfOne :
    ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
  isConnected_iff_connectedSpace.mp isConnected_connectedComponent

/-- The identity component of a compact topological group is compact. -/
@[to_additive /-- The identity component of a compact additive topological group is compact. -/]
instance _root_.Subgroup.compactSpace_connectedComponentOfOne [CompactSpace G] :
    CompactSpace (Subgroup.connectedComponentOfOne G) :=
  isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact

/-- The identity component of a locally compact topological group is locally compact. -/
@[to_additive /-- The identity component of a locally compact additive topological group is locally
compact. -/]
instance _root_.Subgroup.locallyCompactSpace_connectedComponentOfOne [LocallyCompactSpace G] :
    LocallyCompactSpace (Subgroup.connectedComponentOfOne G) :=
  isClosed_connectedComponent.isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- A locally connected group has a discrete component group. -/
@[to_additive /-- A locally connected additive group has a discrete component group. -/]
instance _root_.QuotientGroup.discreteTopology_connectedComponentOfOne
    [LocallyConnectedSpace G] : DiscreteTopology (G ⧸ Subgroup.connectedComponentOfOne G) :=
  QuotientGroup.discreteTopology isOpen_connectedComponent

/-- A separable locally connected group has countably many components. -/
@[to_additive /-- A separable locally connected additive group has countably many components. -/]
instance _root_.Subgroup.countable_quotient_connectedComponentOfOne
    [LocallyConnectedSpace G] [TopologicalSpace.SeparableSpace G] :
    Countable (G ⧸ Subgroup.connectedComponentOfOne G) :=
  QuotientGroup.countable_of_isOpen isOpen_connectedComponent

/-- A compact, locally connected topological group has finitely many connected components: its
identity component is an open subgroup. -/
@[to_additive /-- A compact, locally connected additive topological group has finitely many
connected components: its identity component is an open subgroup. -/]
instance _root_.Subgroup.finite_quotient_connectedComponentOfOne [CompactSpace G]
    [LocallyConnectedSpace G] : Finite (G ⧸ Subgroup.connectedComponentOfOne G) :=
  Subgroup.quotient_finite_of_isOpen _ isOpen_connectedComponent

/-- A subgroup that is a neighbourhood of `1` contains the identity component. -/
theorem _root_.Subgroup.connectedComponentOfOne_le_of_mem_nhds_one {H : Subgroup G}
    (hH : (H : Set G) ∈ 𝓝 (1 : G)) : Subgroup.connectedComponentOfOne G ≤ H :=
  Subgroup.connectedComponentOfOne_le_of_isOpen (H.isOpen_of_mem_nhds hH)

/-- A neighbourhood of `1` contained in the identity component generates the identity
component. -/
theorem _root_.Subgroup.closure_eq_connectedComponentOfOne_of_mem_nhds_one_of_subset {s : Set G}
    (hs : s ∈ 𝓝 (1 : G)) (hsub : s ⊆ Subgroup.connectedComponentOfOne G) :
    Subgroup.closure s = Subgroup.connectedComponentOfOne G :=
  le_antisymm ((Subgroup.closure_le _).mpr hsub)
    (Subgroup.connectedComponentOfOne_le_of_mem_nhds_one
      (Filter.mem_of_superset hs Subgroup.subset_closure))

/-- A preconnected topological group is generated by any neighbourhood of `1`. -/
theorem _root_.Subgroup.closure_eq_top_of_mem_nhds_one [PreconnectedSpace G] {s : Set G}
    (hs : s ∈ 𝓝 (1 : G)) : Subgroup.closure s = ⊤ := by
  rw [← Subgroup.connectedComponentOfOne_eq_top]
  exact Subgroup.closure_eq_connectedComponentOfOne_of_mem_nhds_one_of_subset hs
    (by rw [Subgroup.connectedComponentOfOne_eq_top]; exact fun _ _ ↦ Subgroup.mem_top _)

open scoped Pointwise in
/-- **A submonoid of a preconnected topological group that is a neighbourhood of `1` is the whole
group.** No closure of `S` under inverses is assumed. -/
theorem _root_.Submonoid.eq_top_of_mem_nhds_one [PreconnectedSpace G] {S : Submonoid G}
    (hS : (S : Set G) ∈ 𝓝 (1 : G)) : S = ⊤ := by
  -- `S ∩ S⁻¹` generates the group, and as a monoid together with its inverse, which lies in `S`
  have htop := Subgroup.closure_eq_top_of_mem_nhds_one (Filter.inter_mem hS (inv_mem_nhds_one G hS))
  refine eq_top_iff.2 fun g _ ↦ ?_
  have hg : g ∈ (Subgroup.closure ((S : Set G) ∩ (S : Set G)⁻¹)).toSubmonoid := by
    rw [htop]
    exact Subgroup.mem_top g
  rw [Subgroup.closure_toSubmonoid] at hg
  refine Submonoid.closure_le.2 ?_ hg
  rintro x (hx | hx)
  · exact hx.1
  · simpa using hx.2

open Filter in
/-- Let finitely many left translates of a closed submonoid cover a preconnected group.
If each translating element has a positive power in the submonoid, it is the whole group. -/
theorem _root_.Submonoid.eq_top_of_isClosed_of_finite_cover_of_pow_mem {K ι : Type*}
    [Group K] [TopologicalSpace K] [SeparatelyContinuousMul K] [PreconnectedSpace K]
    {M : Submonoid K} (hc : IsClosed (M : Set K)) [Finite ι] {r : ι → K}
    (hpow : ∀ i, ∃ m : ℕ, 0 < m ∧ r i ^ m ∈ M)
    (hcov : ∀ b : K, ∃ i, (r i)⁻¹ * b ∈ M) : M = ⊤ := by
  have hleft (a : K) : Continuous (fun b : K ↦ a⁻¹ * b) := continuous_const_mul _
  have hmem (i : ι) (ha : (r i)⁻¹ ∈ M) : r i ∈ M := by
    obtain ⟨_ | n, hn, hp⟩ := hpow i
    · exact (lt_irrefl _ hn).elim
    simpa [pow_succ] using M.mul_mem (M.pow_mem ha n) hp
  have hnear : ∀ᶠ b in 𝓝 (1 : K), ∀ i, (r i)⁻¹ * b ∈ M → (r i) ∈ M := by
    apply eventually_all.mpr
    intro i
    by_cases hi : (r i) ∈ M
    · exact Eventually.of_forall fun _ _ ↦ hi
    have h₁ : (r i)⁻¹ * 1 ∈ (M : Set K)ᶜ := by
      rw [mul_one]
      exact fun h ↦ hi (hmem _ h)
    have he : ∀ᶠ b in 𝓝 (1 : K), (r i)⁻¹ * b ∉ M :=
      ((hleft (r i)).tendsto 1) (hc.isOpen_compl.mem_nhds h₁)
    exact he.mono fun _ hb h ↦ (hb h).elim
  have h₁ : ∀ᶠ b in 𝓝 (1 : K), b ∈ M := by
    filter_upwards [hnear] with b hb
    obtain ⟨i, hi⟩ := hcov b
    simpa only [mul_inv_cancel_left] using M.mul_mem (hb i hi) hi
  have ho : IsOpen (M : Set K) := by
    refine isOpen_iff_mem_nhds.mpr fun a ha ↦ ?_
    have ht : Tendsto (fun b : K ↦ a⁻¹ * b) (𝓝 a) (𝓝 1) := by
      simpa only [inv_mul_cancel] using (hleft a).tendsto a
    exact (ht.eventually h₁).mono fun b hb ↦ by
      have hprod := M.mul_mem ha hb
      rw [mul_inv_cancel_left] at hprod
      exact hprod
  have he := IsClopen.eq_univ ⟨hc, ho⟩ ⟨1, M.one_mem⟩
  exact SetLike.coe_injective (he.trans Submonoid.coe_top.symm)

/-- In a topological group, an element joined to `y` differs from it by an element of the
identity component. -/
theorem _root_.Joined.inv_mul_mem_connectedComponentOfOne {x y : G} (h : Joined x y) :
    x⁻¹ * y ∈ Subgroup.connectedComponentOfOne G := by
  have : Joined (1 : G) (x⁻¹ * y) := by
    simpa using h.map (continuous_const.mul continuous_id : Continuous fun z : G ↦ x⁻¹ * z)
  exact pathComponent_subset_component _ this

/-- In a locally path-connected topological group, an element lies in the identity component
exactly when it is joined to `1` by a path. -/
theorem _root_.Subgroup.mem_connectedComponentOfOne_iff_joined [LocallyPathConnectedSpace G]
    {x : G} : x ∈ Subgroup.connectedComponentOfOne G ↔ Joined 1 x := by
  rw [Subgroup.mem_connectedComponentOfOne_iff, ← pathComponent_eq_connectedComponent,
    mem_pathComponent_iff]

/-- A continuous homomorphism maps the identity component into the identity component. -/
@[to_additive /-- A continuous additive homomorphism maps the identity component into the
identity component. -/]
theorem _root_.Subgroup.map_connectedComponentOfOne_le {G' : Type*} [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] {f : G →* G'} (hf : Continuous f) :
    (Subgroup.connectedComponentOfOne G).map f ≤ Subgroup.connectedComponentOfOne G' := by
  rintro _ ⟨g, hg, rfl⟩
  have h := hf.mapsTo_connectedComponent 1 hg
  rwa [map_one] at h

/-- A continuous open homomorphism from a locally connected group maps the identity component onto
the identity component. -/
@[to_additive /-- A continuous open homomorphism from a locally connected additive group maps the
identity component onto the identity component. -/]
theorem _root_.Subgroup.map_connectedComponentOfOne_eq_of_isOpenMap [LocallyConnectedSpace G]
    {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {f : G →* G'}
    (hf : Continuous f) (ho : IsOpenMap f) :
    (Subgroup.connectedComponentOfOne G).map f = Subgroup.connectedComponentOfOne G' :=
  le_antisymm (Subgroup.map_connectedComponentOfOne_le hf) <|
    Subgroup.connectedComponentOfOne_le_of_isOpen <| by
      rw [Subgroup.coe_map]
      exact ho _ isOpen_connectedComponent

/-- A continuous monoid homomorphism from a preconnected monoid to a topological group takes
values in the identity component `Subgroup.connectedComponentOfOne`. -/
theorem _root_.ContinuousMonoidHom.mem_connectedComponentOfOne {M : Type*} [Monoid M]
    [TopologicalSpace M] [PreconnectedSpace M] (f : M →ₜ* G) (x : M) :
    f x ∈ Subgroup.connectedComponentOfOne G := by
  rw [Subgroup.mem_connectedComponentOfOne_iff]
  have hone : (1 : G) ∈ Set.range f := ⟨1, map_one f⟩
  exact (isPreconnected_range f.continuous).subset_connectedComponent hone ⟨x, rfl⟩

/-- If a continuous homomorphism from a preconnected monoid takes values in a subgroup,
its values belong to the identity component of that subgroup. -/
theorem _root_.ContinuousMonoidHom.mk_mem_connectedComponentOfOne {M : Type*} [Monoid M]
    [TopologicalSpace M] [PreconnectedSpace M] (f : M →ₜ* G) {H : Subgroup G}
    (h : ∀ x, f x ∈ H) (x : M) : (⟨f x, h x⟩ : H) ∈ Subgroup.connectedComponentOfOne H := by
  let φ : M →ₜ* H := ⟨f.toMonoidHom.codRestrict H h, f.continuous.subtype_mk h⟩
  exact φ.mem_connectedComponentOfOne x

/-- A continuous homomorphism from a topological group to a monoid is trivial on the identity
component if its range is totally disconnected, for instance if the target is. -/
@[to_additive /-- A continuous homomorphism from an additive topological group to an additive monoid
is trivial on the identity component if its range is totally disconnected, for instance if the
target is. -/]
theorem _root_.ContinuousMonoidHom.connectedComponentOfOne_le_ker {M : Type*} [Monoid M]
    [TopologicalSpace M] (f : G →ₜ* M) (hf : IsTotallyDisconnected (Set.range f)) :
    Subgroup.connectedComponentOfOne G ≤ (f : G →* M).ker := fun _ hg ↦
  hf _ (Set.image_subset_range _ _)
    (isPreconnected_connectedComponent.image _ (map_continuous f).continuousOn)
    (Set.mem_image_of_mem f hg) ⟨1, mem_connectedComponent, map_one f⟩

/-- A continuous homomorphism with finite range from a topological group to a `T₁` monoid is trivial
on the identity component. -/
@[to_additive /-- A continuous homomorphism with finite range from an additive topological group to
a `T₁` additive monoid is trivial on the identity component. -/]
theorem _root_.ContinuousMonoidHom.connectedComponentOfOne_le_ker_of_finite_range {M : Type*}
    [Monoid M] [TopologicalSpace M] [T1Space M] (f : G →ₜ* M) (hf : (Set.range f).Finite) :
    Subgroup.connectedComponentOfOne G ≤ (f : G →* M).ker :=
  f.connectedComponentOfOne_le_ker hf.isDiscrete.isTotallyDisconnected

/-- A continuous homomorphism with open range is onto the identity component of its target,
provided its kernel and the identity component of its source generate the source. The latter
holds, for instance, when the source is connected. -/
@[to_additive /-- A continuous additive homomorphism with open range is onto the identity
component of its target, provided its kernel and the identity component of its source generate
the source. The latter holds, for instance, when the source is connected. -/]
theorem _root_.MonoidHom.range_eq_connectedComponentOfOne {G' : Type*} [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] {f : G →* G'} (hf : Continuous f)
    (hopen : IsOpen (f.range : Set G')) (hgen : Subgroup.connectedComponentOfOne G ⊔ f.ker = ⊤) :
    f.range = Subgroup.connectedComponentOfOne G' := by
  refine le_antisymm ?_ (Subgroup.connectedComponentOfOne_le_of_isOpen hopen)
  rw [MonoidHom.range_eq_map, ← hgen, Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).mpr le_rfl,
    sup_bot_eq]
  exact Subgroup.map_connectedComponentOfOne_le hf

/-- An open homomorphism with finite kernel to a connected group maps the identity component onto
the whole group. -/
@[to_additive /-- An open additive homomorphism with finite kernel to a connected additive group
maps the connected component of zero onto the whole group. -/]
private theorem map_connectedComponentOfOne_eq_top_of_finite_ker {G' : Type*} [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] [PreconnectedSpace G'] {f : G →* G'}
    (hopen : IsOpenMap f) [Finite f.ker] :
    (Subgroup.connectedComponentOfOne G).map f = ⊤ := by
  have hsurj := f.surjective_of_isOpenMap hopen
  have hclosed : IsClosedMap f := fun A hA ↦ isOpen_compl_iff.mp <| by
    rw [← image_preimage_eq (f '' A)ᶜ hsurj, preimage_compl, f.preimage_image_eq_mul_ker]
    exact hopen _ (hA.mul_right_of_isCompact (toFinite _).isCompact).isOpen_compl
  have : ConnectedSpace G' := { toNonempty := ⟨1⟩ }
  -- The source has finitely many components, so its identity component is clopen, and so is the
  -- image of this component.
  have : Finite (ConnectedComponents G) :=
    hopen.finite_connectedComponents_of_finite_preimage_singleton_of_connectedSpace hclosed
      (y := 1) (toFinite (f.ker : Set G))
  have h1 : IsOpen (connectedComponent (1 : G)) :=
    ConnectedComponents.discreteTopology_iff.mp inferInstance 1
  refine SetLike.coe_injective ?_
  rw [Subgroup.coe_map, Subgroup.coe_connectedComponentOfOne, Subgroup.coe_top]
  exact IsClopen.eq_univ ⟨hclosed _ isClosed_connectedComponent, hopen _ h1⟩
    ((connectedComponent_nonempty).image f)

/-- An open continuous homomorphism with finite kernel maps the identity component onto the
identity component. No local connectedness is assumed. A discrete kernel does not suffice: in the
connected quotient of `ℝ × ℤ_[p]` by the diagonal copy of `ℤ`, the image of the identity component
`ℝ × 0` is a proper dense subgroup. -/
@[to_additive /-- An open continuous additive homomorphism with finite kernel maps the connected
component of zero onto the connected component of zero. No local connectedness is assumed. A
discrete kernel does not suffice: in the connected quotient of `ℝ × ℤ_[p]` by the diagonal copy of
`ℤ`, the image of the component `ℝ × 0` is a proper dense subgroup. -/]
theorem _root_.MonoidHom.map_connectedComponentOfOne_eq_of_finite_ker {G' : Type*} [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] {f : G →* G'} (hf : Continuous f)
    (hopen : IsOpenMap f) [Finite f.ker] :
    (Subgroup.connectedComponentOfOne G).map f = Subgroup.connectedComponentOfOne G' := by
  refine le_antisymm (Subgroup.map_connectedComponentOfOne_le hf) fun y hy ↦ ?_
  -- Restrict `f` to the preimage of the identity component.
  let C := Subgroup.connectedComponentOfOne G'
  let g : C.comap f →* C := (f.domRestrict _).codRestrict _ fun x ↦ x.property
  have : Finite g.ker := f.finite_ker_codRestrict_domRestrict _ _ _
  -- The domain `C.comap f` of `g` has carrier `f ⁻¹' C` by definition, and on it `g` is the
  -- restriction of `f` to this preimage.
  have hg : ⇑g = (C : Set G').restrictPreimage f := funext fun _ ↦ Subtype.ext rfl
  have hgopen : IsOpenMap g := hg ▸ hopen.restrictPreimage (C : Set G')
  obtain ⟨x, hx, hxy⟩ := (map_connectedComponentOfOne_eq_top_of_finite_ker hgopen).ge
    (Subgroup.mem_top ⟨y, hy⟩)
  exact ⟨x, Subgroup.map_connectedComponentOfOne_le (f := (Subgroup.subtype _))
    continuous_subtypeVal ⟨x, hx, rfl⟩, congrArg Subtype.val hxy⟩

/-- Let `f : G →* G'` be continuous with finite kernel and open as a map onto its range, and let
`C` be a subgroup of `G'`. The identity component of `f ⁻¹(C)` is mapped onto the identity component
of `C ∩ f(G)`. -/
@[to_additive /-- Let `f : G →+ G'` be continuous with finite kernel and open as a map onto its
range, and let `C` be an additive subgroup of `G'`. The connected component of zero of `f ⁻¹(C)` is
mapped onto the connected component of zero of `C ∩ f(G)`. -/]
theorem _root_.Subgroup.map_ambientConnectedComponentOfOne_comap {G' : Type*} [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] {f : G →* G'} (hf : Continuous f)
    (hopen : IsOpenMap f.rangeRestrict) [Finite f.ker] (C : Subgroup G') :
    (C.comap f).ambientConnectedComponentOfOne.map f =
      (C ⊓ f.range).ambientConnectedComponentOfOne := by
  let g : C.comap f →* ↥(C ⊓ f.range) :=
    (f.domRestrict _).codRestrict _ fun x ↦ ⟨x.property, x, rfl⟩
  have : Finite g.ker := f.finite_ker_codRestrict_domRestrict _ _ _
  have hg : Continuous g := (hf.comp continuous_subtypeVal).subtype_mk _
  have hgopen : IsOpenMap g := by
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨W, hW, hWV⟩ := hopen V hV
    refine ⟨W, hW, ext fun ⟨y, hyC, hy⟩ ↦ ?_⟩
    have hyW : y ∈ W ↔ ∃ v ∈ V, f v = y := by
      simpa [Subtype.ext_iff] using Set.ext_iff.mp hWV ⟨y, hy⟩
    rw [mem_preimage, hyW]
    exact ⟨fun ⟨v, hv, hvy⟩ ↦ ⟨⟨v, by simpa [hvy] using hyC⟩, hv, Subtype.ext hvy⟩,
      fun ⟨v, hv, hvy⟩ ↦ ⟨v, hv, congrArg Subtype.val hvy⟩⟩
  have hcomp : (Subgroup.subtype _).comp g = f.comp (Subgroup.subtype _) :=
    MonoidHom.ext fun _ ↦ rfl
  rw [Subgroup.ambientConnectedComponentOfOne_eq_map,
    Subgroup.ambientConnectedComponentOfOne_eq_map,
    ← MonoidHom.map_connectedComponentOfOne_eq_of_finite_ker hg hgopen, Subgroup.map_map,
    Subgroup.map_map, hcomp]

/-- Let `A` and `N` be commuting σ-compact subgroups with finite intersection whose product is a
Hausdorff Baire space. Every element of the identity component of `C ∩ A N` is the product of a pair
in a connected set of pairs that contains `(1, 1)` and has all its products in `C`. -/
theorem _root_.Subgroup.exists_isPreconnected_of_mem_ambientConnectedComponentOfOne
    {A N : Subgroup G} [T2Space ↥(A ⊔ N)] [SigmaCompactSpace A] [SigmaCompactSpace N]
    [BaireSpace ↥(A ⊔ N)] [Finite ↥(A ⊓ N)] (hcomm : ∀ (a : A) (n : N), Commute (a : G) n)
    (C : Subgroup G) {s : G} (hs : s ∈ (C ⊓ (A ⊔ N)).ambientConnectedComponentOfOne) :
    ∃ T : Set (A × N), IsPreconnected T ∧ 1 ∈ T ∧ (∀ t ∈ T, (t.1 * t.2 : G) ∈ C) ∧
      ∃ t ∈ T, (t.1 * t.2 : G) = s := by
  -- The multiplication map of `A × N` is open onto its range `A N` and has finite kernel.
  let p : A × N →* G := A.subtype.noncommCoprod N.subtype hcomm
  have hpx (x : A × N) : p x = x.1 * x.2 := MonoidHom.noncommCoprod_apply _ _ _ x
  have hrange : p.range = A ⊔ N := (MonoidHom.noncommCoprod_range _ _ _).trans
    (by rw [Subgroup.range_subtype, Subgroup.range_subtype])
  have hp : Continuous p :=
    (continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)
  have : BaireSpace p.range := by rwa [hrange]
  have : T2Space p.range := by rwa [hrange]
  have hopen : IsOpenMap p.rangeRestrict :=
    p.rangeRestrict.isOpenMap_of_sigmaCompact p.rangeRestrict_surjective (hp.subtype_mk _)
  have hker (x : p.ker) : (x.val.1 : G) = (x.val.2 : G)⁻¹ :=
    eq_inv_of_mul_eq_one_left ((hpx _).symm.trans (p.mem_ker.mp x.property))
  have : Finite p.ker := .of_injective (fun x ↦ (⟨x.val.1, x.val.1.property,
      (hker x).symm ▸ N.inv_mem x.val.2.property⟩ : ↥(A ⊓ N))) fun x y h ↦ by
    have h1 : (x.val.1 : G) = y.val.1 := congrArg (fun z : ↥(A ⊓ N) ↦ (z : G)) h
    exact Subtype.ext <| Prod.ext (Subtype.ext h1) <| Subtype.ext <| inv_injective <| by
      rw [← hker, ← hker, h1]
  rw [← hrange, ← Subgroup.map_ambientConnectedComponentOfOne_comap hp hopen] at hs
  obtain ⟨x, hx, hxs⟩ := hs
  exact ⟨_, Subgroup.isPreconnected_ambientConnectedComponentOfOne _, Subgroup.one_mem _,
    fun t ht ↦ Subgroup.mem_comap.mp (Subgroup.ambientConnectedComponentOfOne_le _ ht), x, hx, hxs⟩

/-- Let `A` and `N` be normal subgroups with totally disconnected intersection and let `T` be a
connected set of pairs that contains `(1, 1)`. If an element commutes with the products of the pairs
in `T`, it commutes with their first components. -/
theorem _root_.IsPreconnected.commute_fst_of_forall_commute_mul {A N : Subgroup G} [A.Normal]
    [N.Normal] [TotallyDisconnectedSpace ↥(A ⊓ N)] {T : Set (A × N)} (hT : IsPreconnected T)
    (h1 : 1 ∈ T) {l : G} (hl : ∀ t ∈ T, Commute l (t.1 * t.2)) {t : A × N} (ht : t ∈ T) :
    Commute l t.1 := by
  -- The commutator with the first component takes values in the totally disconnected group `A ∩ N`,
  -- so it is constant, equal to its value at `1`.
  let f : A × N → G := fun t ↦ (t.1 : G)⁻¹ * (l * t.1 * l⁻¹)
  have hmaps : f '' T ⊆ ((A ⊓ N : Subgroup G) : Set G) := by
    rintro _ ⟨t, ht, rfl⟩
    have h : f t = t.2 * (l * t.2 * l⁻¹)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
      simpa [mul_assoc] using congrArg (· * l⁻¹) (hl t ht).eq
    refine Subgroup.mem_inf.mpr
      ⟨A.mul_mem (A.inv_mem t.1.property) (‹A.Normal›.conj_mem _ t.1.property _), ?_⟩
    rw [h]
    exact N.mul_mem t.2.property (N.inv_mem (‹N.Normal›.conj_mem _ t.2.property _))
  have hf : Continuous f := by fun_prop
  have h : f t = f 1 := totallyDisconnectedSpace_subtype_iff.mp ‹_› _ hmaps
    (hT.image f hf.continuousOn) ⟨t, ht, rfl⟩ ⟨1, h1, rfl⟩
  have h' : (t.1 : G)⁻¹ * (l * t.1 * l⁻¹) = 1 := by simpa [f] using h
  exact (eq_mul_inv_iff_mul_eq.mp (inv_mul_eq_one.mp h')).symm

/-- A continuous multiplicative equivalence maps identity components onto each other. -/
theorem _root_.ContinuousMulEquiv.map_connectedComponentOfOne {G' : Type*} [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] (e : G ≃ₜ* G') :
    (Subgroup.connectedComponentOfOne G).map e.toMulEquiv.toMonoidHom =
      Subgroup.connectedComponentOfOne G' := by
  apply SetLike.coe_injective
  simpa [Subgroup.coe_map, Subgroup.coe_connectedComponentOfOne, map_one] using
    e.toHomeomorph.image_connectedComponent 1

/-- An isomorphism of topological groups restricts to an isomorphism of the identity
components. -/
def _root_.ContinuousMulEquiv.connectedComponentOfOneCongr {G' : Type*} [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] (e : G ≃ₜ* G') :
    Subgroup.connectedComponentOfOne G ≃ₜ* Subgroup.connectedComponentOfOne G' :=
  e.ofSubgroups _ _ e.map_connectedComponentOfOne

/-- The restriction of `e` to the identity component acts as `e`. -/
@[simp]
theorem _root_.ContinuousMulEquiv.coe_connectedComponentOfOneCongr_apply {G' : Type*} [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] (e : G ≃ₜ* G')
    (g : Subgroup.connectedComponentOfOne G) : (e.connectedComponentOfOneCongr g : G') = e g :=
  e.coe_ofSubgroups_apply _ g

/-- The inverse of the restriction of `e` is the restriction of `e.symm`. -/
@[simp]
theorem _root_.ContinuousMulEquiv.connectedComponentOfOneCongr_symm {G' : Type*} [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] (e : G ≃ₜ* G') :
    e.connectedComponentOfOneCongr.symm = e.symm.connectedComponentOfOneCongr :=
  ContinuousMulEquiv.ext fun g ↦ Subtype.ext <|
    (e.coe_ofSubgroups_symm_apply _ g).trans (e.symm.coe_connectedComponentOfOneCongr_apply g).symm

/-- The intersection of a subgroup with the identity component is carried by `e` to the
intersection of its image with the identity component. -/
theorem _root_.ContinuousMulEquiv.map_connectedComponentOfOneCongr_subgroupOf {G' : Type*}
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] (e : G ≃ₜ* G') (Γ : Subgroup G) :
    (Γ.subgroupOf (Subgroup.connectedComponentOfOne G)).map
        (e.connectedComponentOfOneCongr : _ →* Subgroup.connectedComponentOfOne G') =
      (Γ.map (e : G →* G')).subgroupOf (Subgroup.connectedComponentOfOne G') := by
  ext g
  obtain ⟨g, rfl⟩ := e.connectedComponentOfOneCongr.surjective g
  simp [Subgroup.mem_subgroupOf]

open scoped Pointwise in
/-- The quotient of a topological group by its identity component is totally disconnected. -/
@[to_additive /-- The quotient of an additive topological group by its identity component is
totally disconnected. -/]
instance _root_.QuotientGroup.totallyDisconnectedSpace_connectedComponentOfOne :
    TotallyDisconnectedSpace (G ⧸ Subgroup.connectedComponentOfOne G) := by
  set N := Subgroup.connectedComponentOfOne G
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  -- The fibre of the quotient map over the class of `g` is the connected component of `g`.
  have hfib (q : G ⧸ N) : IsConnected ((QuotientGroup.mk : G → G ⧸ N) ⁻¹' {q}) := by
    induction q using QuotientGroup.induction_on with | H g => ?_
    have hg : g • connectedComponent (1 : G) = connectedComponent g := by
      rw [smul_connectedComponent, mul_one]
    convert (isConnected_connectedComponent (x := g)) using 1
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm, QuotientGroup.eq, ← hg,
      Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, Subgroup.mem_connectedComponentOfOne_iff]
  -- Connected fibres make the preimage of the identity component in the quotient connected,
  -- so it lies in the identity component of `G`.
  have hpre := (QuotientGroup.isQuotientMap_mk N).isCoinducing.preimage_connectedComponent hfib 1
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_connectedComponent, fun y hy ↦ ?_⟩
  induction y using QuotientGroup.induction_on with | H g => ?_
  rw [← QuotientGroup.mk_one, ← Set.mem_preimage, hpre] at hy
  exact (QuotientGroup.eq_one_iff g).mpr hy

end IdentityComponent

/-- The image of a path connected subgroup under a continuous homomorphism is path connected. -/
theorem _root_.Subgroup.pathConnectedSpace_map {G G' : Type*} [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G'] (K : Subgroup G) [PathConnectedSpace K] (f : G →* G')
    (hf : Continuous f) : PathConnectedSpace (K.map f) :=
  (f.subgroupMap_surjective K).pathConnectedSpace
    ((hf.comp continuous_subtypeVal).subtype_mk _)

end TauCeti
