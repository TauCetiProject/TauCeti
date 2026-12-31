/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Connected.Basic
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.GroupTheory.GroupAction.SubMulAction
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.Topology.ConnectedComponents

/-!
# Topology of fixed points

The fixed points of a subgroup carry the subspace topology from the coefficient space. This file
proves continuity of restricted biadditive pairings and supplies the continuous quotient actions
used by invariant coefficients. Continuity of the inclusion into the ambient coefficient space
follows from Mathlib's generic `continuous_subtypeVal`, for additive monoids as well as groups.

For a normal subgroup `H`, the algebraic `G ⧸ H`-action on the fixed points of `H` is supplied by
`TauCeti/GroupTheory/GroupAction/FixedPoints.lean`. If the coefficients are discrete and `H` is
open, the quotient is discrete, so its action is continuous without a continuity assumption on
the ambient action. For an arbitrary normal `H`, a continuous ambient action also descends to a
continuous quotient action whenever the fixed points themselves are discrete (in particular when
the ambient module is discrete, or `T₁` with finite fixed points). The latter uses only the
quotient topology, with no compatibility assumption on the topology and group structure of `G`.

The fixed points of open normal subgroups form a directed family, growing as the subgroup
shrinks. Together with quotient-action continuity, this gives the coefficient system used in
finite-quotient descriptions of continuous cohomology.

Pairings, and quotient-action continuity on discrete fixed points, have both additive-submonoid
and additive-subgroup forms. The subgroup forms retain the coefficient groups' additive inverses
and match the subgroup carrier used by group cohomology. A discrete quotient also acts continuously
on arbitrary fixed points.

An equivariant homeomorphism carries the fixed set onto the fixed set, so it carries each
connected component of the fixed set onto the component through the image point.

## Main results

* `Subgroup.continuous_fixedPointsAddSubmonoidPairing` and
  `Subgroup.continuous_fixedPointsPairing`: restriction of a jointly continuous equivariant
  biadditive pairing remains jointly continuous.
* `DistribMulActionHom.continuous_fixedPointsQuotientMap`: a continuous equivariant map restricts to
  a continuous map on the fixed points of a normal subgroup.
* `TauCeti.directed_fixedPoints_addSubmonoid` and `TauCeti.directed_fixedPoints_addSubgroup`:
  fixed points of open normal subgroups form a directed family.
* `TauCeti.continuousSMulQuotientFixedPointsAddSubmonoid` and
  `TauCeti.continuousSMulQuotientFixedPoints`: quotient actions on discrete fixed points of open
  normal subgroups are continuous.
* `TauCeti.continuousSMulQuotientMulActionFixedPointsOfContinuousSMul`: the quotient action on
  discrete fixed points of an arbitrary normal subgroup is continuous when the ambient action is
  continuous. `TauCeti.continuousSMulQuotientFixedPointsAddSubmonoidOfContinuousSMul`,
  `TauCeti.continuousSMulQuotientFixedPointsOfContinuousSMul` and
  `TauCeti.continuousSMulQuotientFixedPointsSubgroupOfContinuousSMul` transfer it to additive
  coefficients and to the fixed-point subgroup of a group.
* `TauCeti.continuousSMulQuotientFixedPointsOfIsTopologicalGroup`: for a topological group, the
  quotient action on the fixed points of any normal subgroup is continuous when the ambient
  action is continuous.
* `TauCeti.continuousSMul_quotient_fixedPoints_of_discreteTopology`: a discrete quotient acts
  continuously on the fixed points when each group element acts continuously.
* `TauCeti.continuous_fixedPoints_addSubgroup_subtype`: the inclusion of the fixed-point additive
  subgroup into the ambient coefficient group is continuous.
* `TauCeti.continuousSMulSubMulActionFixedPoints`: a monoid acts continuously on its own fixed
  points `SubMulAction.fixedPoints`, since it acts trivially on them.
* `Homeomorph.image_connectedComponentIn_fixedPoints`: an equivariant homeomorphism carries each
  connected component of the fixed set onto the connected component through the image point.
* `MonoidHom.connectedComponentIn_preimage_fixedPoints`: for an equivariant homomorphism
  with totally disconnected kernel, the component through a fixed lift in the preimage of
  the fixed locus agrees with its component in the fixed locus upstairs.
-/

public section

open MulAction

namespace Subgroup

section Pairing

variable {G : Type*} [Group G]
  {M : Type*} [AddMonoid M] [TopologicalSpace M] [DistribMulAction G M]
  {N : Type*} [AddMonoid N] [TopologicalSpace N] [DistribMulAction G N]
  {P : Type*} [AddCommMonoid P] [TopologicalSpace P] [DistribMulAction G P]

/-- Restricting a jointly continuous `H`-equivariant pairing to invariant coefficients remains
jointly continuous. -/
theorem continuous_fixedPointsAddSubmonoidPairing (H : Subgroup G) (μ : M →+ N →+ P)
    (hequiv : ∀ (h : H) (m : M) (n : N),
      μ ((h : G) • m) ((h : G) • n) = (h : G) • μ m n)
    (hμ : Continuous fun p : M × N => μ p.1 p.2) :
    Continuous fun p : FixedPoints.addSubmonoid H M × FixedPoints.addSubmonoid H N =>
      fixedPointsAddSubmonoidPairing H μ hequiv p.1 p.2 := by
  refine continuous_induced_rng.2 ?_
  simpa only [Function.comp_def, coe_fixedPointsAddSubmonoidPairing,
    Prod.map_fst, Prod.map_snd] using
    hμ.comp (continuous_subtypeVal.prodMap continuous_subtypeVal)

end Pairing

section PairingAddGroup

variable {G : Type*} [Group G]
  {M : Type*} [AddGroup M] [TopologicalSpace M] [DistribMulAction G M]
  {N : Type*} [AddGroup N] [TopologicalSpace N] [DistribMulAction G N]
  {P : Type*} [AddCommGroup P] [TopologicalSpace P] [DistribMulAction G P]

/-- Restricting a jointly continuous `H`-equivariant pairing to the fixed-point additive subgroups
remains jointly continuous. -/
theorem continuous_fixedPointsPairing (H : Subgroup G) (μ : M →+ N →+ P)
    (hequiv : ∀ (h : H) (m : M) (n : N),
      μ ((h : G) • m) ((h : G) • n) = (h : G) • μ m n)
    (hμ : Continuous fun p : M × N => μ p.1 p.2) :
    Continuous fun p : FixedPoints.addSubgroup H M × FixedPoints.addSubgroup H N =>
      fixedPointsPairing H μ hequiv p.1 p.2 := by
  refine (continuous_fixedPointsAddSubmonoidPairing H μ hequiv hμ).congr fun p ↦ ?_
  apply Subtype.ext
  exact (coe_fixedPointsAddSubmonoidPairing H μ hequiv p.1 p.2).trans
    (coe_fixedPointsPairing H μ hequiv p.1 p.2).symm

end PairingAddGroup

end Subgroup

namespace TauCeti

section FiniteLevel

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (M : Type*) [AddMonoid M] [DistribMulAction G M]

/-- The finite-level fixed-point additive submonoids form a directed family: the open normal
subgroups are closed under intersection, and the fixed points grow as the subgroup shrinks. -/
theorem directed_fixedPoints_addSubmonoid :
    Directed (· ≤ ·) fun U : OpenNormalSubgroup G ↦ FixedPoints.addSubmonoid U.toSubgroup M :=
  Antitone.directed_le fun _ _ h ↦ fixedPoints_subgroup_antitone G M h

variable [TopologicalSpace M] [DiscreteTopology M] [SeparatelyContinuousMul G]

/-- For an open normal subgroup `U`, the action of the discrete quotient on the fixed-point
additive submonoid is continuous. -/
instance continuousSMulQuotientFixedPointsAddSubmonoid (U : OpenNormalSubgroup G) :
    ContinuousSMul (G ⧸ U.toSubgroup) (FixedPoints.addSubmonoid U.toSubgroup M) :=
  ⟨continuous_of_discreteTopology⟩

end FiniteLevel

section FiniteLevelAddGroup

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (M : Type*) [AddGroup M] [DistribMulAction G M]

/-- The finite-level invariants form a directed family: the open normal subgroups are closed under
intersection, and the invariants grow as the subgroup shrinks. The corresponding cohomology tower
is filtered for this reason. -/
theorem directed_fixedPoints_addSubgroup :
    Directed (· ≤ ·) fun U : OpenNormalSubgroup G ↦ FixedPoints.addSubgroup U.toSubgroup M :=
  directed_fixedPoints_addSubmonoid G M

variable [SeparatelyContinuousMul G] [TopologicalSpace M] [DiscreteTopology M]

/-- For an open normal subgroup `U` the action of the discrete quotient group `G ⧸ U` on the
invariant coefficients `M ^ U` is continuous. -/
instance continuousSMulQuotientFixedPoints (U : OpenNormalSubgroup G) :
    ContinuousSMul (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M) :=
  inferInstanceAs <| ContinuousSMul (G ⧸ U.toSubgroup)
    (FixedPoints.addSubmonoid U.toSubgroup M)

end FiniteLevelAddGroup

section Subtype

variable (G : Type*) [Group G] (M : Type*) [AddGroup M] [DistribMulAction G M]
variable [TopologicalSpace M]

/-- The inclusion `M ^ H ↪ M` of the invariants is continuous for the subspace topology. -/
theorem continuous_fixedPoints_addSubgroup_subtype (H : Subgroup G) :
    Continuous ⇑(FixedPoints.addSubgroup H M).subtype :=
  continuous_subtypeVal

end Subtype

section ArbitraryNormalSubgroup

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (M : Type*) [AddMonoid M] [DistribMulAction G M]
variable [TopologicalSpace M] [ContinuousSMul G M]

/-- For an arbitrary normal subgroup `H`, the action of `G ⧸ H` on the discrete fixed points
`α ^ H` of a `G`-action is continuous when the ambient `G`-action is continuous. Unlike
`TauCeti.continuousSMulQuotientFixedPoints`, which reads the continuity off the discreteness of
`G ⧸ H` for open `H` and needs no continuity of the `G`-action, this deduces it from continuity of
the `G`-action: the fixed points are discrete, so continuity is continuity in the group variable
alone, and there it is the continuity of the `G`-action read through the quotient map. No
compatibility of the topology of `G` with its group structure is needed, since `G ⧸ H` carries the
quotient topology. -/
instance continuousSMulQuotientMulActionFixedPointsOfContinuousSMul (α : Type*) [MulAction G α]
    [TopologicalSpace α] [ContinuousSMul G α] (H : Subgroup G) [H.Normal]
    [DiscreteTopology (MulAction.fixedPoints H α)] :
    ContinuousSMul (G ⧸ H) (MulAction.fixedPoints H α) where
  continuous_smul := by
    rw [continuous_prod_of_discrete_right]
    intro a
    refine (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 ?_
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    simp only [Function.comp_def, MulAction.coe_quotient_smul_fixedPoints,
      coe_smul_fixedPoints_of_normal]
    exact continuous_id.smul continuous_const

/-- For an arbitrary normal subgroup `H`, the quotient acts continuously on a discrete fixed-point
additive submonoid when the ambient `G`-action is continuous. -/
instance continuousSMulQuotientFixedPointsAddSubmonoidOfContinuousSMul (H : Subgroup G) [H.Normal]
    [DiscreteTopology (FixedPoints.addSubmonoid H M)] :
    ContinuousSMul (G ⧸ H) (FixedPoints.addSubmonoid H M) :=
  letI : DiscreteTopology (MulAction.fixedPoints H M) := ‹_›
  inferInstanceAs <| ContinuousSMul (G ⧸ H) (MulAction.fixedPoints H M)

/-- For an arbitrary normal subgroup `H`, the quotient acts continuously on a discrete fixed-point
additive subgroup when the ambient `G`-action is continuous. -/
instance continuousSMulQuotientFixedPointsOfContinuousSMul (G : Type*) [Group G]
    [TopologicalSpace G] (M : Type*) [AddGroup M] [DistribMulAction G M]
    [TopologicalSpace M] [ContinuousSMul G M]
    (H : Subgroup G) [H.Normal] [DiscreteTopology (FixedPoints.addSubgroup H M)] :
    ContinuousSMul (G ⧸ H) (FixedPoints.addSubgroup H M) :=
  letI : DiscreteTopology (FixedPoints.addSubmonoid H M) := ‹_›
  inferInstanceAs <| ContinuousSMul (G ⧸ H) (FixedPoints.addSubmonoid H M)

/-- For an arbitrary normal subgroup `H`, the quotient acts continuously on a discrete fixed-point
subgroup `α ^ H` of a group `α` when the ambient `G`-action is continuous. This is the
multiplicative form of `TauCeti.continuousSMulQuotientFixedPointsOfContinuousSMul`, for the
coefficients of nonabelian cohomology. -/
instance continuousSMulQuotientFixedPointsSubgroupOfContinuousSMul (G : Type*) [Group G]
    [TopologicalSpace G] (α : Type*) [Group α] [MulDistribMulAction G α] [TopologicalSpace α]
    [ContinuousSMul G α] (H : Subgroup G) [H.Normal]
    [DiscreteTopology (FixedPoints.subgroup H α)] :
    ContinuousSMul (G ⧸ H) (FixedPoints.subgroup H α) :=
  letI : DiscreteTopology (MulAction.fixedPoints H α) := ‹_›
  inferInstanceAs <| ContinuousSMul (G ⧸ H) (MulAction.fixedPoints H α)

/-- For a normal subgroup `H` of a topological group `G`, a continuous `G`-action descends to a
continuous action of `G ⧸ H` on the invariants `M ^ H`, with no discreteness assumption: the
quotient map `G × M ^ H → G ⧸ H × M ^ H` is an open quotient map. -/
instance continuousSMulQuotientFixedPointsOfIsTopologicalGroup (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (M : Type*) [AddGroup M] [DistribMulAction G M]
    [TopologicalSpace M] [ContinuousSMul G M] (H : Subgroup G) [H.Normal] :
    ContinuousSMul (G ⧸ H) (FixedPoints.addSubgroup H M) where
  continuous_smul := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
      coe_quotient_smul_fixedPoints_addSubgroup, coe_smul_fixedPoints_addSubgroup] using
      (continuous_smul : Continuous (fun x : G × M ↦ x.1 • x.2)).comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

/-- For a normal subgroup `H` with discrete quotient, for instance any normal subgroup of a discrete
group, `G ⧸ H` acts continuously on the invariants `M ^ H` whenever each element of `G` acts
continuously on `M`. Unlike `TauCeti.continuousSMulQuotientFixedPointsOfContinuousSMul`, no
discreteness of `M ^ H` is needed: continuity is continuity in the coefficient alone, and there the
class `g H` acts as `g`. This is not an instance: searching for a discrete topology on every
quotient makes instance synthesis time out on quotients of Galois groups. -/
theorem continuousSMul_quotient_fixedPoints_of_discreteTopology (G : Type*) [Group G]
    (M : Type*) [AddGroup M] [DistribMulAction G M] [TopologicalSpace M] [ContinuousConstSMul G M]
    (H : Subgroup G) [H.Normal] [TopologicalSpace (G ⧸ H)] [DiscreteTopology (G ⧸ H)] :
    ContinuousSMul (G ⧸ H) (FixedPoints.addSubgroup H M) where
  continuous_smul := by
    rw [continuous_prod_of_discrete_left]
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
      exact (continuous_const_smul g).comp continuous_subtypeVal

end ArbitraryNormalSubgroup

/-- For any topologies, a monoid acts continuously on its fixed points, since it acts trivially on
them (`SubMulAction.fixedPoints.smul_eq_self`). -/
instance continuousSMulSubMulActionFixedPoints (G α : Type*) [Monoid G] [MulAction G α]
    [TopologicalSpace G] [TopologicalSpace α] : ContinuousSMul G (SubMulAction.fixedPoints G α) :=
  ⟨continuous_snd.congr fun p ↦ (SubMulAction.fixedPoints.smul_eq_self p.1 p.2).symm⟩

end TauCeti

namespace DistribMulActionHom

/-- The restriction `M ^ H → N ^ H` of a continuous equivariant map to the fixed points of a normal
subgroup `H` is continuous. -/
theorem continuous_fixedPointsQuotientMap {G : Type*} [Group G]
    {M : Type*} [AddMonoid M] [TopologicalSpace M] [DistribMulAction G M]
    {N : Type*} [AddMonoid N] [TopologicalSpace N] [DistribMulAction G N]
    {f : M →+[G] N} (hf : Continuous f) (H : Subgroup G) [H.Normal] :
    Continuous (f.fixedPointsQuotientMap H) :=
  continuous_induced_rng.2 <| (hf.comp continuous_subtypeVal).congr fun m ↦
    (f.coe_fixedPointsQuotientMap H m).symm

end DistribMulActionHom

namespace Homeomorph

/-- An equivariant homeomorphism carries each connected component of the fixed set onto the
connected component of the fixed set through the image point. -/
theorem image_connectedComponentIn_fixedPoints {K M N : Type*} [Monoid K] [TopologicalSpace M]
    [TopologicalSpace N] [MulAction K M] [MulAction K N] (ψ : M ≃ₜ N)
    (hψ : ∀ (k : K) (x : M), ψ (k • x) = k • ψ x) {x : M} (hx : x ∈ MulAction.fixedPoints K M) :
    ψ '' connectedComponentIn (MulAction.fixedPoints K M) x =
      connectedComponentIn (MulAction.fixedPoints K N) (ψ x) := by
  rw [← TauCeti.MulAction.image_fixedPoints_of_bijective ψ.bijective hψ]
  exact ψ.image_connectedComponentIn hx

end Homeomorph

open Set

namespace MonoidHom

variable {M G H : Type*} [Monoid M] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulOneClass H] [MulAction M G] [ContinuousConstSMul M G] [MulAction M H]

/-- If a preconnected set lies over fixed points and contains a fixed point, the entire
set is fixed. Each displacement is constant because it varies continuously in the kernel. -/
theorem subset_fixedPoints_of_isPreconnected (f : G →* H) (hf : ∀ (m : M) x, f (m • x) = m • f x)
    (hk : IsTotallyDisconnected (f.ker : Set G)) {s : Set G} (hs : IsPreconnected s)
    (himage : MapsTo f s (fixedPoints M H)) {x : G} (hx : x ∈ s) (hfix : x ∈ fixedPoints M G) :
    s ⊆ fixedPoints M G := by
  intro y hy m
  let d : G → G := fun z ↦ z⁻¹ * (m • z)
  have hd : Continuous d := continuous_inv.mul (continuous_const_smul m)
  have hker : d '' s ⊆ (f.ker : Set G) :=
    image_subset_iff.mpr fun z hz ↦ f.eq_iff.mp ((hf m z).trans (himage hz m))
  have he := hk _ hker (hs.image d hd.continuousOn) (mem_image_of_mem d hy)
    (mem_image_of_mem d hx)
  exact (inv_mul_eq_one.mp (he.trans (by simp [d, hfix m]))).symm

/-- The component through a fixed lift in the preimage of the fixed locus coincides with
its component in the fixed locus upstairs. No topology on the target is required. -/
theorem connectedComponentIn_preimage_fixedPoints (f : G →* H)
    (hf : ∀ (m : M) x, f (m • x) = m • f x) (hk : IsTotallyDisconnected (f.ker : Set G))
    {x : G} (hx : x ∈ fixedPoints M G) :
    connectedComponentIn (f ⁻¹' fixedPoints M H) x = connectedComponentIn (fixedPoints M G) x := by
  have hsub : fixedPoints M G ⊆ f ⁻¹' fixedPoints M H := by
    intro y hy m
    rw [← hf, hy m]
  have hmem := mem_connectedComponentIn (hsub hx)
  refine (TauCeti.connectedComponentIn_eq_of_mem_of_subset hsub hmem ?_).symm
  exact f.subset_fixedPoints_of_isPreconnected hf hk isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hmem hx

end MonoidHom
