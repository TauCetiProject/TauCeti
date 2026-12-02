/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Connected.Basic
public import TauCeti.GroupTheory.GroupAction.FixedPoints
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Topology of fixed points

The fixed points of a subgroup carry the subspace topology from the coefficient space. This file
proves continuity of restricted biadditive pairings and supplies the continuous quotient actions
used by invariant coefficients. Continuity of the inclusion into the ambient coefficient space
follows from Mathlib's generic `continuous_subtype_val`, for additive monoids as well as groups.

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
* `TauCeti.directed_fixedPoints_addSubmonoid` and `TauCeti.directed_fixedPoints_addSubgroup`:
  fixed points of open normal subgroups form a directed family.
* `TauCeti.continuousSMulQuotientFixedPointsAddSubmonoid` and
  `TauCeti.continuousSMulQuotientFixedPoints`: quotient actions on discrete fixed points of open
  normal subgroups are continuous.
* `TauCeti.continuousSMulQuotientFixedPointsAddSubmonoidOfContinuousSMul` and
  `TauCeti.continuousSMulQuotientFixedPointsOfContinuousSMul`: quotient actions on discrete fixed
  points of arbitrary normal subgroups are continuous when the ambient action is continuous.
* `TauCeti.continuousSMulQuotientFixedPointsOfIsTopologicalGroup`: for a topological group, the
  quotient action on the fixed points of any normal subgroup is continuous when the ambient
  action is continuous.
* `TauCeti.continuousSMul_quotient_fixedPoints_of_discreteTopology`: a discrete quotient acts
  continuously on the fixed points when each group element acts continuously.
* `TauCeti.continuous_fixedPoints_addSubgroup_subtype`: the inclusion of the fixed-point additive
  subgroup into the ambient coefficient group is continuous.
* `Homeomorph.image_connectedComponentIn_fixedPoints`: an equivariant homeomorphism carries each
  connected component of the fixed set onto the connected component through the image point.
* `TauCeti.isClosed_fixingSubgroup`: the subgroup fixing a set `s` pointwise is closed whenever
  every point in `s` has closed stabilizer.

## Provenance

`TauCeti.isClosed_fixingSubgroup` is extracted and generalized from the closedness of fixing
subgroups in the formalization by Levent Alpöge (with Luke Sernau) in `lsernau/grh-lean` at
commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
file `grh/src/Lib/ClassField/Places/ProfiniteGalois.lean`, together with path, module, and import
updates from `leanprover-community/riemann-hypothesis` (`47fcde57c49eedd5a6352f4c8745d30bebbe4b0b`,
`dba5aded4bf78456fb1df3d46e7c73a1c0d009d6`, `481bcab76c4f9e841bf6d88b2a21ab93098e69ee`,
`5164fa12d2df4dc68508d4ab7238aa5f66c94370`, and `b729dcfe9f0cd78aebcc448c214d1d634e7152f6`).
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

/-- For an arbitrary normal subgroup `H`, the action of `G ⧸ H` on discrete invariants `M ^ H` is
continuous when the ambient `G`-action is continuous. Unlike
`TauCeti.continuousSMulQuotientFixedPoints`, which reads the continuity off the discreteness of
`G ⧸ H` for open `H` and needs no continuity of the `G`-action, this deduces it from continuity of
the `G`-action: the invariants are discrete, so continuity is continuity in the group variable
alone, and there it is the continuity of the `G`-action read through the quotient map. No
compatibility of the topology of `G` with its group structure is needed, since `G ⧸ H` carries the
quotient topology. -/
instance continuousSMulQuotientFixedPointsAddSubmonoidOfContinuousSMul (H : Subgroup G) [H.Normal]
    [DiscreteTopology (FixedPoints.addSubmonoid H M)] :
    ContinuousSMul (G ⧸ H) (FixedPoints.addSubmonoid H M) where
  continuous_smul := by
    rw [continuous_prod_of_discrete_right]
    intro m
    refine (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 ?_
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    exact (continuous_id.smul continuous_const : Continuous fun g : G => g • (m : M))

/-- For an arbitrary normal subgroup `H`, the quotient acts continuously on a discrete fixed-point
additive subgroup when the ambient `G`-action is continuous. -/
instance continuousSMulQuotientFixedPointsOfContinuousSMul (G : Type*) [Group G]
    [TopologicalSpace G] (M : Type*) [AddGroup M] [DistribMulAction G M]
    [TopologicalSpace M] [ContinuousSMul G M]
    (H : Subgroup G) [H.Normal] [DiscreteTopology (FixedPoints.addSubgroup H M)] :
    ContinuousSMul (G ⧸ H) (FixedPoints.addSubgroup H M) :=
  letI : DiscreteTopology (FixedPoints.addSubmonoid H M) := ‹_›
  inferInstanceAs <| ContinuousSMul (G ⧸ H) (FixedPoints.addSubmonoid H M)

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

end TauCeti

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

namespace TauCeti

/-- The subgroup fixing a set `s` pointwise is closed whenever the stabilizer of every point in `s`
is closed. -/
theorem isClosed_fixingSubgroup {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
    {s : Set X} (hs : ∀ x ∈ s, IsClosed (MulAction.stabilizer G x : Set G)) :
    IsClosed (fixingSubgroup G s : Set G) := by
  have h_eq : (fixingSubgroup G s : Set G) = ⋂ x : s, (MulAction.stabilizer G (x : X) : Set G) := by
    ext g
    simp [mem_fixingSubgroup_iff, MulAction.mem_stabilizer_iff]
  rw [h_eq]
  exact isClosed_iInter fun x ↦ hs x.val x.property

end TauCeti
