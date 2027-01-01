/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.GroupAction.OfQuotient
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.GroupTheory.GroupAction.Effective
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Action.Character
import TauCeti.Topology.Algebra.MulAction.Discrete
import TauCeti.Topology.LocallyConstant.SeparatesPoints

/-!
# Continuous actions on discrete spaces

This file develops openness properties of continuous group actions on discrete spaces.
For a finite space, the kernel of the action is open, and so defines an open normal subgroup
(`TauCeti.openActionKernel`). For an arbitrary discrete space acted on by a compact topological
group, every finite set is fixed pointwise by an open normal subgroup. In particular, each orbit
map factors through a finite quotient. Total disconnectedness of the acting group is not needed:
point stabilizers are clopen, so Mathlib's compact-group clopen-neighborhood theorem applies
directly.

A function `k : G → M` that is equivariant for an open subgroup `U`, in the sense
`k (u * g) = u • k g`, is locally constant when `U` acts continuously on the discrete space `M`:
it is constant on the open neighbourhood `Stab(k g) * g` of each `g`
(`TauCeti.isLocallyConstant_of_apply_mul`). This is the local-constancy condition defining
coinduced modules.

The character `TauCeti.cyclicActionCharacter` of a continuous action on a finite discrete cyclic
group is continuous (`TauCeti.continuous_cyclicActionCharacter`), being locally constant.

For continuous actions of a compact topological group on discrete additive groups, the fixed-point
subgroups over all open normal subgroups exhaust the additive group; the additive group need not be
commutative. These results supply the openness and exhaustion properties used by the finite-quotient
system for continuous cohomology.

For a faithful action on any type with open point stabilizers, the orbit maps separate points
of the group. With separately continuous multiplication this makes the group totally separated
(`TauCeti.totallySeparatedSpace_of_isOpen_stabilizer`).

When every point stabilizer in a group with separately continuous multiplication is compact and
open, every orbit of every point stabilizer is finite
(`TauCeti.FiniteStabilizerOrbits.of_isCompact_of_isOpen`): it is the quotient of a compact group by
an open subgroup. More generally, whenever the stabilizer of a single point `x` is open in a group
`G` with separately continuous multiplication, the orbit map `g ↦ g • x` is locally constant
(`TauCeti.isLocallyConstant_smul_of_isOpen_stabilizer`, adapted from `New.isLocallyConstant_smul` in
`src/Lib/ClassField/Places/ProfiniteGalois.lean` of grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC). Consequently a map between such groups that is compatible with an injective map of the
underlying sets is continuous when the target is compact and acts faithfully
(`TauCeti.continuous_of_smul_eq_smul_of_isOpen_stabilizer`, adapted from
`New.continuous_of_equivariant_emb` in the same file). If both groups are compact and act faithfully
on the same set with open point stabilizers, a compatible homomorphism is a closed embedding
(`TauCeti.isClosedEmbedding_of_smul_eq_smul_of_isOpen_stabilizer`, adapted from
`New.isClosedEmbedding_of_smul_eq_smul` in the same file). Fixing subgroups of sets of points with
closed stabilizers are closed (`TauCeti.isClosed_fixingSubgroup_of_isClosed_stabilizer`). Along an
open homomorphism `r : G →* H` into a topological group, an action of `H` on a discrete space with
`r g • m = g • m` is continuous as soon as the action of `G` is
(`TauCeti.continuousSMul_of_isOpenMap`): each stabilizer in `H` contains the image of the
corresponding open stabilizer in `G`. Similarly, an action of a group with separately continuous
multiplication on a discrete space is continuous whenever an open subgroup acts trivially
(`TauCeti.continuousSMul_of_isOpen_subgroup`).

Mathlib supplies open point stabilizers, open normal subgroups inside clopen neighborhoods of
the identity in compact groups, and the quotient action on fixed points of a normal subgroup.
We use its fixed-point objects throughout.
-/

public section

namespace TauCeti

universe u v

section Elementwise

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type v} [TopologicalSpace M] [DiscreteTopology M] [MulAction G M] [ContinuousSMul G M]

/-- A finite set in a discrete continuous action of a compact group is fixed pointwise by a
single open normal subgroup. -/
theorem _root_.Set.Finite.exists_openNormalSubgroup_smul_eq_self {s : Set M} (hs : s.Finite) :
    ∃ U : OpenNormalSubgroup G, ∀ u ∈ U, ∀ m ∈ s, u • m = m := by
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (hs.isClopen_biInter fun m _ ↦ OpenSubgroup.isClopen ⟨_, stabilizer_isOpen G m⟩)
    (Set.mem_iInter₂.2 fun m _ ↦ one_mem (MulAction.stabilizer G m))
  exact ⟨U, fun u hu m hm ↦ MulAction.mem_stabilizer_iff.1 (Set.mem_iInter₂.1 (hU hu) m hm)⟩

/-- Every element of a discrete continuous action of a compact group is fixed by an open
normal subgroup. -/
theorem exists_openNormalSubgroup_smul_eq_self (m : M) :
    ∃ U : OpenNormalSubgroup G, ∀ u ∈ U, u • m = m := by
  obtain ⟨U, hU⟩ :=
    (Set.finite_singleton m).exists_openNormalSubgroup_smul_eq_self (G := G)
  exact ⟨U, fun u hu ↦ hU u hu m (Set.mem_singleton m)⟩

/-- A finite family in a discrete continuous action of a compact group has a common open
normal stabilizer. This is the form used for the finite image of a locally constant cochain. -/
theorem exists_openNormalSubgroup_smul_eq_self_range {ι : Type*} [Finite ι] (f : ι → M) :
    ∃ U : OpenNormalSubgroup G, ∀ u ∈ U, ∀ i, u • f i = f i := by
  obtain ⟨U, hU⟩ := (Set.finite_range f).exists_openNormalSubgroup_smul_eq_self (G := G)
  exact ⟨U, fun u hu i ↦ hU u hu (f i) ⟨i, rfl⟩⟩

/-- The orbit map of a discrete continuous action of a compact group factors through a finite
quotient, using the quotient action on the fixed points of an open normal subgroup. -/
theorem exists_orbitMap_quotient (m : M) :
    ∃ (U : OpenNormalSubgroup G) (f : G ⧸ U.toSubgroup → M),
      ∀ g : G, f (QuotientGroup.mk g) = g • m := by
  obtain ⟨U, hm⟩ := exists_openNormalSubgroup_smul_eq_self (G := G) m
  let mU : MulAction.fixedPoints U.toSubgroup M := ⟨m, fun u ↦ hm u u.property⟩
  refine ⟨U, fun q ↦ (q • mU : MulAction.fixedPoints U.toSubgroup M), fun g ↦ ?_⟩
  exact congrArg Subtype.val (MulAction.coe_quotient_smul_fixedPoints g mU)

end Elementwise

section SubgroupEquivariant

variable {G : Type u} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {U : Subgroup G} {M : Type v} [TopologicalSpace M] [DiscreteTopology M] [MulAction U M]
  [ContinuousSMul U M]

/-- Let `G` have separately continuous multiplication. A function on `G` that is equivariant for an
open subgroup `U` acting continuously on a discrete space is locally constant: it is constant on the
open neighbourhood `Stab(k g) * g` of `g`. -/
theorem isLocallyConstant_of_apply_mul (hU : IsOpen (U : Set G)) {k : G → M}
    (hk : ∀ (u : U) (g : G), k (u * g) = u • k g) : IsLocallyConstant k := by
  refine (IsLocallyConstant.iff_eventually_eq k).2 fun g ↦ ?_
  have hopen : IsOpen ((fun u : U ↦ (u : G) * g) '' MulAction.stabilizer U (k g)) :=
    (isOpenMap_mul_right g).comp hU.isOpenMap_subtypeVal _ (stabilizer_isOpen U (k g))
  filter_upwards [hopen.mem_nhds ⟨1, one_mem _, one_mul g⟩]
  rintro _ ⟨u, hu, rfl⟩
  exact (hk u g).trans (MulAction.mem_stabilizer_iff.1 hu)

end SubgroupEquivariant

section OpenStabilizer

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]

/-- If the stabilizer of `x` in a group `G` with separately continuous multiplication is open, then
the orbit map `g ↦ g • x` is locally constant: it is constant on the open coset `g * Stab(x)`. -/
theorem isLocallyConstant_smul_of_isOpen_stabilizer [SeparatelyContinuousMul G] {x : X}
    (h : IsOpen (MulAction.stabilizer G x : Set G)) :
    IsLocallyConstant fun g : G ↦ g • x := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g ↦ ?_
  filter_upwards [(isOpenMap_mul_left g _ h).mem_nhds ⟨1, one_mem _, mul_one g⟩]
  rintro _ ⟨s, hs, rfl⟩
  rw [mul_smul, MulAction.mem_stabilizer_iff.1 hs]

/-- A group with separately continuous multiplication that acts faithfully on a type with open
point stabilizers is totally separated. The orbit maps are locally constant and separate points. -/
theorem totallySeparatedSpace_of_isOpen_stabilizer [SeparatelyContinuousMul G]
    [FaithfulSMul G X] (h : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)) :
    TotallySeparatedSpace G := by
  apply LocallyConstant.totallySeparatedSpace_of_separatesPoints
    (S := Set.range fun x : X ↦ (⟨fun g ↦ g • x,
      isLocallyConstant_smul_of_isOpen_stabilizer (h x)⟩ : LocallyConstant G X))
  intro g g' hne
  obtain ⟨x, hx⟩ : ∃ x : X, g • x ≠ g' • x := by
    by_contra! H
    exact hne (FaithfulSMul.eq_of_smul_eq_smul H)
  exact ⟨fun g : G ↦ g • x, ⟨_, Set.mem_range_self x, LocallyConstant.coe_mk _ _⟩, hx⟩

/-- The fixing subgroup of a set `S` is closed when the stabilizer of every point of `S` is
closed. -/
theorem isClosed_fixingSubgroup_of_isClosed_stabilizer {S : Set X}
    (h : ∀ x ∈ S, IsClosed (MulAction.stabilizer G x : Set G)) :
    IsClosed (fixingSubgroup G S : Set G) := by
  have h_eq : (fixingSubgroup G S : Set G) = ⋂ x ∈ S, (MulAction.stabilizer G x : Set G) := by
    ext g
    simp [mem_fixingSubgroup_iff, MulAction.mem_stabilizer_iff]
  rw [h_eq]
  exact isClosed_biInter h

/-- A compact group with separately continuous multiplication acting faithfully on a Hausdorff
space with open point stabilizers embeds as a closed subset of the space of functions `X → X` via
its action. -/
theorem isClosedEmbedding_smul_of_isOpen_stabilizer [SeparatelyContinuousMul G]
    [CompactSpace G] [FaithfulSMul G X] [TopologicalSpace X] [T2Space X]
    (h_open : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)) :
    Topology.IsClosedEmbedding fun (g : G) (x : X) ↦ g • x :=
  Continuous.isClosedEmbedding (continuous_pi fun x ↦
    (isLocallyConstant_smul_of_isOpen_stabilizer (h_open x)).continuous)
    fun _ _ h_eq ↦ FaithfulSMul.eq_of_smul_eq_smul (congrFun h_eq)

/-- Let a compact group `G` act faithfully on `X` with open point stabilizers, and let a group `G'`
act on `Y`. A map `φ : G' → G` compatible with an injective map `j : X → Y`, in the sense
`j (φ g • x) = g • j x`, is continuous as soon as the stabilizers in `G'` of the points `j x` are
open. Both groups only need separately continuous multiplication. -/
theorem continuous_of_smul_eq_smul_of_isOpen_stabilizer [SeparatelyContinuousMul G]
    [CompactSpace G] [FaithfulSMul G X] {G' Y : Type*} [Group G'] [TopologicalSpace G']
    [SeparatelyContinuousMul G'] [MulAction G' Y]
    (h_open : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)) {j : X → Y}
    (hj : Function.Injective j) (h_open' : ∀ x : X, IsOpen (MulAction.stabilizer G' (j x) : Set G'))
    {φ : G' → G} (hφ : ∀ (g : G') (x : X), j (φ g • x) = g • j x) :
    Continuous φ := by
  -- With `X` discrete, `g ↦ (g • ·)` is a closed embedding of `G` into `X → X`.
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have h_emb := isClosedEmbedding_smul_of_isOpen_stabilizer h_open
  refine h_emb.continuous_iff.mpr (continuous_pi fun x ↦ IsLocallyConstant.continuous ?_)
  have h_const : IsLocallyConstant fun g : G' ↦ j (φ g • x) := by
    simpa only [hφ] using isLocallyConstant_smul_of_isOpen_stabilizer (h_open' x)
  exact h_const.desc _ j hj

/-- Let compact groups `G` and `G'` with separately continuous multiplication act faithfully on `X`
with open point stabilizers. A homomorphism `φ : G' →* G` compatible with both actions is a closed
embedding. -/
theorem isClosedEmbedding_of_smul_eq_smul_of_isOpen_stabilizer [SeparatelyContinuousMul G]
    [CompactSpace G] [FaithfulSMul G X] {G' : Type*} [Group G'] [TopologicalSpace G']
    [SeparatelyContinuousMul G'] [CompactSpace G'] [MulAction G' X] [FaithfulSMul G' X]
    (h_open : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G))
    (h_open' : ∀ x : X, IsOpen (MulAction.stabilizer G' x : Set G')) (φ : G' →* G)
    (hφ : ∀ (g : G') (x : X), φ g • x = g • x) : Topology.IsClosedEmbedding φ := by
  -- `G` is Hausdorff: with `X` discrete, `g ↦ (g • ·)` injects it continuously into `X → X`.
  have : T2Space G := by
    let _ : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    exact (isClosedEmbedding_smul_of_isOpen_stabilizer h_open).isEmbedding.t2Space
  have h_inj : Function.Injective φ := fun _ _ h_eq ↦
    FaithfulSMul.eq_of_smul_eq_smul fun x ↦ by rw [← hφ, h_eq, hφ]
  exact (continuous_of_smul_eq_smul_of_isOpen_stabilizer h_open Function.injective_id h_open'
    hφ).isClosedEmbedding h_inj

end OpenStabilizer

/-- A discrete group action of a group with separately continuous multiplication is jointly
continuous whenever an open subgroup acts trivially. -/
theorem continuousSMul_of_isOpen_subgroup {G M : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [MulAction G M] [TopologicalSpace M] [DiscreteTopology M]
    {K : Subgroup G} (hK : IsOpen (K : Set G)) (hfix : ∀ k ∈ K, ∀ x : M, k • x = x) :
    ContinuousSMul G M :=
  ⟨continuous_prod_of_discrete_right.2 fun x ↦
    (isLocallyConstant_smul_of_isOpen_stabilizer
      (Subgroup.isOpen_mono (fun k hk ↦ hfix k hk x) hK)).continuous⟩

/-- Let `r : G →* H` be an open homomorphism into a topological group, and let `G` and `H` act on
a discrete space `M` with `r g • m = g • m`. If the action of `G` is continuous, so is the action
of `H`. -/
theorem continuousSMul_of_isOpenMap {G H M : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace M] [DiscreteTopology M]
    [MulAction G M] [MulAction H M] [ContinuousSMul G M] {r : G →* H} (hr : IsOpenMap r)
    (hsmul : ∀ (g : G) (m : M), r g • m = g • m) : ContinuousSMul H M := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun m ↦
    Subgroup.isOpen_mono (H₁ := (MulAction.stabilizer G m).map r) ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    simpa [MulAction.mem_stabilizer_iff, hsmul] using hg
  · rw [Subgroup.coe_map]
    exact hr _ (stabilizer_isOpen G m)

section Kernel

variable (G : Type u) [Group G] (M : Type v) [MulAction G M]

/-- The action kernel is the whole group exactly when the action is trivial. -/
@[simp]
theorem ker_toPermHom_eq_top_iff :
    (MulAction.toPermHom G M).ker = ⊤ ↔ ∀ (g : G) (m : M), g • m = m := by
  simp [Subgroup.eq_top_iff', Equiv.ext_iff]

variable [TopologicalSpace G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

/-- The kernel of a continuous action on a finite discrete space is open. -/
theorem isOpen_ker_toPermHom [Finite M] :
    IsOpen ((MulAction.toPermHom G M).ker : Set G) := by
  rw [ker_toPermHom_eq_iInf_stabilizer, Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite (stabilizer_isOpen G)

/-- The open normal subgroup given by the kernel of a finite discrete action. -/
def openActionKernel [Finite M] : OpenNormalSubgroup G where
  toOpenSubgroup :=
    { toSubgroup := (MulAction.toPermHom G M).ker
      isOpen' := isOpen_ker_toPermHom G M }
  isNormal' := (MulAction.toPermHom G M).normal_ker

@[simp]
theorem openActionKernel_toSubgroup [Finite M] :
    (openActionKernel G M).toSubgroup = (MulAction.toPermHom G M).ker :=
  (rfl)

/-- Elements of the open action kernel act trivially on the finite discrete space. -/
@[simp]
theorem openActionKernel_smul_eq_self [Finite M] (g : openActionKernel G M) (m : M) :
    (g : G) • m = m :=
  Equiv.congr_fun (MonoidHom.mem_ker.mp g.property) m

end Kernel

section CyclicCharacter

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type v} [AddGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  [ContinuousSMul G A] [IsAddCyclic A] {n : ℕ}

/-- **The character of a continuous action on a finite cyclic group is continuous**: it is locally
constant, since `χ(h) = χ(g)` whenever `h • a = g • a` for a generator `a` of `A`, and this is an
open condition on `h` as `A` is discrete. No compatibility of the topology of `G` with its
multiplication is needed. -/
theorem continuous_cyclicActionCharacter [NeZero n] (hA : Nat.card A = n) :
    Continuous (cyclicActionCharacter (G := G) hA) := by
  obtain ⟨a, ha⟩ := IsAddCyclic.exists_generator (α := A)
  have hao : addOrderOf a = n := (addOrderOf_eq_card_of_forall_mem_zmultiples ha).trans hA
  have hsmul : Continuous fun h : G ↦ h • a := continuous_id.smul continuous_const
  refine continuous_iff_continuousAt.2 fun g ↦
    (continuousAt_const (y := cyclicActionCharacter hA g)).congr ?_
  filter_upwards [hsmul.continuousAt.preimage_mem_nhds ((isOpen_discrete {g • a}).mem_nhds rfl)]
    with h hh
  exact (cyclicActionCharacter_eq_of_smul_eq hA hao
    ((Set.mem_singleton_iff.1 hh).trans (smul_eq_cyclicActionCharacter_nsmul hA g a))).symm

end CyclicCharacter

section FiniteCoefficients

variable (G : Type u) [Group G] [TopologicalSpace G]
  (M : Type v) [AddGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M]

/-- The fixed points of the action kernel on a finite discrete additive group are the whole group.
The additive group need not be commutative. -/
@[simp]
theorem fixedPoints_openActionKernel_eq_top :
    FixedPoints.addSubgroup (openActionKernel G M).toSubgroup M = ⊤ :=
  eq_top_iff.2 fun m _ g ↦ openActionKernel_smul_eq_self G M g m

end FiniteCoefficients

section Exhaustion

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type v} [AddGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The fixed-point subgroups over the open normal subgroups of a compact group exhaust a
discrete additive group with a continuous action. The additive group need not be commutative. -/
theorem iSup_fixedPoints_openNormal_eq_top :
    (⨆ U : OpenNormalSubgroup G, FixedPoints.addSubgroup U.toSubgroup M) = ⊤ := by
  refine eq_top_iff.2 fun m _ ↦ ?_
  obtain ⟨U, hm⟩ := exists_openNormalSubgroup_smul_eq_self (G := G) m
  exact AddSubgroup.mem_iSup_of_mem U fun u ↦ hm u u.property

end Exhaustion

section StabilizerOrbits

open _root_.MulAction

/-- If every point stabilizer in a group with separately continuous multiplication is compact and
open, every orbit of every point stabilizer is finite. -/
theorem FiniteStabilizerOrbits.of_isCompact_of_isOpen {G S : Type*} [Group G] [MulAction G S]
    [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hc : ∀ x : S, IsCompact (stabilizer G x : Set G))
    (ho : ∀ x : S, IsOpen (stabilizer G x : Set G)) : FiniteStabilizerOrbits G S where
  finite_orbit x y := by
    let K := stabilizer G x
    have : CompactSpace K := isCompact_iff_compactSpace.mp (hc x)
    have : SeparatelyContinuousMul K := K.toSubmonoid.separatelyContinuousMul
    exact IsOpen.finite_orbit ((ho y).preimage continuous_subtypeVal)

end StabilizerOrbits

end TauCeti
