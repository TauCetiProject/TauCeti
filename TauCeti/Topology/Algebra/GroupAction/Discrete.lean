/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.GroupTheory.GroupAction.OfQuotient
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.GroupTheory.GroupAction.Effective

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

For actions on discrete additive groups, the fixed-point subgroups over all open normal
subgroups exhaust the group; the additive group need not be commutative. These results supply
the openness and exhaustion properties used by the finite-quotient system for continuous
cohomology.

When every point stabilizer is compact and open, every orbit of every point stabilizer is finite
(`TauCeti.FiniteStabilizerOrbits.of_isCompact_of_isOpen`): it is the quotient of a compact group
by an open subgroup. More generally, whenever the stabilizer of a single point `x` is open in a
topological group `G`, the orbit map `g ↦ g • x` is locally constant
(`TauCeti.isLocallyConstant_smul_of_isOpen_stabilizer`, adapted from `New.isLocallyConstant_smul`
in `src/Lib/ClassField/Places/ProfiniteGalois.lean` of grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC) and every point-predicate locus `{g | P (g • x)}` is closed
(`TauCeti.isClosed_setOf_smul_of_isOpen_stabilizer`, adapted from `New.isClosed_setOf_smul` in
the same file).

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

/-- A function on `G` that is equivariant for an open subgroup `U` acting continuously on a
discrete space is locally constant: it is constant on the open neighbourhood `Stab(k g) * g`
of `g`. -/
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

/-- If the stabilizer of `x` in a topological group `G` is open, then the orbit map `g ↦ g • x` is
locally constant. -/
theorem isLocallyConstant_smul_of_isOpen_stabilizer {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G X] {x : X}
    (h : IsOpen (MulAction.stabilizer G x : Set G)) :
    IsLocallyConstant fun g : G ↦ g • x := by
  have : DiscreteTopology (G ⧸ MulAction.stabilizer G x) := QuotientGroup.discreteTopology h
  exact .of_discrete (MulAction.ofQuotientStabilizer G x)

/-- If the stabilizer of `x` in a topological group `G` is open, then for every predicate
`P : X → Prop` the locus `{g : G | P (g • x)}` is closed. -/
theorem isClosed_setOf_smul_of_isOpen_stabilizer {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G X] {x : X}
    (h : IsOpen (MulAction.stabilizer G x : Set G)) (P : X → Prop) :
    IsClosed {g : G | P (g • x)} :=
  isOpen_compl_iff.mp (isLocallyConstant_smul_of_isOpen_stabilizer h {y : X | ¬P y})

end OpenStabilizer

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

/-- If every point stabilizer is compact and open, every orbit of every point stabilizer is
finite. -/
theorem FiniteStabilizerOrbits.of_isCompact_of_isOpen {G S : Type*} [Group G] [MulAction G S]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (hc : ∀ x : S, IsCompact (stabilizer G x : Set G))
    (ho : ∀ x : S, IsOpen (stabilizer G x : Set G)) : FiniteStabilizerOrbits G S where
  finite_orbit x y := by
    let K := stabilizer G x
    have : CompactSpace K := isCompact_iff_compactSpace.mp (hc x)
    have hopen : IsOpen (stabilizer K y : Set K) := (ho y).preimage continuous_subtypeVal
    have : Finite (K ⧸ stabilizer K y) := (stabilizer K y).quotient_finite_of_isOpen hopen
    exact Set.finite_coe_iff.mp (.of_equiv _ (orbitEquivQuotientStabilizer K y).symm)

end StabilizerOrbits

end TauCeti
