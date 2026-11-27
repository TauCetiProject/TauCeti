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
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Connected.TotallyDisconnected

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
by an open subgroup.

When left multiplication in `G` is continuous (`ContinuousConstSMul G G`) and a point stabilizer
is open, the orbit map `g ↦ g • x` is locally constant (`TauCeti.isLocallyConstant_smul`). A
faithful action with locally constant orbit maps makes the acting space totally separated
(`TauCeti.totallySeparatedSpace_of_isLocallyConstant_smul`), and when the acting group is compact,
maps intertwining locally constant orbit maps along an injection are continuous
(`TauCeti.continuous_of_isLocallyConstant_smul`) and compatible maps are closed embeddings
(`TauCeti.isClosedEmbedding_of_smul_eq_smul`).

Mathlib supplies open point stabilizers, open normal subgroups inside clopen neighborhoods of
the identity in compact groups, and the quotient action on fixed points of a normal subgroup.
We use its fixed-point objects throughout.

## Provenance

The locally constant orbit-map section (`TauCeti.isLocallyConstant_smul`,
`TauCeti.totallySeparatedSpace_of_isLocallyConstant_smul`,
`TauCeti.continuous_of_isLocallyConstant_smul`, and `TauCeti.isClosedEmbedding_of_smul_eq_smul`) is
adapted from `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0,
Copyright 2026 Anthropic, PBC), file `grh/src/Lib/ClassField/Places/ProfiniteGalois.lean`,
together with path, module, and import updates from `leanprover-community/riemann-hypothesis`
(`47fcde57c49eedd5a6352f4c8745d30bebbe4b0b`, `dba5aded4bf78456fb1df3d46e7c73a1c0d009d6`,
`481bcab76c4f9e841bf6d88b2a21ab93098e69ee`, `5164fa12d2df4dc68508d4ab7238aa5f66c94370`, and
`b729dcfe9f0cd78aebcc448c214d1d634e7152f6`).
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

section LocallyConstant

/-- An orbit map `g ↦ g • x` is locally constant when left multiplication in `G` is continuous and
the stabilizer of `x` is open. -/
theorem isLocallyConstant_smul {G X : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] [MulAction G X] {x : X}
    (hx : IsOpen (MulAction.stabilizer G x : Set G)) :
    IsLocallyConstant fun g : G ↦ g • x :=
  (IsLocallyConstant.iff_exists_open _).2 fun g ↦
    ⟨(g⁻¹ * ·) ⁻¹' (MulAction.stabilizer G x : Set G),
      hx.preimage (continuous_const_smul g⁻¹),
      by simp, fun g' hg' ↦ by
        rw [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul] at hg'
        exact inv_smul_eq_iff.mp hg'⟩

/-- A topological space acting faithfully with locally constant orbit maps is totally
separated. -/
theorem totallySeparatedSpace_of_isLocallyConstant_smul {G X : Type*}
    [TopologicalSpace G] [SMul G X] [FaithfulSMul G X]
    (hG : ∀ x : X, IsLocallyConstant fun g : G ↦ g • x) :
    TotallySeparatedSpace G := by
  refine totallySeparatedSpace_iff_exists_isClopen.mpr fun g₁ g₂ hne ↦ ?_
  have hx : ∃ x : X, g₁ • x ≠ g₂ • x := by
    by_contra! h
    exact hne (eq_of_smul_eq_smul h)
  obtain ⟨x, hx⟩ := hx
  exact ⟨(fun g : G ↦ g • x) ⁻¹' {g₁ • x}, (hG x).isClopen_fiber (g₁ • x), rfl, hx.symm⟩

/-- A map into a compact space acting faithfully with locally constant orbit maps is continuous
if it intertwines along an injection with an action whose orbit maps are locally constant. -/
theorem continuous_of_isLocallyConstant_smul {G G' X Y : Type*}
    [TopologicalSpace G] [CompactSpace G] [SMul G X] [FaithfulSMul G X]
    (hG : ∀ x : X, IsLocallyConstant fun g : G ↦ g • x)
    [TopologicalSpace G'] [SMul G' Y] {j : X → Y} (hj : Function.Injective j)
    {φ : G' → G} (hφ : ∀ (g : G') (x : X), j (φ g • x) = g • j x)
    (hG' : ∀ x : X, IsLocallyConstant fun g : G' ↦ g • j x) :
    Continuous φ := by
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have h_emb : Topology.IsClosedEmbedding fun (g : G) (x : X) ↦ g • x :=
    (continuous_pi fun x ↦ (hG x).continuous).isClosedEmbedding
      fun _ _ h ↦ eq_of_smul_eq_smul (congrFun h)
  refine h_emb.continuous_iff.mpr (continuous_pi fun x ↦ IsLocallyConstant.continuous ?_)
  have h_const : IsLocallyConstant fun g : G' ↦ j (φ g • x) := by
    simpa only [hφ] using hG' x
  exact h_const.desc _ j hj

/-- A map between compact spaces acting faithfully with locally constant orbit maps that
intertwines the actions is a closed embedding. -/
theorem isClosedEmbedding_of_smul_eq_smul {G G' X : Type*}
    [TopologicalSpace G] [CompactSpace G] [SMul G X] [FaithfulSMul G X]
    (hG : ∀ x : X, IsLocallyConstant fun g : G ↦ g • x)
    [TopologicalSpace G'] [CompactSpace G'] [SMul G' X] [FaithfulSMul G' X]
    (hG' : ∀ x : X, IsLocallyConstant fun g : G' ↦ g • x)
    (φ : G' → G) (hφ : ∀ (g : G') (x : X), φ g • x = g • x) :
    Topology.IsClosedEmbedding φ := by
  have := totallySeparatedSpace_of_isLocallyConstant_smul hG
  have h_inj : Function.Injective φ := fun g g' h_eq ↦
    eq_of_smul_eq_smul fun x ↦ by rw [← hφ, h_eq, hφ]
  exact (continuous_of_isLocallyConstant_smul hG Function.injective_id hφ hG').isClosedEmbedding
    h_inj

end LocallyConstant

end TauCeti
