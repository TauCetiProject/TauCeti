/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Quotient.MapComap
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Topology of open subgroups and their coset spaces

An open subgroup `U : OpenSubgroup G` carries a `Group` structure through `SubgroupClass` and the
subspace topology through `SetLike.coe`, but instance search does not unfold `↥U` to
`↥U.toSubgroup`. Consequently Mathlib's `Subgroup` instances for topological groups do not fire
directly on `U : OpenSubgroup G`, nor does the open-subset theorem `IsOpen.locallyCompactSpace`.

This file registers those instances directly on `OpenSubgroup G` (and `OpenAddSubgroup G`):
separate and joint continuity of multiplication, continuity of inversion, `IsTopologicalGroup`,
`LocallyCompactSpace` (using openness alone), and `WeaklyLocallyCompactSpace` and `CompactSpace`
(using that an open subgroup of a topological group with separately continuous multiplication is
also closed).

The continuity criteria `OpenSubgroup.continuous_mk_inf_iff` and
`OpenSubgroup.continuous_mk_comap_iff` describe maps into coset spaces of intersections and
preimages. These apply to arbitrary open subgroups, without normality. Separate continuity of
multiplication makes the target coset spaces discrete; the preimage criterion only needs this
on the target group of the homomorphism.

A compact set meets only finitely many left cosets of an open subgroup
(`IsCompact.finite_image_mk`), since the coset space is discrete. Hence a map constant on these
cosets takes only finitely many values at points coming from a compact set
(`QuotientGroup.finite_range_inter_support`), and homomorphisms that eventually map each point of a
compact part of a subgroup into `L`, and eventually map an open part of the subgroup into `L`, do so
uniformly on the compact part (`IsCompact.eventually_forall_apply_mem`).

## Main instances and results

* `OpenSubgroup.instSeparatelyContinuousMul`, `OpenSubgroup.instContinuousMul`,
  `OpenSubgroup.instContinuousInv`, `OpenSubgroup.instIsTopologicalGroup`: topological group
  operations on an open subgroup, with additive versions on `OpenAddSubgroup`.
* `OpenSubgroup.instLocallyCompactSpace`, `OpenSubgroup.instWeaklyLocallyCompactSpace`,
  `OpenSubgroup.instCompactSpace`: local compactness and compactness inherited from the ambient
  group, with additive versions on `OpenAddSubgroup`.
* `OpenSubgroup.directedOn_ge_isCompact_and_le`, `OpenSubgroup.isCoinitial_isCompact_and_le`:
  compact open subgroups below a given open subgroup `U₀` are downward-directed, and when `U₀` is
  compact they form a coinitial family in `OpenSubgroup G`.
* `OpenSubgroup.isLocallyConstant_of_forall_mul_eq`: a function invariant under left
  multiplication by an open subgroup is locally constant.
* `MonoidHom.continuous_iff_continuous_comp_of_isOpenEmbedding`, with its additive version:
  continuity of a homomorphism out of a group can be tested after composition with a homomorphism
  that is an open embedding. `MonoidHom.continuous_iff_continuous_domRestrict_of_isOpen` is the
  case of the inclusion of an open subgroup.
* `MonoidHom.isOpenEmbedding_of_isEmbedding_prod`, with its additive version: the kernel of `d` is
  an open subgroup of a group `W` with the topology induced by `(i, d) : W → G × D`, for `D`
  discrete, and its topology is that induced by `i`.
* `MonoidHom.exists_openSubgroup_forall_iff`: a property holds on an open subgroup of the target of
  a continuous open homomorphism if and only if its pullback holds on an open subgroup of the
  source.
* `Subgroup.continuous_iff_forall_continuous_mul_of_isOpen`: continuity of a map can be tested on
  the right cosets of an open subgroup.
* `Subgroup.continuous_of_isOpen_of_map_mul_eq_mul`: a choice of representatives of the right
  cosets of an open subgroup is continuous.
* `MonoidHom.openSubgroupComapOrderIsoOfSurjective`: the correspondence theorem for a surjective
  homomorphism with open kernel, between the subgroups of its target and the open subgroups of its
  source containing the kernel.
* `IsCompact.finite_image_mk`: a compact set meets only finitely many left cosets of an open
  subgroup.
* `IsCompact.eventually_forall_apply_mem`: for `K` compact, a family of homomorphisms that
  eventually maps each element of `K ∩ H`, and all of `W ∩ H` for an open subgroup `W`, into `L`
  eventually maps all of `K ∩ H` into `L`.
* `QuotientGroup.finite_range_inter_support`: if `r` is constant on the left cosets of an open
  subgroup and every point of its image where `F` does not vanish comes from a compact set, there
  are finitely many such points.
* `QuotientGroup.countable_of_isOpen`, `QuotientAddGroup.countable_of_isOpen`: the discrete
  quotient of a separable group by an open subgroup is countable, and
  `QuotientGroup.countable_of_isOpen_of_lindelofSpace`,
  `QuotientAddGroup.countable_of_isOpen_of_lindelofSpace` the same for a Lindelöf (for instance
  σ-compact) group.
* `Subgroup.isOpen_map_subtype`: an open subgroup of an open subgroup `J` of `G` is open in `G`.
* `Subgroup.isOpen_conjAct_smul_subgroupOf`: for `K` open, `H ∩ aKa⁻¹` is open in `H`.
* `Subgroup.isClosed_of_isOpen_subgroupOf`, `AddSubgroup.isClosed_of_isOpen_addSubgroupOf`: a
  subgroup open in a closed subgroup is closed.
-/

public section

namespace OpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- An open subgroup of a group with separately continuous multiplication has separately
continuous multiplication. -/
@[to_additive /-- An open additive subgroup of an additive group with separately continuous
addition has separately continuous addition. -/]
instance instSeparatelyContinuousMul [SeparatelyContinuousMul G] (U : OpenSubgroup G) :
    SeparatelyContinuousMul U :=
  U.toSubgroup.toSubmonoid.separatelyContinuousMul

/-- An open subgroup of a group with continuous multiplication has continuous multiplication. -/
@[to_additive /-- An open additive subgroup of an additive group with continuous addition has
continuous addition. -/]
instance instContinuousMul [ContinuousMul G] (U : OpenSubgroup G) : ContinuousMul U :=
  U.toSubgroup.toSubmonoid.continuousMul

/-- An open subgroup of a group with continuous inversion has continuous inversion. -/
@[to_additive /-- An open additive subgroup of an additive group with continuous negation has
continuous negation. -/]
instance instContinuousInv [ContinuousInv G] (U : OpenSubgroup G) : ContinuousInv U :=
  ⟨continuous_inv.subtype_map fun _ hx ↦ inv_mem hx⟩

/-- An open subgroup of a topological group is a topological group. -/
@[to_additive /-- An open additive subgroup of a topological additive group is a topological
additive group. -/]
instance instIsTopologicalGroup [IsTopologicalGroup G] (U : OpenSubgroup G) :
    IsTopologicalGroup U where

/-- An open subgroup of a locally compact group is locally compact. -/
@[to_additive /-- An open additive subgroup of a locally compact additive group is locally
compact. -/]
instance instLocallyCompactSpace [LocallyCompactSpace G] (U : OpenSubgroup G) :
    LocallyCompactSpace U :=
  U.isOpen.locallyCompactSpace

/-- An open subgroup of a weakly locally compact group with separately continuous multiplication is
weakly locally compact, since it is closed. -/
@[to_additive /-- An open additive subgroup of a weakly locally compact additive group with
separately continuous addition is weakly locally compact, since it is closed. -/]
instance instWeaklyLocallyCompactSpace [SeparatelyContinuousMul G] [WeaklyLocallyCompactSpace G]
    (U : OpenSubgroup G) : WeaklyLocallyCompactSpace U :=
  U.isClosed.weaklyLocallyCompactSpace

/-- An open subgroup of a compact group with separately continuous multiplication is compact, since
it is closed. -/
@[to_additive /-- An open additive subgroup of a compact additive group with separately continuous
addition is compact, since it is closed. -/]
instance instCompactSpace [SeparatelyContinuousMul G] [CompactSpace G] (U : OpenSubgroup G) :
    CompactSpace U :=
  isCompact_iff_compactSpace.mp U.isClosed.isCompact

/-- For any open subgroup `U₀`, the compact open subgroups contained in `U₀` are downward-directed
(directed under `≥`). -/
@[to_additive /-- For any open additive subgroup `U₀`, the compact open additive subgroups
contained in `U₀` are downward-directed (directed under `≥`). -/]
theorem directedOn_ge_isCompact_and_le [SeparatelyContinuousMul G] (U₀ : OpenSubgroup G) :
    DirectedOn (· ≥ ·) {V : OpenSubgroup G | IsCompact (V : Set G) ∧ V ≤ U₀} :=
  directedOn_of_inf_mem fun V₁ V₂ h₁ _ ↦
    ⟨h₁.1.of_isClosed_subset (V₁ ⊓ V₂).isClosed inf_le_left, inf_le_of_left_le h₁.2⟩

/-- **Cofinality under reverse inclusion.** The compact open subgroups contained in a given compact
open subgroup `U₀` are coinitial in `OpenSubgroup G` (that is, cofinal in `(OpenSubgroup G)ᵒᵈ`
under reverse inclusion `≥`): every open subgroup `W` contains `U₀ ⊓ W`. -/
@[to_additive /-- **Cofinality under reverse inclusion.** The compact open additive subgroups
contained in a given compact open additive subgroup `U₀` are coinitial in `OpenAddSubgroup G` (that
is, cofinal in `(OpenAddSubgroup G)ᵒᵈ` under reverse inclusion `≥`): every open additive subgroup
`W` contains `U₀ ⊓ W`. -/]
theorem isCoinitial_isCompact_and_le [SeparatelyContinuousMul G] {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) :
    IsCoinitial {V : OpenSubgroup G | IsCompact (V : Set G) ∧ V ≤ U₀} :=
  fun W ↦ ⟨U₀ ⊓ W, ⟨hU₀.of_isClosed_subset (U₀ ⊓ W).isClosed inf_le_left, inf_le_left⟩,
    inf_le_right⟩

/-- A function on `G` invariant under left multiplication by an open subgroup is locally
constant. -/
@[to_additive /-- A function on `G` invariant under left addition by an open additive subgroup is
locally constant. -/]
theorem isLocallyConstant_of_forall_mul_eq [SeparatelyContinuousMul G] (U : OpenSubgroup G)
    {α : Type*} {f : G → α} (hf : ∀ u ∈ U, ∀ g, f (u * g) = f g) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq f).2 fun x ↦ ?_
  filter_upwards [(continuous_mul_const x⁻¹).continuousAt.preimage_mem_nhds
    (by simpa using U.mem_nhds_one)] with y hy
  simpa using hf _ hy x

variable {H X : Type*} [Group H] [TopologicalSpace H] [TopologicalSpace X]

/-- A map into the coset space of an intersection of open subgroups is continuous if and only
if its projections to both coset spaces are continuous. Normality is not required. -/
theorem continuous_mk_inf_iff [SeparatelyContinuousMul G] {U V : OpenSubgroup G} {g : X → G} :
    (Continuous fun x ↦ (g x : G ⧸ (U ⊓ V).toSubgroup)) ↔
      (Continuous fun x ↦ (g x : G ⧸ U.toSubgroup)) ∧
      (Continuous fun x ↦ (g x : G ⧸ V.toSubgroup)) := by
  constructor
  · exact fun h ↦ ⟨(Subgroup.continuous_quotientMapOfLE inf_le_left).comp h,
      (Subgroup.continuous_quotientMapOfLE inf_le_right).comp h⟩
  · rintro ⟨hU, hV⟩
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro x
    have hfiber :
        (fun y ↦ (g y : G ⧸ (U ⊓ V).toSubgroup)) ⁻¹' {(g x : G ⧸ (U ⊓ V).toSubgroup)} =
          (fun y ↦ (g y : G ⧸ U.toSubgroup)) ⁻¹' {(g x : G ⧸ U.toSubgroup)} ∩
          (fun y ↦ (g y : G ⧸ V.toSubgroup)) ⁻¹' {(g x : G ⧸ V.toSubgroup)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, QuotientGroup.eq]
      exact Subgroup.mem_inf
    rw [hfiber]
    exact (hU.isOpen_preimage _ (isOpen_discrete _)).inter
      (hV.isOpen_preimage _ (isOpen_discrete _))

/-- A map into the coset space of the preimage of an open subgroup is continuous if and only
if its composite with the homomorphism and the target coset projection is continuous.
Normality and continuity of the group operations on the source are not required. -/
theorem continuous_mk_comap_iff [SeparatelyContinuousMul H] (U : OpenSubgroup H) (f : G →* H)
    (hf : Continuous f) {g : X → G} :
    (Continuous fun x ↦ (g x : G ⧸ (U.comap f hf).toSubgroup)) ↔
      (Continuous fun x ↦ (f (g x) : H ⧸ U.toSubgroup)) := by
  constructor
  · exact fun h ↦ ((TauCeti.QuotientGroup.continuous_mapComap hf U.toSubgroup).comp h).congr
      fun x ↦ TauCeti.QuotientGroup.mapComap_mk f U.toSubgroup (g x)
  · intro h
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro x
    have hfiber :
        (fun y ↦ (g y : G ⧸ (U.comap f hf).toSubgroup)) ⁻¹'
          {(g x : G ⧸ (U.comap f hf).toSubgroup)} =
        (fun y ↦ (f (g y) : H ⧸ U.toSubgroup)) ⁻¹' {(f (g x) : H ⧸ U.toSubgroup)} := by
      ext y
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff,
        ← TauCeti.QuotientGroup.mapComap_mk f U.toSubgroup,
        ← TauCeti.QuotientGroup.mapComap_mk f U.toSubgroup]
      exact (TauCeti.QuotientGroup.injective_mapComap f U.toSubgroup).eq_iff.symm
    rw [hfiber]
    exact h.isOpen_preimage _ (isOpen_discrete _)

end OpenSubgroup

/-- When right translations are continuous, a map out of a group with an open subgroup `H` is
continuous if and only if its restriction to each right coset `H * x`, read as a map on `H`, is
continuous. -/
theorem Subgroup.continuous_iff_forall_continuous_mul_of_isOpen {G X : Type*} [Group G]
    [TopologicalSpace G] [ContinuousConstSMul Gᵐᵒᵖ G] [TopologicalSpace X] (H : Subgroup G)
    (hH : IsOpen (H : Set G)) {f : G → X} :
    Continuous f ↔ ∀ x : G, Continuous fun h : H ↦ f (h * x) := by
  refine ⟨fun hf x ↦
    hf.comp ((continuous_const_smul (MulOpposite.op x)).comp continuous_subtypeVal),
    fun hf ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  have he : Topology.IsOpenEmbedding fun h : H ↦ (h : G) * x :=
    (Homeomorph.smul (MulOpposite.op x)).isOpenEmbedding.comp hH.isOpenEmbedding_subtypeVal
  have h₁ : ContinuousAt (fun h : H ↦ f (h * x)) 1 := (hf x).continuousAt
  simpa using he.continuousAt_iff.mp h₁

/-- When right translations are continuous, a map `r` from a group to an open subgroup `H` with
`r (h * x) = h * r x` is continuous. Such a map is a choice of the representative `(r x)⁻¹ * x` in
each right coset `H * x`. -/
theorem Subgroup.continuous_of_isOpen_of_map_mul_eq_mul {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul Gᵐᵒᵖ G] (H : Subgroup G) (hH : IsOpen (H : Set G)) {r : G → H}
    (hr : ∀ (h : H) (x : G), r (h * x) = h * r x) : Continuous r := by
  rw [H.continuous_iff_forall_continuous_mul_of_isOpen hH]
  intro x
  simp only [hr]
  exact ((continuous_const_smul (MulOpposite.op (r x : G))).comp continuous_subtypeVal).subtype_mk _

/-- When left translations on the source and target are continuous, a homomorphism `ψ` out of a
group is continuous if and only if `ψ ∘ ι` is continuous, for a homomorphism `ι` that is an open
embedding.
The source of `ψ` must be a group: translation from a point to `1` uses inverses. -/
@[to_additive /-- When left translations on the source and target are continuous, a homomorphism
`ψ` out of an additive group is continuous if and only if `ψ ∘ ι` is continuous, for a homomorphism
`ι` that is an open embedding. -/]
theorem MonoidHom.continuous_iff_continuous_comp_of_isOpenEmbedding {H G A : Type*}
    [MulOneClass H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [ContinuousConstSMul G G]
    [MulOneClass A] [TopologicalSpace A] [ContinuousConstSMul A A]
    (ψ : G →* A) {ι : H →* G} (hι : Topology.IsOpenEmbedding ι) :
    Continuous ψ ↔ Continuous (ψ.comp ι) := by
  refine ⟨fun h ↦ h.comp hι.continuous, fun h ↦ ?_⟩
  have h₁ : ContinuousAt ψ 1 := by
    rw [← map_one ι, ← hι.continuousAt_iff]
    exact h.continuousAt
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have htranslate : ContinuousAt (fun y ↦ x⁻¹ * y) x :=
    (continuous_const_smul x⁻¹).continuousAt
  have h₁' : ContinuousAt ψ (x⁻¹ * x) := by simpa using h₁
  have hpull := h₁'.comp htranslate
  simpa [Function.comp_def, smul_eq_mul, ← map_mul, mul_assoc] using
    (continuous_const_smul (ψ x)).continuousAt.comp hpull

/-- Let `W` have the topology induced by homomorphisms `i : W → G` and `d : W → D`, with `D`
discrete. A homomorphism `j : N → W` onto the kernel of `d` is an open embedding if `i ∘ j` is an
embedding. -/
@[to_additive /-- Let `W` have the topology induced by homomorphisms `i : W → G` and `d : W → D`
of additive groups, with `D` discrete. A homomorphism `j : N → W` onto the kernel of `d` is an open
embedding if `i ∘ j` is an embedding. -/]
theorem MonoidHom.isOpenEmbedding_of_isEmbedding_prod {N W G D : Type*} [Group N]
    [TopologicalSpace N] [Group W] [TopologicalSpace W] [Group G] [TopologicalSpace G] [Group D]
    [TopologicalSpace D] [DiscreteTopology D] (j : N →* W) {i : W →* G} {d : W →* D}
    (h : Topology.IsEmbedding (i.prod d)) (hij : Topology.IsEmbedding (i.comp j))
    (hj : j.range = d.ker) : Topology.IsOpenEmbedding j := by
  have hi : Continuous i := continuous_fst.comp h.continuous
  have hd : Continuous d := continuous_snd.comp h.continuous
  have hdj (n : N) : d (j n) = 1 := d.mem_ker.1 (hj.le ⟨n, rfl⟩)
  have hc : Continuous j := h.continuous_iff.2 <|
    (hij.continuous.prodMk continuous_const).congr fun n ↦ Prod.ext rfl (hdj n).symm
  refine ⟨.of_comp hc hi hij, ?_⟩
  rw [← MonoidHom.coe_range, hj, MonoidHom.coe_ker]
  exact (isOpen_discrete _).preimage hd

/-- When left translations on the source and target are continuous, a group homomorphism is
continuous if and only if its restriction to an open subgroup is continuous. -/
theorem MonoidHom.continuous_iff_continuous_domRestrict_of_isOpen {G A : Type*}
    [Group G] [TopologicalSpace G] [ContinuousConstSMul G G]
    [MulOneClass A] [TopologicalSpace A] [ContinuousConstSMul A A]
    (ψ : G →* A) {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    Continuous ψ ↔ Continuous (ψ.domRestrict H) :=
  ψ.continuous_iff_continuous_comp_of_isOpenEmbedding (ι := H.subtype) hH.isOpenEmbedding_subtypeVal

/-- Let `f : H → G` be a continuous open homomorphism, for example the inclusion of an open
subgroup. A property holds on an open subgroup of `G` if and only if its pullback along `f` holds on
an open subgroup of `H`. -/
@[to_additive /-- Let `f : H → G` be a continuous open homomorphism of additive groups, for example
the inclusion of an open additive subgroup. A property holds on an open additive subgroup of `G` if
and only if its pullback along `f` holds on an open additive subgroup of `H`. -/]
theorem MonoidHom.exists_openSubgroup_forall_iff {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (f : H →* G) (hf : Continuous f) (hfo : IsOpenMap f)
    {p : G → Prop} :
    (∃ U : OpenSubgroup G, ∀ g ∈ U, p g) ↔ ∃ V : OpenSubgroup H, ∀ h ∈ V, p (f h) := by
  refine ⟨fun ⟨U, hU⟩ ↦ ⟨U.comap f hf, fun h hh ↦ hU _ hh⟩,
    fun ⟨V, hV⟩ ↦ ⟨⟨V.toSubgroup.map f, hfo _ V.isOpen⟩, ?_⟩⟩
  rintro _ ⟨h, hh, rfl⟩
  exact hV h hh

section Correspondence

variable {G Q : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [Group Q]

/-- **The correspondence theorem for open subgroups.** For a surjective homomorphism `f : G →* Q`
whose kernel `U` is open, taking preimages identifies the subgroups of `Q` with the open subgroups
of `G` containing `U`; the inverse takes images. This is
`MonoidHom.subgroupComapOrderIsoOfSurjective`, read on open subgroups: a subgroup containing the
open kernel is open. The kernel is given as a subgroup `U` with `f.ker = U`, so that the
correspondence can be stated with the caller's own name for it. -/
noncomputable def MonoidHom.openSubgroupComapOrderIsoOfSurjective (f : G →* Q)
    (hf : Function.Surjective f) {U : Subgroup G} (hU : f.ker = U) (hUo : IsOpen (U : Set G)) :
    Subgroup Q ≃o {H : OpenSubgroup G // U ≤ H.toSubgroup} :=
  (f.subgroupComapOrderIsoOfSurjective hf).trans
    { toFun K := ⟨⟨K.val, Subgroup.isOpen_mono (hU.symm.trans_le (Set.mem_Ici.mp K.property)) hUo⟩,
        hU.symm.trans_le (Set.mem_Ici.mp K.property)⟩
      invFun H := ⟨H.val.toSubgroup, Set.mem_Ici.mpr (hU.trans_le H.property)⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Subtype.mk_le_mk.trans (OpenSubgroup.toSubgroup_le.symm.trans
        Subtype.coe_le_coe) }

/-- The correspondence for open subgroups takes preimages. -/
@[simp]
theorem MonoidHom.coe_openSubgroupComapOrderIsoOfSurjective_apply (f : G →* Q)
    (hf : Function.Surjective f) {U : Subgroup G} (hU : f.ker = U) (hUo : IsOpen (U : Set G))
    (K : Subgroup Q) :
    ((f.openSubgroupComapOrderIsoOfSurjective hf hU hUo K : OpenSubgroup G) : Subgroup G) =
      K.comap f :=
  f.coe_subgroupComapOrderIsoOfSurjective_apply hf K

/-- The inverse of the correspondence for open subgroups takes images. -/
@[simp]
theorem MonoidHom.openSubgroupComapOrderIsoOfSurjective_symm_apply (f : G →* Q)
    (hf : Function.Surjective f) {U : Subgroup G} (hU : f.ker = U) (hUo : IsOpen (U : Set G))
    (H : {H : OpenSubgroup G // U ≤ H.toSubgroup}) :
    (f.openSubgroupComapOrderIsoOfSurjective hf hU hUo).symm H = H.val.toSubgroup.map f :=
  f.subgroupComapOrderIsoOfSurjective_symm_apply hf _

end Correspondence

/-- A compact set meets only finitely many left cosets of an open subgroup. -/
theorem IsCompact.finite_image_mk {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {K : Set G} (hK : IsCompact K) (W : OpenSubgroup G) :
    (((↑) : G → G ⧸ (W : Subgroup G)) '' K).Finite := by
  have := QuotientGroup.discreteTopology W.isOpen
  exact (hK.image continuous_quotient_mk').finite_of_discrete

/-- **Uniformity on compact sets.** Let `f i` be a family of homomorphisms from a group `G` to a
monoid `G'`, let `H` be a subgroup of `G` and `L` a submonoid of `G'`, and let `K` be a compact
subset of `G`. If eventually `f i` maps `W ∩ H` into `L` for an open subgroup `W`, and eventually
maps any given element of `K ∩ H` into `L`, then it eventually maps `K ∩ H` into `L`. -/
theorem IsCompact.eventually_forall_apply_mem {G G' ι : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [Monoid G'] {f : ι → G →* G'} {l : Filter ι} {H : Subgroup G}
    {W : OpenSubgroup G} {L : Submonoid G'} {K : Set G} (hK : IsCompact K)
    (hW : ∀ᶠ i in l, ∀ x ∈ W.toSubgroup ⊓ H, f i x ∈ L)
    (hKH : ∀ x ∈ K ∩ H, ∀ᶠ i in l, f i x ∈ L) :
    ∀ᶠ i in l, ∀ x ∈ K ∩ H, f i x ∈ L := by
  -- `K ∩ H` meets finitely many cosets of `W`, and one representative of each suffices.
  have hfin : ((QuotientGroup.mk : G → G ⧸ W.toSubgroup) '' (K ∩ H)).Finite :=
    (hK.finite_image_mk W).subset (Set.image_mono Set.inter_subset_left)
  have hcoset : ∀ q ∈ (QuotientGroup.mk : G → G ⧸ W.toSubgroup) '' (K ∩ H), ∀ᶠ i in l,
      ∀ x ∈ H, QuotientGroup.mk x = q → f i x ∈ L := by
    rintro _ ⟨r, hr, rfl⟩
    filter_upwards [hW, hKH r hr] with i hi hir x hx hq
    simpa [← map_mul] using L.mul_mem hir (hi (r⁻¹ * x)
      ⟨QuotientGroup.eq.1 hq.symm, H.mul_mem (H.inv_mem hr.2) hx⟩)
  filter_upwards [hfin.eventually_all.2 hcoset] with i hi x hx
  exact hi _ (Set.mem_image_of_mem _ hx) x hx.2 rfl

/-- **Finitely many points of a parametrised set come from a compact set.** Let `r` be constant on
the left cosets of an open subgroup `L`. If every point of the image of `r` where `F` is not zero
comes from a compact set `C`, there are finitely many such points: `C` meets finitely many cosets
of `L`.

Adapted from `New.Variety.finite_range_inter_support` in
`src/Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean` of
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. Here
multiplication is only separately continuous, and `r` need not separate the cosets of `L`. -/
theorem QuotientGroup.finite_range_inter_support {M X R : Type*} [Group M] [TopologicalSpace M]
    [SeparatelyContinuousMul M] [Zero R] {L : Subgroup M} {r : M → X} {F : X → R}
    (hL : IsOpen (L : Set M)) (hr : ∀ m m' : M, m⁻¹ * m' ∈ L → r m = r m') {C : Set M}
    (hC : IsCompact C) (h_supp : ∀ m : M, F (r m) ≠ 0 → ∃ m' ∈ C, r m' = r m) :
    (Set.range r ∩ {p : X | F p ≠ 0}).Finite := by
  refine ((hC.finite_image_mk ⟨L, hL⟩).image
    (Quotient.lift r fun m m' h ↦ hr m m' (leftRel_apply.1 h))).subset ?_
  rintro _ ⟨⟨m, rfl⟩, hm⟩
  obtain ⟨m', hm', h_eq⟩ := h_supp m hm
  exact ⟨(m' : M ⧸ L), ⟨m', hm', rfl⟩, h_eq⟩

/-- The discrete quotient `G ⧸ J` of a separable group with separately continuous multiplication
by an open subgroup `J` is countable. -/
@[to_additive /-- The discrete quotient `G ⧸ J` of a separable additive group with separately
continuous addition by an open additive subgroup `J` is countable. -/]
theorem QuotientGroup.countable_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [TopologicalSpace.SeparableSpace G] {J : Subgroup G}
    (hJ : IsOpen (J : Set G)) : Countable (G ⧸ J) := by
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology hJ
  have : TopologicalSpace.SeparableSpace (G ⧸ J) :=
    QuotientGroup.mk_surjective.denseRange.separableSpace QuotientGroup.continuous_mk
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance

/-- The discrete quotient `G ⧸ J` of a Lindelöf group with separately continuous multiplication
by an open subgroup `J` is countable. This covers σ-compact groups, in particular the locally
compact groups that are countable at infinity. -/
@[to_additive /-- The discrete quotient `G ⧸ J` of a Lindelöf additive group with separately
continuous addition by an open additive subgroup `J` is countable. -/]
theorem QuotientGroup.countable_of_isOpen_of_lindelofSpace {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [LindelofSpace G] {J : Subgroup G}
    (hJ : IsOpen (J : Set G)) : Countable (G ⧸ J) := by
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology hJ
  have : LindelofSpace (G ⧸ J) := Quotient.lindelofSpace
  exact countable_of_Lindelof_of_discrete

namespace Subgroup

/-- If `J` is an open subgroup of `G` and `H` is an open subgroup of `J`, then `H` is open in
`G`. -/
@[to_additive /-- If `J` is an open additive subgroup of `G` and `H` is an open additive subgroup of
`J`, then `H` is open in `G`. -/]
theorem isOpen_map_subtype {G : Type*} [Group G] [TopologicalSpace G] {J : Subgroup G}
    (hJ : IsOpen (J : Set G)) {H : Subgroup J} (hH : IsOpen (H : Set J)) :
    IsOpen (H.map J.subtype : Set G) := by
  rw [coe_map]
  exact hJ.isOpenMap_subtypeVal _ hH

open scoped Pointwise

/-- For `K` open, `H ∩ aKa⁻¹`, as a subgroup of `H`, is open in `H`. -/
theorem isOpen_conjAct_smul_subgroupOf {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (H : Subgroup G) {K : Subgroup G} (hK : IsOpen (K : Set G))
    (a : G) : IsOpen ((ConjAct.toConjAct a • K).subgroupOf H : Set H) :=
  H.subgroupOf_isOpen _ (by rw [coe_pointwise_smul]; exact hK.smul _)

/-- A subgroup open in a closed subgroup is closed. -/
@[to_additive /-- An additive subgroup open in a closed additive subgroup is closed. -/]
theorem isClosed_of_isOpen_subgroupOf {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H K : Subgroup G} (h : H ≤ K) (hK : IsClosed (K : Set G))
    (hH : IsOpen (H.subgroupOf K : Set K)) : IsClosed (H : Set G) := by
  have hc : IsClosed (H.subgroupOf K : Set K) := (H.subgroupOf K).isClosed_of_isOpen hH
  convert hK.isClosedEmbedding_subtypeVal.isClosedMap _ hc using 1
  ext g
  exact ⟨fun hg ↦ ⟨⟨g, h hg⟩, Subgroup.mem_subgroupOf.mpr hg, rfl⟩,
    fun ⟨k, hk, hkg⟩ ↦ hkg ▸ Subgroup.mem_subgroupOf.mp hk⟩

end Subgroup

/-- Composing a homomorphism with any function gives a continuous map if the homomorphism
is trivial on the intersection of its domain with an open subgroup. -/
theorem MonoidHom.continuous_comp_of_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {A Y : Type*} [Monoid A] [TopologicalSpace Y] {K : Subgroup G}
    (θ : K →* A) (U : OpenSubgroup G) (hθ : ∀ u : K, (u : G) ∈ U → θ u = 1)
    (f : A → Y) : Continuous fun u : K ↦ f (θ u) := by
  have hle : U.toSubgroup.subgroupOf K ≤ θ.ker := hθ
  have hker : IsOpen (θ.ker : Set K) := Subgroup.isOpen_mono hle
    (U.isOpen.preimage continuous_subtypeVal)
  exact ((θ.isLocallyConstant_of_isOpen_ker hker).comp f).continuous
