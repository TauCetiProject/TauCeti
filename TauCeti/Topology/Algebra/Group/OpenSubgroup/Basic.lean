/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Topology.Algebra.Group.Quotient.Basic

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
(`IsCompact.finite_image_mk`), since the coset space is discrete.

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
* `MonoidHom.continuous_iff_continuous_domRestrict_of_isOpen`: continuity of a homomorphism
  can be tested on any open subgroup.
* `IsCompact.finite_image_mk`: a compact set meets only finitely many left cosets of an open
  subgroup.
* `QuotientGroup.countable_of_isOpen`, `QuotientAddGroup.countable_of_isOpen`: the discrete
  quotient of a separable group by an open subgroup is countable, and
  `QuotientGroup.countable_of_isOpen_of_lindelofSpace`,
  `QuotientAddGroup.countable_of_isOpen_of_lindelofSpace` the same for a Lindelöf (for instance
  σ-compact) group.
* `Subgroup.isOpen_conjAct_smul_subgroupOf`: for `K` open, `H ∩ aKa⁻¹` is open in `H`.
* `OpenSubgroup.conjInter`, `OpenSubgroup.conjInter_mul_mem`, `OpenSubgroup.conjInterHom`,
  `OpenSubgroup.conjInterMulLeftEquiv`: the open subgroup `U ∩ gUg⁻¹` of an open subgroup `U`,
  its invariance under right multiplication by `U`, its continuous conjugation homomorphism
  `u ↦ g⁻¹ * u * g` into `U`, and the coset equivalence
  `U ⧸ U.conjInter (b * g) ≃ U ⧸ U.conjInter g`.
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
  · intro h
    have hφ : Continuous (TauCeti.QuotientGroup.mapComap f U.toSubgroup) :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr <| by
        rw [TauCeti.QuotientGroup.mapComap_comp_mk]
        exact QuotientGroup.continuous_mk.comp hf
    exact (hφ.comp h).congr fun x ↦ TauCeti.QuotientGroup.mapComap_mk f U.toSubgroup (g x)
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

/-- When left translations on the source and target are continuous, a group homomorphism is
continuous if and only if its restriction to an open subgroup is continuous. -/
theorem MonoidHom.continuous_iff_continuous_domRestrict_of_isOpen {G A : Type*}
    [Group G] [TopologicalSpace G] [ContinuousConstSMul G G]
    [MulOneClass A] [TopologicalSpace A] [ContinuousConstSMul A A]
    (ψ : G →* A) {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    Continuous ψ ↔ Continuous (ψ.domRestrict H) := by
  refine ⟨fun h ↦ h.comp continuous_subtypeVal, fun h ↦ ?_⟩
  have h₁ : ContinuousAt ψ 1 :=
    ((continuousWithinAt_iff_continuousAt_domRestrict ψ H.one_mem).mpr
      (h.continuousAt (x := 1))).continuousAt (hH.mem_nhds H.one_mem)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have htranslate : ContinuousAt (fun y ↦ x⁻¹ * y) x :=
    (continuous_const_smul x⁻¹).continuousAt
  have h₁' : ContinuousAt ψ (x⁻¹ * x) := by simpa using h₁
  have hpull := h₁'.comp htranslate
  simpa [Function.comp_def, smul_eq_mul, ← map_mul, mul_assoc] using
    (continuous_const_smul (ψ x)).continuousAt.comp hpull

/-- A compact set meets only finitely many left cosets of an open subgroup. -/
theorem IsCompact.finite_image_mk {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {K : Set G} (hK : IsCompact K) (W : OpenSubgroup G) :
    (((↑) : G → G ⧸ (W : Subgroup G)) '' K).Finite := by
  have := QuotientGroup.discreteTopology W.isOpen
  exact (hK.image continuous_quotient_mk').finite_of_discrete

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

namespace OpenSubgroup

open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The open subgroup `U ∩ g U g⁻¹` of an open subgroup `U`, consisting of elements `u ∈ U`
with `g⁻¹ * u * g ∈ U`. -/
def conjInter (U : OpenSubgroup G) (g : G) : OpenSubgroup U.toSubgroup :=
  ⟨(ConjAct.toConjAct g • U.toSubgroup).subgroupOf U.toSubgroup,
    U.toSubgroup.isOpen_conjAct_smul_subgroupOf U.isOpen g⟩

/-- An element `u ∈ U` lies in `U.conjInter g` if and only if `g⁻¹ * u * g ∈ U`. -/
@[simp]
theorem mem_conjInter {U : OpenSubgroup G} {g : G} {u : U.toSubgroup} :
    u ∈ U.conjInter g ↔ g⁻¹ * (u : G) * g ∈ U := by
  rw [← mem_toSubgroup, conjInter, Subgroup.mem_subgroupOf]
  simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def]

/-- Right-multiplying the conjugating element by `u ∈ U` leaves `U.conjInter g` unchanged. -/
theorem conjInter_mul_mem (U : OpenSubgroup G) (g : G) {u : G} (hu : u ∈ U) :
    U.conjInter (g * u) = U.conjInter g := by
  ext v
  simp only [mem_conjInter, mul_inv_rev]
  have h : u⁻¹ * g⁻¹ * (v : G) * (g * u) = u⁻¹ * (g⁻¹ * (v : G) * g) * u := by simp only [mul_assoc]
  rw [h, mul_mem_cancel_right hu, mul_mem_cancel_left (inv_mem hu)]

/-- Conjugation by `g⁻¹` as a group homomorphism from `U ∩ g U g⁻¹` into `U`. -/
def conjInterHom (U : OpenSubgroup G) (g : G) : (U.conjInter g).toSubgroup →* U.toSubgroup where
  toFun u := ⟨g⁻¹ * (u : G) * g, mem_conjInter.mp u.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

/-- The ambient value of `U.conjInterHom g u` is `g⁻¹ * u * g`. -/
@[simp]
theorem coe_conjInterHom (U : OpenSubgroup G) (g : G) (u : (U.conjInter g).toSubgroup) :
    (U.conjInterHom g u : G) = g⁻¹ * (u : G) * g :=
  (rfl)

/-- Conjugation by `g⁻¹` on `U ∩ g U g⁻¹` is continuous. -/
@[fun_prop]
theorem continuous_conjInterHom (U : OpenSubgroup G) (g : G) :
    Continuous (U.conjInterHom g) :=
  (((continuous_mul_const g).comp (continuous_const_mul g⁻¹)).comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _

/-- Right multiplication by `b ∈ U` identifies the coset spaces `U ⧸ U.conjInter (b * g)` and
`U ⧸ U.conjInter g`. -/
def conjInterMulLeftEquiv (U : OpenSubgroup G) (b : U.toSubgroup) (g : G) :
    U.toSubgroup ⧸ (U.conjInter (b * g)).toSubgroup ≃
      U.toSubgroup ⧸ (U.conjInter g).toSubgroup where
  toFun := Quotient.map' (fun a ↦ a * b) fun a₁ a₂ hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    simpa [mem_conjInter, mul_assoc] using hab
  invFun := Quotient.map' (fun a ↦ a * b⁻¹) fun a₁ a₂ hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have h : (b * g)⁻¹ * (((a₁ * b⁻¹)⁻¹ * (a₂ * b⁻¹) : U.toSubgroup) : G) * (b * g) =
        g⁻¹ * ((a₁⁻¹ * a₂ : U.toSubgroup) : G) * g := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel_left]
    rw [mem_toSubgroup, mem_conjInter, h]
    exact mem_conjInter.mp hab
  left_inv q := by
    induction q using QuotientGroup.induction_on with | H _ =>
    rw [Quotient.map'_mk'', Quotient.map'_mk'']
    simp
  right_inv q := by
    induction q using QuotientGroup.induction_on with | H _ =>
    rw [Quotient.map'_mk'', Quotient.map'_mk'']
    simp

/-- `OpenSubgroup.conjInterMulLeftEquiv` acts on coset representatives by right multiplication by
`b`. -/
@[simp]
theorem conjInterMulLeftEquiv_mk (U : OpenSubgroup G) (b : U.toSubgroup) (g : G)
    (a : U.toSubgroup) :
    U.conjInterMulLeftEquiv b g (a : U.toSubgroup ⧸ (U.conjInter (b * g)).toSubgroup) =
      ((a * b : U.toSubgroup) : U.toSubgroup ⧸ (U.conjInter g).toSubgroup) := by
  dsimp only [conjInterMulLeftEquiv, Equiv.coe_fn_mk]
  exact Quotient.map'_mk'' _ _ a

/-- The inverse of `OpenSubgroup.conjInterMulLeftEquiv` acts on coset representatives by right
multiplication by `b⁻¹`. -/
@[simp]
theorem conjInterMulLeftEquiv_symm_mk (U : OpenSubgroup G) (b : U.toSubgroup) (g : G)
    (a : U.toSubgroup) :
    (U.conjInterMulLeftEquiv b g).symm (a : U.toSubgroup ⧸ (U.conjInter g).toSubgroup) =
      ((a * b⁻¹ : U.toSubgroup) : U.toSubgroup ⧸ (U.conjInter (b * g)).toSubgroup) := by
  dsimp only [conjInterMulLeftEquiv, Equiv.coe_fn_symm_mk]
  exact Quotient.map'_mk'' _ _ a

end OpenSubgroup
