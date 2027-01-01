/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Bundle
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.FiniteCoordinates
public import TauCeti.Topology.IsLocalHomeomorph.Basic
import Mathlib.Topology.PartitionOfUnity

/-!
# The Milnor classifier of a quotient covering over a compact Hausdorff space

Choose finitely many evenly covered open sets and a subordinate partition of unity.
The label of a point in a chart is the unique group element sending that point into
the chosen sheet. This convention turns a left action on a cover into Milnor's right
action by the inverse, just as in `TauCeti.weakToMilnorTotalSpace_smul`.
-/

@[expose] public section

noncomputable section

open Filter MulOpposite Set TauCeti Topology

namespace TauCeti.MilnorTotalSpace

variable {G : Type*} [Group G]

/-- Milnor's right action read as a left action using inversion. -/
scoped instance milnorLeftAction : MulAction G (MilnorTotalSpace G) :=
  MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom

/-- Left action in terms of the standard right action. -/
theorem milnorLeftAction_apply (g : G) (z : MilnorTotalSpace G) : g • z = op g⁻¹ • z := rfl

end TauCeti.MilnorTotalSpace

open TauCeti.MilnorTotalSpace

namespace TauCeti

/-- For a discrete group the Milnor projection is a quotient covering. Fixing one
positive label singles out an open sheet that is disjoint from all nontrivial translates. -/
theorem isQuotientCoveringMap_milnorClassifyingSpaceProj
    (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsQuotientCoveringMap (milnorClassifyingSpaceProj G) G where
  __ := isQuotientMap_milnorClassifyingSpaceProj G
  continuous_const_smul g := continuous_const_smul (op g⁻¹)
  apply_eq_iff_mem_orbit := by
    intro a b
    rw [milnorClassifyingSpaceProj_eq_iff]
    refine ⟨?_, fun ⟨g, hg⟩ ↦ ⟨op g⁻¹, hg⟩⟩
    rintro ⟨g, hg⟩
    obtain ⟨a, rfl⟩ := (MulEquiv.inv' G).surjective g
    exact ⟨a, hg⟩
  disjoint p := by
    obtain ⟨i, hi⟩ := MilnorTotalSpace.exists_weight_pos p
    have hc : p ∈ MilnorTotalSpace.coordSet G i := MilnorTotalSpace.mem_coordSet_iff.2 hi
    let ℓ := MilnorTotalSpace.label (G := G) i
    have hℓ : ContinuousAt ℓ p :=
      (MilnorTotalSpace.continuousOn_label i).continuousAt
        ((MilnorTotalSpace.isOpen_coordSet i).mem_nhds hc)
    refine ⟨MilnorTotalSpace.coordSet G i ∩ ℓ ⁻¹' {ℓ p},
      inter_mem ((MilnorTotalSpace.isOpen_coordSet i).mem_nhds hc)
        (hℓ.preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl)), ?_⟩
    rintro g ⟨_, ⟨z, ⟨hz, hz'⟩, rfl⟩, _, hg⟩
    have he : MilnorTotalSpace.label i (op g⁻¹ • z) = MilnorTotalSpace.label i z :=
      Eq.trans (show ℓ (g • z) = ℓ p from hg) (show ℓ z = ℓ p from hz').symm
    rw [MilnorTotalSpace.label_op_smul _ hz, mul_eq_left, inv_eq_one] at he
    exact he

end TauCeti

namespace IsQuotientCoveringMap

variable {G : Type*} [Group G]
variable {E X : Type*} [TopologicalSpace E] [MulAction G E] [TopologicalSpace X]
  {p : E → X}

/-- A local label on the inverse image of a neighbourhood. Multiplying by the label
places a point in the distinguished sheet. -/
private theorem exists_local_label [TopologicalSpace G] (hp : IsQuotientCoveringMap p G)
    (x : X) : ∃ (V : Set X) (ℓ : E → G), IsOpen V ∧ x ∈ V ∧ ContinuousOn ℓ (p ⁻¹' V) ∧
      ∀ (g : G) (e : E), p e ∈ V → ℓ (g • e) = ℓ e * g⁻¹ := by
  classical
  have := hp.toContinuousConstSMul
  obtain ⟨e₀, rfl⟩ := hp.surjective x
  obtain ⟨U, hU, hdis⟩ := hp.disjoint e₀
  let V := p '' interior U
  have hs (e : E) (he : p e ∈ V) : ∃ g : G, g • e ∈ interior U := by
    obtain ⟨e', he', heq⟩ := he
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 heq
    exact ⟨g, he'⟩
  let ℓ : E → G := fun e ↦ if he : p e ∈ V then (hs e he).choose else 1
  have hℓ (e : E) (he : p e ∈ V) : ℓ e • e ∈ interior U := by
    rw [show ℓ e = (hs e he).choose by simp [ℓ, he]]
    exact (hs e he).choose_spec
  have hu (e : E) (g : G) (hg : g • e ∈ interior U) : ℓ e = g := by
    have he : p e ∈ V := ⟨g • e, hg, hp.map_smul g⟩
    exact mul_inv_eq_one.mp (hdis (ℓ e * g⁻¹)
      ⟨_, ⟨_, interior_subset hg, by simp [mul_smul]⟩, interior_subset (hℓ e he)⟩)
  refine ⟨V, ℓ, hp.isOpenQuotientMap.isOpenMap _ isOpen_interior,
    ⟨e₀, mem_interior_iff_mem_nhds.mpr hU, rfl⟩, ?_, ?_⟩
  · intro e he
    apply ContinuousAt.continuousWithinAt
    refine (continuousAt_const (y := ℓ e)).congr_of_eventuallyEq ?_
    exact mem_of_superset ((continuous_const_smul (ℓ e)).continuousAt
      (isOpen_interior.mem_nhds (hℓ e he))) fun u hu' ↦ hu u _ hu'
  · intro g e he
    apply hu
    rw [mul_smul, inv_smul_smul]
    exact hℓ e he

variable [TopologicalSpace G] [CompactSpace X] [T2Space X]

/-- Every quotient covering over a compact Hausdorff space admits a continuous
equivariant map of total spaces to Milnor's model. -/
theorem exists_milnorLift (hp : IsQuotientCoveringMap p G) :
    ∃ F : C(E, MilnorTotalSpace G), ∀ (g : G) (e : E), F (g • e) = g • F e := by
  classical
  choose V ℓ ho hx hc heq using exists_local_label hp
  have hcov : univ ⊆ ⋃ x, V x := fun x _ ↦ mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V ho hcov
  let c : Fin s.card → X := fun j ↦ s.equivFin.symm j
  have hfin : univ ⊆ ⋃ j, V (c j) := by
    intro x h
    obtain ⟨y, hy, hx'⟩ := mem_iUnion₂.1 (hs h)
    exact mem_iUnion.2 ⟨s.equivFin ⟨y, hy⟩, by simpa [c] using hx'⟩
  obtain ⟨w, hw, hsum, hnn, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun j ↦ ho (c j)) isCompact_univ hfin
  let u : Fin s.card → C(E, ℝ) := fun j ↦ (w j).comp ⟨p, hp.continuous⟩
  have hu (j : Fin s.card) (e : E) : 0 ≤ u j e := (hnn j (p e)).1
  have h1 (e : E) : ∑ j, u j e = 1 := by
    simpa [u] using hsum (mem_univ (p e))
  have hmem (j : Fin s.card) (e : E) (he : 0 < u j e) : p e ∈ V (c j) :=
    hw j (subset_tsupport (w j) he.ne')
  have hl (j : Fin s.card) : ContinuousOn (ℓ (c j)) {e | 0 < u j e} :=
    (hc (c j)).mono fun e he ↦ hmem j e he
  let F := MilnorTotalSpace.ofFinCoord u (fun j ↦ ℓ (c j)) hu h1 hl
  refine ⟨F, fun g e ↦ ?_⟩
  let : SMul Gᵐᵒᵖ E := ⟨fun h z ↦ h.unop⁻¹ • z⟩
  have hwG (j : Fin s.card) (a : G) (e : E) : u j (op a • e) = u j e :=
    congrArg (w j) (hp.map_smul a⁻¹)
  have hlG (j : Fin s.card) (a : G) (e : E) (he : 0 < u j e) :
      ℓ (c j) (op a • e) = ℓ (c j) e * a := by
    change ℓ (c j) (a⁻¹ • e) = ℓ (c j) e * a
    simpa only [inv_inv] using heq (c j) a⁻¹ e (hmem j e he)
  have h := MilnorTotalSpace.ofFinCoord_op_smul u (fun j ↦ ℓ (c j)) hu h1 hl hwG hlG g⁻¹ e
  change F (g⁻¹⁻¹ • e) = g • F e at h
  rwa [inv_inv] at h

omit [CompactSpace X] [T2Space X] in
/-- An equivariant map to the Milnor space descends to a map of bases. -/
theorem exists_milnorBaseMap (hp : IsQuotientCoveringMap p G)
    (F : C(E, MilnorTotalSpace G)) (hF : ∀ (g : G) (e : E), F (g • e) = g • F e) :
    ∃ f : C(X, MilnorClassifyingSpace G), ∀ e, f (p e) = milnorClassifyingSpaceProj G (F e) := by
  let π : C(E, X) := ⟨p, hp.continuous⟩
  have hπ : IsQuotientMap π := hp.toIsQuotientMap
  let J : C(E, MilnorClassifyingSpace G) :=
    ⟨milnorClassifyingSpaceProj G ∘ F, (continuous_milnorClassifyingSpaceProj G).comp F.continuous⟩
  have hJ : Function.FactorsThrough J π := by
    intro e e' he
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp he
    change milnorClassifyingSpaceProj G (F (g • e')) = milnorClassifyingSpaceProj G (F e')
    rw [hF, milnorLeftAction_apply, milnorClassifyingSpaceProj_smul]
  exact ⟨hπ.lift J hJ, fun e ↦ DFunLike.congr_fun (hπ.lift_comp J hJ) e⟩

/-- Over a compact Hausdorff base, a quotient covering for a discrete group is an
equivariant pullback of Milnor's universal bundle. The first projection of the
comparison gives the equivariant map to the join, and the second is the given
projection. The total space and the group need not be compact. -/
theorem exists_milnorPullback [DiscreteTopology G] (hp : IsQuotientCoveringMap p G) :
    ∃ (f : C(X, MilnorClassifyingSpace G))
      (e : E ≃ₜ Function.Pullback (milnorClassifyingSpaceProj G) f),
      (∀ y, (e y).snd = p y) ∧ (∀ (g : G) y, (e (g • y)).fst = op g⁻¹ • (e y).fst) := by
  obtain ⟨F, hF⟩ := hp.exists_milnorLift
  obtain ⟨f, hf⟩ := hp.exists_milnorBaseMap F hF
  let β := milnorClassifyingSpaceProj G
  have hβ : IsQuotientCoveringMap β G := isQuotientCoveringMap_milnorClassifyingSpaceProj G
  let t : E → Function.Pullback β f := fun y ↦ ⟨(F y, p y), (hf y).symm⟩
  have ht : Continuous t := (F.continuous.prodMk hp.continuous).subtype_mk _
  have hloc : IsLocalHomeomorph t := hp.isLocalHomeomorph.of_comp
    (f := t) (g := Function.Pullback.snd) (hβ.isLocalHomeomorph.pullback_snd f.continuous) ht
  have hbij : Function.Bijective t := by
    have := hβ.isCancelSMul
    constructor
    · intro y z h
      have hpz : p y = p z := congrArg Function.Pullback.snd h
      have hFz : F y = F z := congrArg Function.Pullback.fst h
      obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hpz
      rw [hF] at hFz
      have hg : g = 1 := IsCancelSMul.right_cancel _ _ _ (hFz.trans (one_smul _ _).symm)
      simp [hg]
    · rintro ⟨⟨z, x⟩, h⟩
      obtain ⟨y, rfl⟩ := hp.surjective x
      obtain ⟨g, hg⟩ := hβ.apply_eq_iff_mem_orbit.mp (h.trans (hf y))
      exact ⟨g • y, Subtype.ext (Prod.ext ((hF g y).trans hg) (hp.map_smul g))⟩
  exact ⟨f, hloc.toHomeomorphOfBijective hbij, fun _ ↦ rfl, hF⟩

end IsQuotientCoveringMap

end
