/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.InnerProductSpace.PoincareMiranda
import TauCeti.Topology.ConnectedComponents

/-!
# Connected level crossings of a topological quadrilateral

If a continuous function takes values below a level on one face of a closed square
and above that level on the opposite face, some connected component of the level
meets both of the remaining faces. The conclusion transports to any topological
quadrilateral, with no smoothness assumption on the function or the faces.
-/

public section

open Function Metric Set Topology
open scoped InnerProductSpace

namespace TauCeti

private theorem exists_isClopen_between_of_connectedComponent_subset
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {A B : Set X}
    (hA : IsCompact A) (hB : IsClosed B) (h : ∀ x ∈ A, connectedComponent x ⊆ Bᶜ) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ U ⊆ Bᶜ := by
  choose U hU hU₀ hUB using fun x : A ↦
    exists_isClopen_between_connectedComponent x.val hB.isOpen_compl (h x x.property)
  have hcov : A ⊆ ⋃ x : A, U x :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hU₀ ⟨x, hx⟩ mem_connectedComponent⟩
  obtain ⟨J, hJ⟩ := hA.elim_finite_subcover U (fun x ↦ (hU x).2) hcov
  exact ⟨⋃ x ∈ J, U x, isClopen_biUnion_finset (fun x _ ↦ hU x), hJ,
    iUnion₂_subset fun x _ ↦ hUB x⟩

local notation "Q" => Set.prod (closedBall (0 : ℝ) 1) (closedBall (0 : ℝ) 1)

/-- A level of a continuous height function on a closed square has a connected component
meeting the two vertical faces if the level is strictly between the heights on the bottom
and top faces. -/
theorem exists_connectedComponentIn_level_inter_vertical_faces (f : C(Q, ℝ)) {c : ℝ}
    (hbottom : ∀ z : Q, z.val.2 = -1 → f z < c)
    (htop : ∀ z : Q, z.val.2 = 1 → c < f z) :
    ∃ z : Q, f z = c ∧
      (∃ x ∈ connectedComponentIn (f ⁻¹' {c}) z, x.val.1 = -1) ∧
      (∃ y ∈ connectedComponentIn (f ⁻¹' {c}) z, y.val.1 = 1) := by
  have : CompactSpace Q := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let Z : Set Q := f ⁻¹' {c}
  have hZ : IsClosed Z := isClosed_singleton.preimage f.continuous
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ.isCompact
  let L : Set Q := {z | z.val.1 = -1}
  let R : Set Q := {z | z.val.1 = 1}
  have hL : IsClosed L := isClosed_eq (continuous_fst.comp continuous_subtypeVal) continuous_const
  have hR : IsClosed R := isClosed_eq (continuous_fst.comp continuous_subtypeVal) continuous_const
  let A : Set Z := Subtype.val ⁻¹' L
  let B : Set Z := Subtype.val ⁻¹' R
  by_contra hCross
  have hcomponent (z : Z) (hz : z ∈ A) : connectedComponent z ⊆ Bᶜ := by
    intro y hy hyB
    apply hCross
    refine ⟨z.val, z.property, ⟨z.val, mem_connectedComponentIn z.property, hz⟩, y.val, ?_, hyB⟩
    rw [connectedComponentIn_eq_image z.property]
    exact ⟨y, hy, rfl⟩
  obtain ⟨U, hU, hAU, hUB⟩ := exists_isClopen_between_of_connectedComponent_subset
    (hL.preimage continuous_subtypeVal).isCompact (hR.preimage continuous_subtypeVal) hcomponent
  let S : Set Q := Subtype.val '' U ∪ L
  let T : Set Q := Subtype.val '' Uᶜ ∪ R
  have hS : IsClosed S := ((hU.1.isCompact.image continuous_subtypeVal).isClosed).union hL
  have hT : IsClosed T :=
    ((hU.2.isClosed_compl.isCompact.image continuous_subtypeVal).isClosed).union hR
  have hdis : Disjoint S T := by
    rw [Set.disjoint_left]
    intro z hz h'z
    rcases hz with ⟨x, hx, rfl⟩ | hz
    · rcases h'z with ⟨y, hy, heq⟩ | hxR
      · exact hy (Subtype.val_injective heq ▸ hx)
      · exact hUB hx hxR
    · rcases h'z with ⟨y, hy, rfl⟩ | h'z
      · exact hy (hAU hz)
      · have hz' : z.val.1 = -1 := hz
        have h'z' : z.val.1 = 1 := h'z
        linarith
  obtain ⟨g, hgS, hgT, -⟩ := exists_continuous_zero_one_of_isClosed hS hT hdis
  let Ψ (z : Q) : ℝ × ℝ := (2 * g z - 1, f z - c)
  have hΨ : Continuous Ψ :=
    ((continuous_const.mul g.continuous).sub continuous_const).prodMk
      (f.continuous.sub continuous_const)
  let Φ := Function.extend ((↑) : Q → ℝ × ℝ) Ψ 0
  have hΦ (z : Q) : Φ z.val = Ψ z := Subtype.val_injective.extend_apply _ _ _
  have hcont : ContinuousOn Φ Q := continuousOn_iff_continuous_domRestrict.mpr
    (hΨ.congr fun z ↦ (hΦ z).symm)
  have hface {x : ℝ} (hx : x ∈ sphere (0 : ℝ) 1) : x = -1 ∨ x = 1 := by
    have h := mem_sphere_zero_iff_norm.mp hx
    rw [Real.norm_eq_abs] at h
    rcases lt_or_ge x 0 with hx | hx
    · exact Or.inl (by rw [abs_of_neg hx] at h; linarith)
    · exact Or.inr (by rwa [abs_of_nonneg hx] at h)
  have hVertical (x : ℝ) (hx : x ∈ sphere (0 : ℝ) 1) (y : ℝ)
      (hy : y ∈ closedBall (0 : ℝ) 1) : 0 ≤ ⟪(Φ (x, y)).1, x⟫_ℝ := by
    let z : Q := ⟨(x, y), sphere_subset_closedBall hx, hy⟩
    change 0 ≤ ⟪(Φ z.val).1, x⟫_ℝ
    rw [hΦ z, Real.inner_apply]
    rcases hface hx with hx' | hx'
    · have hgz : g z = 0 := hgS (Or.inr hx')
      change 0 ≤ (2 * g z - 1) * x
      rw [hgz, hx']
      norm_num
    · have hgz : g z = 1 := hgT (Or.inr hx')
      change 0 ≤ (2 * g z - 1) * x
      rw [hgz, hx']
      norm_num
  have hHorizontal (x : ℝ) (hx : x ∈ closedBall (0 : ℝ) 1) (y : ℝ)
      (hy : y ∈ sphere (0 : ℝ) 1) : 0 ≤ ⟪(Φ (x, y)).2, y⟫_ℝ := by
    let z : Q := ⟨(x, y), hx, sphere_subset_closedBall hy⟩
    change 0 ≤ ⟪(Φ z.val).2, y⟫_ℝ
    rw [hΦ z, Real.inner_apply]
    rcases hface hy with hy' | hy'
    · have hz := hbottom z hy'
      change 0 ≤ (f z - c) * y
      rw [hy']
      linarith
    · have hz := htop z hy'
      change 0 ≤ (f z - c) * y
      rw [hy']
      linarith
  obtain ⟨z, hzQ, hz⟩ := exists_mem_closedBall_prod_eq_zero_of_inner_nonneg
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hcont hVertical hHorizontal
  let z' : Q := ⟨z, hzQ⟩
  have he := (hΦ z').symm.trans hz
  have hzc : f z' = c := sub_eq_zero.mp (congrArg Prod.snd he)
  let x : Z := ⟨z', hzc⟩
  have hfirst : 2 * g z' - 1 = 0 := congrArg Prod.fst he
  by_cases hx : x ∈ U
  · have hgz : g z' = 0 := hgS (Or.inl ⟨x, hx, rfl⟩)
    linarith
  · have hgz : g z' = 1 := hgT (Or.inl ⟨x, hx, rfl⟩)
    linarith

/-- In a subset homeomorphic to a closed square, a level of a continuous function which is
strictly between the values on the bottom and top faces has a compact connected component
meeting both vertical faces of the actual subset. -/
theorem exists_connectedComponentIn_level_inter_opposite_faces
    {X : Type*} [TopologicalSpace X] [T2Space X] {D : Set X} (e : Q ≃ₜ D)
    {f : X → ℝ} (hf : ContinuousOn f D) {c : ℝ}
    (hbottom : ∀ z : Q, z.val.2 = -1 → f (e z) < c)
    (htop : ∀ z : Q, z.val.2 = 1 → c < f (e z)) :
    ∃ x ∈ D ∩ f ⁻¹' {c},
      IsCompact (connectedComponentIn (D ∩ f ⁻¹' {c}) x) ∧
      IsConnected (connectedComponentIn (D ∩ f ⁻¹' {c}) x) ∧
      (∃ z : Q, z.val.1 = -1 ∧ (e z : X) ∈ connectedComponentIn (D ∩ f ⁻¹' {c}) x) ∧
      (∃ z : Q, z.val.1 = 1 ∧ (e z : X) ∈ connectedComponentIn (D ∩ f ⁻¹' {c}) x) := by
  let p : Q → X := fun z ↦ e z
  have hp : IsInducing p := IsInducing.subtypeVal.comp e.isInducing
  let g : C(Q, ℝ) := ⟨f ∘ p, (continuousOn_iff_continuous_domRestrict.mp hf).comp e.continuous⟩
  obtain ⟨z, hz, ⟨x, hx, hxL⟩, y, hy, hyR⟩ :=
    exists_connectedComponentIn_level_inter_vertical_faces g hbottom htop
  let S := D ∩ f ⁻¹' {c}
  have hSz : p z ∈ S := ⟨(e z).property, hz⟩
  have hpre : p ⁻¹' S = g ⁻¹' {c} := by
    ext y
    exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨(e y).property, hy⟩⟩
  have hRange : S ⊆ range p := by
    intro x hx
    obtain ⟨y, hy⟩ := e.surjective ⟨x, hx.1⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  have hC := hp.image_connectedComponentIn_preimage
    ((connectedComponentIn_subset S (p z)).trans hRange)
  rw [hpre] at hC
  have : CompactSpace Q := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hJ : IsClosed (g ⁻¹' {c}) := isClosed_singleton.preimage g.continuous
  refine ⟨p z, hSz, ?_, isConnected_connectedComponentIn_iff.mpr hSz, ⟨x, hxL, ?_⟩, y, hyR, ?_⟩
  · rw [← hC]
    exact (hJ.connectedComponentIn.isCompact).image hp.continuous
  · rw [← hC]
    exact mem_image_of_mem p hx
  · rw [← hC]
    exact mem_image_of_mem p hy

end TauCeti
