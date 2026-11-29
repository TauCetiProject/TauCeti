/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousOn
public import TauCeti.CategoryTheory.Category.QuiverTotal

/-!
# Continuity of composition of total arrows

Let `C` be a category whose total arrows `Quiver.Total C` carry a topology, as for a topological
groupoid, and suppose composition `Quiver.Total.comp` is continuous on the subspace of composable
pairs. If two continuous local sections of the source compose at a point to an arrow in an open
set, then they compose into that open set at every nearby point
(`TauCeti.eventually_comp_mem`). More generally, without a topology on objects, two arrow families
continuous at a point whose endpoints match on a neighbourhood compose locally into a family
continuous at that point (`TauCeti.exists_continuousAt_comp`). This is how local bisections of an
étale groupoid are seen to compose like the arrows they pass through.
-/

public section

open Set Topology CategoryTheory

namespace TauCeti

section

variable {C : Type*} [Category C] [TopologicalSpace (Quiver.Total C)]

/-- Given two arrow families continuous at `x₀` whose endpoints match on a neighbourhood of `x₀`,
there is an arrow family continuous at `x₀` agreeing with their composite near `x₀`. -/
theorem exists_continuousAt_comp
    (hc : Continuous fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property)
    {X : Type*} [TopologicalSpace X] {α β : X → Quiver.Total C} {x₀ : X}
    (hα : ContinuousAt α x₀) (hβ : ContinuousAt β x₀)
    (heq : ∀ᶠ x in 𝓝 x₀, (α x).right = (β x).left) :
    ∃ γ : X → Quiver.Total C, ContinuousAt γ x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ h : (α x).right = (β x).left, γ x = (α x).comp (β x) h := by
  obtain ⟨U, hUsub, hUo, hx₀U⟩ := mem_nhds_iff.mp heq
  let pair : U → {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} :=
    fun z ↦ ⟨(α z, β z), hUsub z.property⟩
  let compU : U → Quiver.Total C :=
    fun z ↦ (pair z).val.1.comp (pair z).val.2 (pair z).property
  let γ : X → Quiver.Total C := Function.extend Subtype.val compU fun _ ↦ α x₀
  have hpair : ContinuousAt pair ⟨x₀, hx₀U⟩ := by
    rw [ContinuousAt, tendsto_subtype_rng]
    exact (hα.comp continuous_subtypeVal.continuousAt).prodMk
      (hβ.comp continuous_subtypeVal.continuousAt)
  have hγ_sub : ContinuousAt (γ ∘ (Subtype.val : U → X)) ⟨x₀, hx₀U⟩ := by
    rw [Function.extend_comp Subtype.val_injective]
    exact hc.continuousAt.comp hpair
  refine ⟨γ, hUo.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hγ_sub,
    Filter.eventually_of_mem (hUo.mem_nhds hx₀U) fun x hx _ ↦ ?_⟩
  exact congrFun (Function.extend_comp Subtype.val_injective compU fun _ ↦ α x₀) ⟨x, hx⟩

end

variable {C : Type*} [Category C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

/-- If composition of total arrows is continuous and two local sections `σ` and `τ` of the source
compose at `x` to an arrow in an open set `O`, then they compose into `O` at every source near
`x`. Here `σ y` is followed by `τ` at its target. -/
theorem eventually_comp_mem
    (hc : Continuous fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property)
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C))
    {σ τ : C → Quiver.Total C} {S T : Set C} (hσ : ContinuousOn σ S) (hτ : ContinuousOn τ T)
    (hS : IsOpen S) (hT : IsOpen T) (hτl : ∀ z ∈ T, (τ z).left = z) {x : C} (hxS : x ∈ S)
    (hxT : (σ x).right ∈ T) {O : Set (Quiver.Total C)} (hO : IsOpen O)
    (hOx : ∀ h, (σ x).comp (τ (σ x).right) h ∈ O) :
    ∀ᶠ y in 𝓝 x, ∀ h : (σ y).right = (τ (σ y).right).left, (σ y).comp (τ (σ y).right) h ∈ O := by
  have hσr : ContinuousOn (fun y ↦ (σ y).right) S := ht.comp_continuousOn hσ
  set D := S ∩ (fun y ↦ (σ y).right) ⁻¹' T
  have hD : IsOpen D := hσr.isOpen_inter_preimage hS hT
  -- On `D` both sections are defined, and their composite is continuous.
  let Φ : D → Quiver.Total C := fun y ↦ (σ y).comp (τ (σ y).right) (hτl _ y.property.2).symm
  have hΦ : Continuous Φ := hc.comp <| Continuous.subtype_mk
    ((hσ.comp_continuous continuous_subtypeVal fun y ↦ y.property.1).prodMk
      (hτ.comp_continuous (hσr.comp_continuous continuous_subtypeVal fun y ↦ y.property.1)
        fun y ↦ y.property.2)) fun y ↦ (hτl _ y.property.2).symm
  rw [← hD.isOpenMap_subtypeVal.map_nhds_eq continuous_subtypeVal.continuousAt
    (x := ⟨x, hxS, hxT⟩)]
  exact Filter.eventually_map.2
    ((hΦ.continuousAt.eventually_mem (hO.mem_nhds (hOx _))).mono fun y hy _ ↦ hy)

end TauCeti
