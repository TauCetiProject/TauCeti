/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous extension from a closed interval

A closed interval `[a, b]` with `a ≤ b` is a retract of the whole space: clamp each point to it
with `Set.projIcc`.

A function continuous on a closed interval `[a, b]` of a linear order with the order
topology agrees on `[a, b]` with a continuous function on the whole space: extend it by its
endpoint values with `Set.IccExtend`. This extension also preserves right continuity within
the interval, without requiring continuity beyond the right endpoint. Likewise a function on a
product continuous on `univ ×ˢ [a, b]` agrees there with a continuous function: clamp the second
coordinate to `[a, b]` with `Set.projIcc`.

## Main results

* `TauCeti.exists_continuous_retraction_Icc`, `TauCeti.exists_continuous_retraction_uIcc`: there is
  a continuous retraction of the whole space onto `[a, b]`, if `a ≤ b`, and onto `[[a, b]]`.
* `ContinuousOn.exists_continuous_eqOn_Icc`: a function continuous on `[a, b]`
  agrees on `[a, b]` with a continuous function.
* `ContinuousOn.exists_continuous_eqOn_univ_prod_Icc`: a function continuous on
  `univ ×ˢ [a, b]` agrees there with a continuous function.
* `ContinuousOn.comp_projIcc`: that extension, written as `f ∘ projIcc a b`, is continuous.
* `TauCeti.continuousWithinAt_IccExtend_Ici`: constant extension preserves right continuity
  within the interval and is right-continuous outside `[a, b)` without further assumptions.
* `TauCeti.tendsto_comp_min_atTop`, `TauCeti.tendsto_comp_max_atBot` and
  `Filter.Tendsto.comp_max_atTop`: the limits at `±∞` of the clamped functions
  `s ↦ f (min s t)` and `s ↦ f (max s t)`.
* `TauCeti.tendsto_IccExtend_atBot` and `TauCeti.tendsto_IccExtend_atTop`: the limits at `±∞` of
  `Set.IccExtend`.
* `TauCeti.tendsto_IccExtend_domRestrict_atBot` and
  `TauCeti.tendsto_IccExtend_domRestrict_atTop`: the limits at `±∞` of `Set.IccExtend` of a
  restriction `(Icc a b).domRestrict f`.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderClosedTopology X]

/-- If `a ≤ b`, there is a continuous retraction of the whole space onto the closed interval
`[a, b]`. -/
theorem exists_continuous_retraction_Icc {a b : X} (hab : a ≤ b) :
    ∃ r : X → X, Continuous r ∧ (∀ x, r x ∈ Icc a b) ∧ ∀ ⦃x⦄, x ∈ Icc a b → r x = x :=
  ⟨fun x ↦ projIcc a b hab x, by simp only [coe_projIcc]; fun_prop,
    fun x ↦ (projIcc a b hab x).property, fun _ hx ↦ by simp only [projIcc_of_mem hab hx]⟩

/-- There is a continuous retraction of the whole space onto the closed interval between `a` and
`b`, in either order. -/
theorem exists_continuous_retraction_uIcc (a b : X) :
    ∃ r : X → X, Continuous r ∧ (∀ x, r x ∈ uIcc a b) ∧ ∀ ⦃x⦄, x ∈ uIcc a b → r x = x := by
  rw [← Icc_min_max]
  exact exists_continuous_retraction_Icc min_le_max

end TauCeti

variable {α β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [TopologicalSpace β] {a b : α} {f : α → β}

/-- A function continuous on a closed interval `[a, b]` agrees there with a continuous
function, namely its extension `Set.IccExtend` by the endpoint values (a constant when the
interval is empty). -/
theorem ContinuousOn.exists_continuous_eqOn_Icc (hf : ContinuousOn f (Icc a b)) :
    ∃ g : α → β, Continuous g ∧ EqOn g f (Icc a b) := by
  by_cases hab : a ≤ b
  · exact ⟨IccExtend hab ((Icc a b).domRestrict f), hf.domRestrict.Icc_extend',
      fun _ hx ↦ IccExtend_of_mem _ _ hx⟩
  · exact ⟨fun _ ↦ f a, continuous_const, by simp [Icc_eq_empty hab]⟩

/-- A function on a product continuous on `univ ×ˢ [a, b]` agrees there with a continuous
function, obtained by clamping the second coordinate to `[a, b]` with `Set.projIcc`. -/
theorem ContinuousOn.exists_continuous_eqOn_univ_prod_Icc {γ : Type*} [TopologicalSpace γ]
    {f : γ × α → β} (hab : a ≤ b) (hf : ContinuousOn f (univ ×ˢ Icc a b)) :
    ∃ g : γ × α → β, Continuous g ∧ EqOn g f (univ ×ˢ Icc a b) :=
  ⟨fun p ↦ f (p.1, projIcc a b hab p.2),
    hf.comp_continuous (continuous_fst.prodMk (continuous_subtypeVal.comp
      (continuous_projIcc.comp continuous_snd))) fun _ ↦ ⟨mem_univ _, Subtype.coe_prop _⟩,
    fun _ hp ↦ by simp [projIcc_of_mem _ hp.2]⟩

/-- A function continuous on a closed interval `[a, b]` with `a ≤ b`, composed with the
projection `projIcc a b` onto it, is continuous on the whole space. -/
theorem ContinuousOn.comp_projIcc (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) :
    Continuous fun x => f (projIcc a b hab x) :=
  hf.comp_continuous continuous_projIcc.subtypeVal fun x => (projIcc a b hab x).property

/-- Constant extension is right-continuous wherever the original function is right-continuous
within the interval. Outside `[a,b)` no continuity assumption is needed. -/
theorem TauCeti.continuousWithinAt_IccExtend_Ici (hab : a ≤ b) {x : α}
    (hfr : x ∈ Ico a b → ContinuousWithinAt f (Icc x b) x) :
    ContinuousWithinAt (IccExtend hab (f ∘ Subtype.val)) (Ici x) x := by
  by_cases hxb : b ≤ x
  · have heq : EqOn (IccExtend hab (f ∘ Subtype.val)) (fun _ ↦ f b) (Ici x) := by
      intro y hy
      simp [IccExtend_of_right_le hab _ (hxb.trans hy)]
    exact continuousWithinAt_const.congr_of_mem heq (self_mem_Ici)
  · have hxb : x < b := lt_of_not_ge hxb
    by_cases hxa : x < a
    · have heq : IccExtend hab (f ∘ Subtype.val) =ᶠ[𝓝 x] fun _ ↦ f a := by
        filter_upwards [Iio_mem_nhds hxa] with y hy
        simp [IccExtend_of_le_left hab _ hy.le]
      exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt
    · have hax : a ≤ x := le_of_not_gt hxa
      have hproj : (projIcc a b hab x : α) = x := by
        simp [projIcc_of_mem hab ⟨hax, hxb.le⟩]
      have hc : Continuous (fun y : α ↦ (projIcc a b hab y : α)) :=
        continuous_subtypeVal.comp continuous_projIcc
      exact (hfr ⟨hax, hxb⟩).comp_of_eq hc.continuousAt.continuousWithinAt
        (fun y hy ↦ ⟨by simpa only [coe_projIcc] using
          (le_max_of_le_right (le_min hxb.le hy) : x ≤ max a (min b y)),
          (projIcc a b hab y).property.2⟩) hproj

/-- A function stopped at time `t`, `s ↦ g (min s t)`, has the same limit at `-∞` as `g`. -/
theorem Filter.Tendsto.comp_min_atBot {ι X : Type*} [LinearOrder ι] {g : ι → X} {l : Filter X}
    (h : Tendsto g atBot l) (t : ι) : Tendsto (fun s ↦ g (min s t)) atBot l :=
  h.congr' ((eventually_le_atBot t).mono fun s hs ↦ by simp only [min_eq_left hs])

/-- A function started at time `t`, `s ↦ g (max s t)`, has the same limit at `∞` as `g`. -/
theorem Filter.Tendsto.comp_max_atTop {ι X : Type*} [LinearOrder ι] {g : ι → X} {l : Filter X}
    (h : Tendsto g atTop l) (t : ι) : Tendsto (fun s ↦ g (max s t)) atTop l :=
  h.congr' ((eventually_ge_atTop t).mono fun s hs ↦ by simp only [max_eq_left hs])

/-- A function stopped at time `t`, `s ↦ g (min s t)`, is eventually `g t` at `∞`. -/
theorem TauCeti.tendsto_comp_min_atTop {ι X : Type*} [LinearOrder ι] [TopologicalSpace X]
    {g : ι → X} (t : ι) : Tendsto (fun s ↦ g (min s t)) atTop (𝓝 (g t)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun s hs ↦ by simp only [min_eq_right hs])

/-- A function started at time `t`, `s ↦ g (max s t)`, is `g t` near `-∞`. -/
theorem TauCeti.tendsto_comp_max_atBot {ι X : Type*} [LinearOrder ι] [TopologicalSpace X]
    {g : ι → X} (t : ι) : Tendsto (fun s ↦ g (max s t)) atBot (𝓝 (g t)) :=
  tendsto_const_nhds.congr' ((eventually_le_atBot t).mono fun s hs ↦ by simp only [max_eq_right hs])

/-- `Set.IccExtend` is eventually constant at `-∞`, equal to its value at the left endpoint. -/
theorem TauCeti.tendsto_IccExtend_atBot {ι X : Type*} [LinearOrder ι] [TopologicalSpace X]
    {a b : ι} (hab : a ≤ b) (g : Icc a b → X) :
    Tendsto (IccExtend hab g) atBot (𝓝 (g ⟨a, left_mem_Icc.2 hab⟩)) :=
  tendsto_const_nhds.congr' ((eventually_le_atBot a).mono fun _ hs ↦
    (IccExtend_of_le_left hab g hs).symm)

/-- `Set.IccExtend` is eventually constant at `+∞`, equal to its value at the right endpoint. -/
theorem TauCeti.tendsto_IccExtend_atTop {ι X : Type*} [LinearOrder ι] [TopologicalSpace X]
    {a b : ι} (hab : a ≤ b) (g : Icc a b → X) :
    Tendsto (IccExtend hab g) atTop (𝓝 (g ⟨b, right_mem_Icc.2 hab⟩)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop b).mono fun _ hs ↦
    (IccExtend_of_right_le hab g hs).symm)

/-- `Set.IccExtend` of `(Icc a b).domRestrict f` tends to `f a` at `-∞`. -/
theorem TauCeti.tendsto_IccExtend_domRestrict_atBot {ι X : Type*} [LinearOrder ι]
    [TopologicalSpace X] {a b : ι} (hab : a ≤ b) (f : ι → X) :
    Tendsto (IccExtend hab ((Icc a b).domRestrict f)) atBot (𝓝 (f a)) := by
  simpa only [Set.domRestrict_apply] using
    TauCeti.tendsto_IccExtend_atBot hab ((Icc a b).domRestrict f)

/-- `Set.IccExtend` of `(Icc a b).domRestrict f` tends to `f b` at `+∞`. -/
theorem TauCeti.tendsto_IccExtend_domRestrict_atTop {ι X : Type*} [LinearOrder ι]
    [TopologicalSpace X] {a b : ι} (hab : a ≤ b) (f : ι → X) :
    Tendsto (IccExtend hab ((Icc a b).domRestrict f)) atTop (𝓝 (f b)) := by
  simpa only [Set.domRestrict_apply] using
    TauCeti.tendsto_IccExtend_atTop hab ((Icc a b).domRestrict f)
