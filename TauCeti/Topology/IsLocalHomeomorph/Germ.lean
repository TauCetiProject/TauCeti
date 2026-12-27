/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.IsLocalHomeomorph.Basic
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Chart representatives and germs of local homeomorphisms

A local inverse selects a representative on the base. Pulling its germ back to the
chosen lift recovers the germ of the original function.
-/

public section

open Filter Function Topology

namespace IsLocalHomeomorph

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
  {p : E → B} (hp : IsLocalHomeomorph p)

/-- The representative in the inverse chart selected by `τ₀` at `p τ₀`. Only its
values on the source of the local inverse enter the local results. -/
noncomputable def localComponent {α : Type*}
    (τ₀ : E) (f : E → α) : B → α :=
  f ∘ hp.localInverseAt τ₀

/-- Evaluate the chart representative at a point of the base. -/
@[simp]
theorem localComponent_apply {α : Type*}
    (τ₀ : E) (f : E → α) (y : B) :
    localComponent hp τ₀ f y =
      f (hp.localInverseAt τ₀ y) :=
  (rfl)

/-- The function is evaluation after the chosen local inverse. -/
theorem localComponent_def {α : Type*}
    (τ₀ : E) (f : E → α) :
    localComponent hp τ₀ f = f ∘ hp.localInverseAt τ₀ :=
  (rfl)

/-- On pulling the chart representative back to the total space, it agrees locally with
the original function near each point of the inverse chart target. -/
theorem localComponent_comp_projection_eventuallyEq_of_mem_target
    {α : Type*}
    (τ₀ : E) (f : E → α) {τ : E}
    (hτ : τ ∈ (hp.localInverseAt τ₀).target) :
    localComponent hp τ₀ f ∘ p =ᶠ[𝓝 τ]
      f := by
  filter_upwards [hp.localInverseAt_comp_eventuallyEq continuousAt_id hτ
    (Eventually.of_forall fun _ ↦ rfl)] with z hz
  exact congrArg f hz

/-- Pulling the chart component selected by `τ₀` back to `E` recovers the original
function near `τ₀`. -/
theorem localComponent_comp_projection_eventuallyEq
    {α : Type*}
    (τ₀ : E) (f : E → α) :
    localComponent hp τ₀ f ∘ p =ᶠ[𝓝 τ₀]
      f :=
  localComponent_comp_projection_eventuallyEq_of_mem_target hp τ₀ f
    hp.self_mem_localInverseAt_target

/-- A continuous local right inverse to `p` through the chosen lift gives the same germ
as the local inverse chart. -/
theorem eventuallyEq_localComponent_of_localSection
    {α : Type*}
    {τ : E} {y : B}
    (s : B → E) (hs : ContinuousAt s y) (hsy : s y = τ)
    (hsection : p ∘ s =ᶠ[𝓝 y] id)
    (f : E → α) :
    f ∘ s =ᶠ[𝓝 y] localComponent hp τ f := by
  have hleft : ∀ᶠ z in 𝓝 τ, hp.localInverseAt τ (p z) = z := by
    simpa only [Filter.EventuallyEq, Function.comp_apply, id_eq] using
      hp.localInverseAt_comp_eventuallyEq (e := τ) continuousAt_id
        hp.self_mem_localInverseAt_target (Eventually.of_forall fun _ ↦ rfl)
  have htendsto : Tendsto s (𝓝 y) (𝓝 τ) := hsy ▸ hs
  rw [localComponent_def]
  exact (Filter.eventuallyEq_of_left_inv_of_right_inv hleft hsection htendsto).symm.fun_comp
    f

/-- The germ of a function in the inverse chart determined by a lift. -/
noncomputable def localGerm {α : Type*}
    {y : B} (τ : p ⁻¹' {y}) (f : E → α) :
    Filter.Germ (𝓝 y) α :=
  localComponent hp τ f

/-- The local germ is represented by the function in the chosen chart. -/
theorem localGerm_def
    {α : Type*}
    {y : B} (τ : p ⁻¹' {y})
    (f : E → α) :
    localGerm hp τ f = (localComponent hp τ f : Filter.Germ (𝓝 y) α) :=
  (rfl)

/-- Pulling the chart germ back along the local homeomorphism recovers the original component. -/
theorem localGerm_compTendsto {α : Type*}
    {y : B} (τ : p ⁻¹' {y}) (f : E → α) :
    (localGerm hp τ f).compTendsto p (hp.continuous.tendsto' _ _ τ.property) =
      (f : Filter.Germ (𝓝 (τ : E)) α) := by
  rw [localGerm_def, Filter.Germ.coe_compTendsto]
  exact Filter.Germ.coe_eq.mpr (hp.localComponent_comp_projection_eventuallyEq τ f)

end IsLocalHomeomorph
