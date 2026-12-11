/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.ContinuousOn

/-!
# Reflecting the first variable of a function of two variables

For `T` in an ordered additive commutative group `G`, the reflection `t ↦ T - t` maps the interval
`[0, T]` onto itself. So for a function `v : G → α → β` and a set `s : Set α`, the reflected
function `fun t ↦ v (T - t)` takes the same values as `v` on `[0, T] ×ˢ s`
(`TauCeti.image_uncurry_comp_const_sub`), and it is continuous there whenever `v` is
(`ContinuousOn.uncurry_comp_const_sub`). This is the time reversal that turns a terminal-value
problem on `[0, T]` into an initial-value problem.
-/

public section

open Set Function

variable {G α β : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

namespace TauCeti

/-- The reflection `t ↦ T - t` of the first variable maps `[0, T] ×ˢ s` onto itself, so a
function of two variables and its reflection take the same values there. -/
theorem image_uncurry_comp_const_sub (T : G) (v : G → α → β) (s : Set α) :
    uncurry (fun t ↦ v (T - t)) '' Icc 0 T ×ˢ s = uncurry v '' Icc 0 T ×ˢ s := by
  rw [show uncurry (fun t ↦ v (T - t)) = uncurry v ∘ Prod.map (T - ·) id from rfl, image_comp,
    prodMap_image_prod, image_const_sub_Icc, sub_self, sub_zero, image_id]

end TauCeti

/-- The reflection `t ↦ T - t` of the first variable of a function continuous on `[0, T] ×ˢ s`
is continuous there. -/
theorem ContinuousOn.uncurry_comp_const_sub [TopologicalSpace G] [ContinuousSub G]
    [TopologicalSpace α] [TopologicalSpace β] {T : G} {v : G → α → β} {s : Set α}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ s)) :
    ContinuousOn (uncurry fun t ↦ v (T - t)) (Icc 0 T ×ˢ s) :=
  hv.comp (f := fun z : G × α ↦ (T - z.1, z.2)) (by fun_prop)
    fun z hz ↦ ⟨⟨sub_nonneg.2 hz.1.2, sub_le_self _ hz.1.1⟩, hz.2⟩
