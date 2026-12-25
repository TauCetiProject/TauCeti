/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Fiber products and sums of injective maps

Multiplying (resp. summing) along the fibers of an injective map extends a function by one
(resp. zero) off the image. This identifies fiber products and sums with `Function.extend`,
allowing its measurability API to be used. The same holds for the fibers, within a set `s`, of a map
injective on `s`.
-/

public section

open Function Set

/-- A fiber product along an injective map is the extension by one of the factor. -/
@[to_additive /-- A fiber sum along an injective map is the extension by zero of the summand. -/]
theorem Function.Injective.tprod_fiber_eq_extend {α β M : Type*}
    [CommMonoid M] [TopologicalSpace M] {f : α → β} (hf : Injective f) (g : α → M)
    (y : β) : (∏' x : f ⁻¹' {y}, g x) = extend f g 1 y := by
  classical
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [hf.extend_apply]
    exact tprod_eq_mulSingle (⟨x, rfl⟩ : f ⁻¹' {f x}) fun z hz ↦
      (hz <| Subtype.ext <| hf z.property).elim
  · rw [extend_apply' _ _ _ hy]
    have : IsEmpty (f ⁻¹' {y}) := ⟨fun x ↦ hy ⟨x, x.property⟩⟩
    exact tprod_empty

/-- A fiber product, over a set `s`, of a map injective on `s` is the extension by one of the
factor on `s`. -/
@[to_additive /-- A fiber sum, over a set `s`, of a map injective on `s` is the extension by zero
of the summand on `s`. -/]
theorem Set.InjOn.tprod_fiber_eq_extend {α β M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : α → β} {s : Set α} (hf : InjOn f s) (g : α → M) (y : β) :
    (∏' x : ↥(s ∩ f ⁻¹' {y}), g x) = extend (s.domRestrict f) (fun x ↦ g x) 1 y := by
  -- The points of `s` over `y` are the fiber over `y` of the restriction of `f` to `s`.
  let e : ↥(s ∩ f ⁻¹' {y}) ≃ s.domRestrict f ⁻¹' {y} :=
    { toFun x := ⟨⟨x, x.property.1⟩, x.property.2⟩
      invFun x := ⟨x.val, x.val.property, x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact (e.tprod_eq fun x ↦ g x.val).trans
    (hf.injective.tprod_fiber_eq_extend (fun x : s ↦ g x) y)

/-- Reindexing a fiber product over `f '' B` along a map `f` injective on `B`. -/
@[to_additive /-- Reindexing a fiber sum over `f '' B` along a map `f` injective on `B`. -/]
theorem Set.InjOn.tprod_fiber_image {U V W M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : U → V} {B : Set U} (hf : InjOn f B) (g : V → W) (w : V → M) (y : W) :
    (∏' x : ↥((f '' B) ∩ g ⁻¹' {y}), w x) = ∏' u : ↥(B ∩ (g ∘ f) ⁻¹' {y}), w (f u) := by
  rw [← image_inter_preimage f B (g ⁻¹' {y})]
  exact tprod_image w (hf.mono inter_subset_left)
