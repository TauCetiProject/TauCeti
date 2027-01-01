/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Logic.Function.Extend

/-!
# Fiber products and sums of injective maps

Multiplying (resp. summing) along the fibers of an injective map extends a function by one
(resp. zero) off the image. This identifies fiber products and sums with `Function.extend`,
allowing its measurability API to be used. The same holds for the fibers, within a set `s`, of a map
injective on `s`.

More generally, the extension by one (resp. zero) of `g` along a map which is injective on the
preimage of a set is multipliable (resp. summable) over the set exactly when `g` is over its
preimage, and the two products (resp. sums) agree.
-/

public section

open Function Set

/-- Weighting a family by coefficients extended by zero along an injection gives the
same sum as restricting the family to the original indices. -/
theorem Function.Injective.tsum_extend_zero_smul {α β R M : Type*} [Zero R] [AddCommMonoid M]
    [SMulWithZero R M] [TopologicalSpace M] {f : α → β} (hf : Injective f) (v : α → R)
    (g : β → M) : ∑' b, extend f v 0 b • g b = ∑' a, v a • g (f a) := by
  rw [← hf.tsum_eq]
  · simp [hf.extend_apply]
  · intro b hb
    by_contra h
    exact hb (by simp [extend_apply' (f := f) v 0 b h])

/-- The extension by one of `g` along a map which is injective on the preimage of a set `t` has the
product `a` over `t` exactly when `g` has the product `a` over the preimage of `t`. -/
@[to_additive (attr := simp) /-- The extension by zero of `g` along a map which is injective on the
preimage of a set `t` has the sum `a` over `t` exactly when `g` has the sum `a` over the preimage of
`t`. -/]
theorem Set.InjOn.hasProd_subtype_extend_one {α β M : Type*} [CommMonoid M]
    [TopologicalSpace M] {f : α → β} {t : Set β} (hf : InjOn f (f ⁻¹' t)) (g : α → M) {a : M} :
    HasProd (fun y : t ↦ extend f g 1 y) a ↔ HasProd (fun x : f ⁻¹' t ↦ g x) a := by
  have hf' : Injective (t.restrictPreimage f) := (MapsTo.restrict_inj _).2 hf
  rw [← (hf'.factorsThrough _).extend_restrictPreimage]
  exact hasProd_extend_one hf'

/-- The extension by one of `g` along a map which is injective on the preimage of a set `t` is
multipliable over `t` exactly when `g` is multipliable over the preimage of `t`. -/
@[to_additive (attr := simp) /-- The extension by zero of `g` along a map which is injective on the
preimage of a set `t` is summable over `t` exactly when `g` is summable over the preimage of
`t`. -/]
theorem Set.InjOn.multipliable_subtype_extend_one {α β M : Type*} [CommMonoid M]
    [TopologicalSpace M] {f : α → β} {t : Set β} (hf : InjOn f (f ⁻¹' t)) (g : α → M) :
    (Multipliable fun y : t ↦ extend f g 1 y) ↔ Multipliable fun x : f ⁻¹' t ↦ g x :=
  exists_congr fun _ ↦ hf.hasProd_subtype_extend_one g

/-- The product over a set `t` of the extension by one of `g` along a map which is injective on the
preimage of `t` is the product of `g` over the preimage of `t`. -/
@[to_additive (attr := simp) /-- The sum over a set `t` of the extension by zero of `g` along a map
which is injective on the preimage of `t` is the sum of `g` over the preimage of `t`. -/]
theorem Set.InjOn.tprod_subtype_extend_one {α β M : Type*} [CommMonoid M]
    [TopologicalSpace M] {f : α → β} {t : Set β} (hf : InjOn f (f ⁻¹' t)) (g : α → M) :
    ∏' y : t, extend f g 1 y = ∏' x : f ⁻¹' t, g x := by
  have hf' : Injective (t.restrictPreimage f) := (MapsTo.restrict_inj _).2 hf
  rw [← (hf'.factorsThrough _).extend_restrictPreimage]
  exact tprod_extend_one hf' _

/-- A fiber product along an injective map is the extension by one of the factor. -/
@[to_additive /-- A fiber sum along an injective map is the extension by zero of the summand. -/]
theorem Function.Injective.tprod_fiber_eq_extend {α β M : Type*}
    [CommMonoid M] [TopologicalSpace M] {f : α → β} (hf : Injective f) (g : α → M)
    (y : β) : (∏' x : f ⁻¹' {y}, g x) = extend f g 1 y := by
  rw [← hf.injOn.tprod_subtype_extend_one, tprod_singleton y (extend f g 1)]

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
