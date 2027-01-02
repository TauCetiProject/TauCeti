/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Inverse images of subrepresentations

The inverse image of a subrepresentation under an intertwining map `f` is a subrepresentation
(`Subrepresentation.comap`), as for submodules. Along a surjective map this operation is injective
(`Subrepresentation.comap_injective_of_surjective`). So a subrepresentation of the target of a
surjective intertwining map is everything exactly when its inverse image is
(`Subrepresentation.comap_eq_top_iff`): a statement about generation of a quotient is one about the
representation that covers it. Over a commutative semiring `A`, an intertwining map sends the
`A[G]`-span of a set into a subrepresentation as soon as it sends the set into it
(`Subrepresentation.span_le_asSubmodule_comap_iff`).

The inverse image of zero is the kernel. So a nonzero intertwining map from a representation on an
additive group with exactly two subrepresentations is injective
(`Representation.IntertwiningMap.injective_of_ne_zero`), over any semiring of coefficients. The
target may be a representation on an additive monoid. Subtraction in the source is what makes a map
with zero kernel injective.

## Main definitions

* `Subrepresentation.comap f T`: the inverse image of the subrepresentation `T` under `f`.
-/

public section

namespace Subrepresentation

open Representation
open scoped MonoidAlgebra

variable {A G U V W : Type*} [Semiring A] [Monoid G] [AddCommMonoid U] [Module A U]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {τ : Representation A G U} {ρ : Representation A G V} {σ : Representation A G W}

/-- The inverse image of a subrepresentation under an intertwining map. -/
def comap (f : ρ.IntertwiningMap σ) (T : Subrepresentation σ) : Subrepresentation ρ where
  toSubmodule := T.toSubmodule.comap f.toLinearMap
  apply_mem_toSubmodule g v hv := by
    rw [Submodule.mem_comap, IntertwiningMap.toLinearMap_apply] at hv ⊢
    rw [f.isIntertwining]
    exact T.apply_mem_toSubmodule g hv

@[simp]
theorem toSubmodule_comap (f : ρ.IntertwiningMap σ) (T : Subrepresentation σ) :
    (T.comap f).toSubmodule = T.toSubmodule.comap f.toLinearMap :=
  (rfl)

@[simp]
theorem mem_comap {f : ρ.IntertwiningMap σ} {T : Subrepresentation σ} {v : V} :
    v ∈ T.comap f ↔ f v ∈ T := by
  rw [← mem_toSubmodule, toSubmodule_comap, Submodule.mem_comap, IntertwiningMap.toLinearMap_apply,
    mem_toSubmodule]

@[simp]
theorem comap_id (T : Subrepresentation ρ) : T.comap (.id ρ) = T :=
  SetLike.ext fun _ ↦ by simp

theorem comap_comp (g : ρ.IntertwiningMap σ) (f : τ.IntertwiningMap ρ) (T : Subrepresentation σ) :
    T.comap (g.comp f) = (T.comap g).comap f :=
  SetLike.ext fun _ ↦ by simp

@[simp]
theorem comap_top (f : ρ.IntertwiningMap σ) : (⊤ : Subrepresentation σ).comap f = ⊤ :=
  SetLike.ext fun _ ↦ by simp

/-- The inverse image of the zero subrepresentation is the kernel. -/
@[simp]
theorem comap_bot (f : ρ.IntertwiningMap σ) : (⊥ : Subrepresentation σ).comap f = f.ker :=
  SetLike.ext fun _ ↦ by simp

/-- A nonzero intertwining map from a representation on an additive commutative group with exactly
two subrepresentations is injective. The target need only be an additive commutative monoid. For an
irreducible representation over a field this is
`Representation.IsIrreducible.injective_or_eq_zero`. -/
theorem _root_.Representation.IntertwiningMap.injective_of_ne_zero {V : Type*} [AddCommGroup V]
    [Module A V] {ρ : Representation A G V} [IsSimpleOrder (Subrepresentation ρ)]
    {f : ρ.IntertwiningMap σ} (hf : f ≠ 0) : Function.Injective f := by
  have hker : f.ker = ⊥ := (eq_bot_or_eq_top _).resolve_right fun h ↦ hf <|
    IntertwiningMap.ext <| LinearMap.ext fun x ↦
      (IntertwiningMap.mem_ker _ _ f x).mp (h ▸ mem_top)
  exact (injective_iff_map_eq_zero f).mpr fun x hx ↦
    mem_bot.mp (hker ▸ (IntertwiningMap.mem_ker _ _ f x).mpr hx)

/-- Inverse images preserve inclusions. -/
theorem comap_mono (f : ρ.IntertwiningMap σ) : Monotone (comap f) :=
  fun _ _ h _ hv ↦ mem_comap.2 (h (mem_comap.1 hv))

/-- Taking inverse images under a surjective intertwining map is injective. -/
theorem comap_injective_of_surjective {f : ρ.IntertwiningMap σ} (hf : Function.Surjective f) :
    Function.Injective (comap f) := fun S T h ↦ SetLike.ext fun w ↦ by
  obtain ⟨v, rfl⟩ := hf w
  rw [← mem_comap, h, mem_comap]

/-- A subrepresentation of the target of a surjective intertwining map is everything exactly when
its inverse image is. -/
theorem comap_eq_top_iff {f : ρ.IntertwiningMap σ} (hf : Function.Surjective f)
    {T : Subrepresentation σ} : T.comap f = ⊤ ↔ T = ⊤ := by
  rw [← (comap_injective_of_surjective hf).eq_iff, comap_top]

/-- The `A[G]`-span of a set `s` lies in the inverse image of a subrepresentation `T` under an
intertwining map `f` exactly when `f` sends each element of `s` into `T`. -/
theorem span_le_asSubmodule_comap_iff {A V W : Type*} [CommSemiring A] [AddCommMonoid V]
    [Module A V] [AddCommMonoid W] [Module A W] {ρ : Representation A G V}
    {σ : Representation A G W} {f : ρ.IntertwiningMap σ} {T : Subrepresentation σ}
    {s : Set ρ.asModule} :
    Submodule.span A[G] s ≤ (T.comap f).asSubmodule ↔ ∀ v ∈ s, f (ρ.asModuleEquiv v) ∈ T := by
  rw [Submodule.span_le]
  -- `ρ.asModule` is a type synonym for `V`, and `ρ.asModuleEquiv` is the identity map. The
  -- membership on the left is one of `v : ρ.asModule`, while `mem_asSubmodule_iff` is stated for
  -- elements of `V`, so it applies to `ρ.asModuleEquiv v`, which is `v` by definition.
  exact forall₂_congr fun v _ ↦
    (mem_asSubmodule_iff (v := ρ.asModuleEquiv v)).trans mem_comap

end Subrepresentation
