/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.PSet

/-!
# Unions of pre-sets

Facts about the union `⋃₀ x` of a pre-set `x` that complement Mathlib's `PSet.mem_sUnion`: its
members are indexed by the pairs of a member of `x` and a member of that member, it contains each
member of `x`, and it lies in any pre-set containing all members of `x`.

## Main declarations

* `PSet.sUnion_type`: the members of `⋃₀ x` are indexed by `Σ a, (x.Func a).Type`.
* `PSet.func_subset_sUnion`: each member of `x` is a sub-pre-set of `⋃₀ x`.
* `PSet.sUnion_subset`: `⋃₀ x ⊆ z` when every member of `x` is a sub-pre-set of `z`.
-/

public section

universe w

namespace PSet

/-- The members of the union `⋃₀ x` of a pre-set are indexed by the pairs of a member `x.Func a`
of `x` and a member of `x.Func a`. -/
theorem sUnion_type (x : PSet.{w}) : (⋃₀ x).Type = Σ a, (x.Func a).Type :=
  rfl

/-- Each member of a pre-set `x` is a sub-pre-set of the union `⋃₀ x`. -/
theorem func_subset_sUnion (x : PSet.{w}) (a : x.Type) : x.Func a ⊆ ⋃₀ x :=
  fun b ↦ ⟨⟨a, b⟩, Equiv.refl _⟩

/-- The union `⋃₀ x` of a pre-set `x` whose members are sub-pre-sets of `z` is a sub-pre-set of
`z`. -/
theorem sUnion_subset {x z : PSet.{w}} (h : ∀ a, x.Func a ⊆ z) : ⋃₀ x ⊆ z :=
  fun ⟨a, b⟩ ↦ h a b

end PSet
