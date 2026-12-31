/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.ZFC.PSet

/-!
# Unions of pre-sets

Facts about the union `⋃₀ x` of a pre-set `x` that complement Mathlib's `PSet.mem_sUnion`: its
members are indexed by the pairs of a member of `x` and a member of that member, each member of `x`
is a subset of it, and it is a subset of any pre-set of which every member of `x` is a subset. The
union of a family of
pre-sets indexed by `ι` has at most `#ι * μ` members when each has at most `μ`, and fewer than a
regular `κ` when `ι` and each member of the family have fewer than `κ`.

## Main declarations

* `PSet.sUnion_type`: the members of `⋃₀ x` are indexed by `Σ a, (x.Func a).Type`.
* `PSet.func_subset_sUnion`: each member of `x` is a sub-pre-set of `⋃₀ x`.
* `PSet.sUnion_subset`: `⋃₀ x ⊆ z` when every member of `x` is a sub-pre-set of `z`.
* `PSet.lift_mk_sUnion_mk_le`, `PSet.lift_mk_sUnion_mk_lt`: cardinality bounds for the union of a
  family of pre-sets.
-/

public section

universe v w

open Cardinal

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

/-- The union of a family of pre-sets indexed by `ι`, each with at most `μ` members, has at most
`#ι * μ` members. -/
theorem lift_mk_sUnion_mk_le {ι : Type w} {y : ι → PSet.{w}} {μ : Cardinal.{max v w}}
    (h : ∀ i, lift.{v} #(y i).Type ≤ μ) : lift.{v} #(⋃₀ mk ι y).Type ≤ lift.{v} #ι * μ :=
  calc lift.{v} #(⋃₀ mk ι y).Type = sum fun i ↦ lift.{v} #(y i).Type := by
        rw [sUnion_type, mk_sigma, lift_sum]
    _ ≤ sum fun _ : ι ↦ μ := sum_le_sum _ _ h
    _ = lift.{v} #ι * μ := by rw [sum_const, lift_id'.{w, v}, lift_umax.{w, v}]

/-- For a regular cardinal `κ`, the union of fewer than `κ` pre-sets, each with fewer than `κ`
members, has fewer than `κ` members. -/
theorem lift_mk_sUnion_mk_lt {ι : Type w} {y : ι → PSet.{w}} {κ : Cardinal.{max v w}}
    (hκ : κ.IsRegular) (hι : lift.{v} #ι < κ) (h : ∀ i, lift.{v} #(y i).Type < κ) :
    lift.{v} #(⋃₀ mk ι y).Type < κ := by
  rw [sUnion_type, mk_sigma, lift_sum]
  exact sum_lt_lift_of_isRegular hκ hι h

end PSet
