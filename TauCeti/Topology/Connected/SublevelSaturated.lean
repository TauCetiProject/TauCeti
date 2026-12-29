/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected

/-!
# Unions of path components of sublevels

Let `f : X → α` be a function on a topological space with values in a preorder. A set `W` is
**saturated for the sublevels of `f`** (`TauCeti.IsSublevelSaturated`) if it contains, with each of
its points `x`, every point joined to `x` by a path along which `f` stays at most `f x`. Sublevels
and strict sublevels have this property, as do all unions of path components of a sublevel or of a
strict sublevel.

In Morse theory, the trajectories of a negative pseudo-gradient never leave such a set, since `f`
decreases along them. The critical points in `W` and the trajectories between them therefore only
depend on the restriction to `W`. The energy sublevels of the finite-dimensional approximations of
a free loop space, and the parts of these sublevels over a union of path components of the loop
space, are of this kind.

## Main definitions

* `TauCeti.IsSublevelSaturated f W`: `W` contains every point joined to one of its points `x` in
  the sublevel `{f ≤ f x}`.

## Main results

* `TauCeti.isSublevelSaturated_setOf_le`, `TauCeti.isSublevelSaturated_setOf_lt`: sublevels and
  strict sublevels are saturated.
* `TauCeti.IsSublevelSaturated.of_forall_pathComponentIn_subset`: unions of path components of a
  sublevel, or of any saturated set, are saturated.
* `TauCeti.IsSublevelSaturated.image_preimage`: the part of a saturated set mapped by a continuous
  map into a union of path components is saturated.
* `TauCeti.mem_of_joined_of_forall_pathComponentIn_subset`: a path in a sublevel `{f ≤ s}` starting
  in a union of path components of a strict sublevel `{f < b}`, with `s < b`, stays in it.
-/

public section

open Set

namespace TauCeti

variable {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Preorder α] {f : X → α}
  {W W' : Set X}

/-- A set `W` is **saturated for the sublevels of `f`** if it contains every point joined to one of
its points `x` by a path along which `f` is at most `f x`. -/
def IsSublevelSaturated (f : X → α) (W : Set X) : Prop :=
  ∀ x ∈ W, pathComponentIn {y | f y ≤ f x} x ⊆ W

/-- `W` is saturated for the sublevels of `f` exactly when it contains every point joined to one of
its points `x` in the sublevel `{f ≤ f x}`. -/
theorem isSublevelSaturated_iff :
    IsSublevelSaturated f W ↔ ∀ x ∈ W, ∀ y, JoinedIn {y | f y ≤ f x} x y → y ∈ W :=
  Iff.rfl

namespace IsSublevelSaturated

/-- A point joined to a point `x` of a saturated set in the sublevel `{f ≤ f x}` lies in that
set. -/
theorem mem_of_joinedIn (hW : IsSublevelSaturated f W) {x y : X} (hx : x ∈ W)
    (h : JoinedIn {y | f y ≤ f x} x y) : y ∈ W :=
  hW x hx h

/-- The intersection of two saturated sets is saturated. -/
theorem inter (hW : IsSublevelSaturated f W) (hW' : IsSublevelSaturated f W') :
    IsSublevelSaturated f (W ∩ W') :=
  fun x hx ↦ subset_inter (hW x hx.1) (hW' x hx.2)

/-- A union of saturated sets is saturated. -/
theorem iUnion {ι : Sort*} {W : ι → Set X} (hW : ∀ i, IsSublevelSaturated f (W i)) :
    IsSublevelSaturated f (⋃ i, W i) := fun x hx ↦
  let ⟨i, hi⟩ := mem_iUnion.1 hx
  (hW i x hi).trans (subset_iUnion W i)

/-- **Unions of path components of a saturated set are saturated**: a subset `W'` of a saturated set
`W` which contains the path component in `W` of each of its points is saturated. -/
theorem of_forall_pathComponentIn_subset (hW : IsSublevelSaturated f W) (hsub : W' ⊆ W)
    (hW' : ∀ x ∈ W', pathComponentIn W x ⊆ W') : IsSublevelSaturated f W' := fun x hx ↦
  -- The path component of `x` in the sublevel is path connected and contained in `W`.
  ((isPathConnected_pathComponentIn (F := {y | f y ≤ f x}) (le_refl (f x))).subset_pathComponentIn
    (mem_pathComponentIn_self (le_refl (f x))) (hW x (hsub hx))).trans (hW' x hx)

/-- The path component in a saturated set of one of its points is saturated. -/
theorem pathComponentIn (hW : IsSublevelSaturated f W) (x : X) :
    IsSublevelSaturated f (pathComponentIn W x) :=
  hW.of_forall_pathComponentIn_subset pathComponentIn_subset fun _ hy ↦
    (pathComponentIn_congr hy).subset

/-- **The part of a saturated set over a union of path components.** Let `θ` be a continuous map
from a saturated set `W` to a space `Y`, and `S` a union of path components of `Y`. Then the set of
points of `W` mapped into `S` is saturated. -/
theorem image_preimage (hW : IsSublevelSaturated f W) (θ : C(W, Y)) {S : Set Y}
    (hS : ∀ y ∈ S, pathComponent y ⊆ S) :
    IsSublevelSaturated f ((↑) '' (θ ⁻¹' S) : Set X) := by
  refine hW.of_forall_pathComponentIn_subset (Subtype.coe_image_subset _ _) ?_
  rintro _ ⟨x, hx, rfl⟩ y hy
  have hxy : Joined x ⟨y, hy.target_mem⟩ := (joinedIn_iff_joined x.property hy.target_mem).1 hy
  exact ⟨⟨y, hy.target_mem⟩, hS _ hx (hxy.map θ.continuous), rfl⟩

end IsSublevelSaturated

/-- The whole space is saturated. -/
theorem isSublevelSaturated_univ : IsSublevelSaturated f univ :=
  fun _ _ ↦ subset_univ _

/-- Sublevels are saturated. -/
theorem isSublevelSaturated_setOf_le (a : α) : IsSublevelSaturated f {x | f x ≤ a} :=
  fun _ hx ↦ pathComponentIn_subset.trans fun _ hy ↦ le_trans hy hx

/-- Strict sublevels are saturated. -/
theorem isSublevelSaturated_setOf_lt (a : α) : IsSublevelSaturated f {x | f x < a} :=
  fun _ hx ↦ pathComponentIn_subset.trans fun _ hy ↦ lt_of_le_of_lt hy hx

/-- **Paths in a lower sublevel stay in a union of path components of a strict sublevel.** Let `W`
contain the path component in the strict sublevel `{f < b}` of each of its points, and let `s < b`.
Then a point of the sublevel `{f ≤ s}` joined in it to a point of `W` lies in `W`. -/
theorem mem_of_joined_of_forall_pathComponentIn_subset {b s : α} (hs : s < b)
    (hW : ∀ x ∈ W, pathComponentIn {y | f y < b} x ⊆ W) ⦃y z : {x | f x ≤ s}⦄
    (hy : (y : X) ∈ W) (hyz : Joined y z) : (z : X) ∈ W :=
  hW y hy ⟨hyz.somePath.map continuous_subtypeVal, fun t ↦
    (show f _ ≤ s from (hyz.somePath t).property).trans_lt hs⟩

end TauCeti
