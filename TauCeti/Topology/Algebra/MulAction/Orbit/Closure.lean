/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Minimal
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Orbit closures

For a monoid `G` acting on a topological space `X` by continuous maps, the closure of the orbit of a
point is a closed `G`-invariant subset. `TauCeti.orbitClosure G x` bundles it as a `SubMulAction`,
so that it carries an action of `G`. It is the least closed invariant subset containing `x`. No
topology on `G` is involved. The same applies to the action of a submonoid or, for a group `G`, of a
subgroup.

## Main definitions

* `TauCeti.orbitClosure G x`: the closure of the orbit of `x`, as a `SubMulAction`.

## Main results

* `TauCeti.isClosed_orbitClosure`: orbit closures are closed. In a compact space they are compact.
* `TauCeti.orbitClosure_le_iff`: a closed invariant subset contains the orbit closure of `x` exactly
  when it contains `x`.
* `TauCeti.isMinimal_orbitClosure_iff`: the action on the orbit closure of `x` is minimal exactly
  when `x` lies in the orbit closure of each of its points.
-/

public section

namespace TauCeti

variable (G : Type*) {X : Type*} [Monoid G] [MulAction G X] [TopologicalSpace X]
  [ContinuousConstSMul G X]

/-- The **orbit closure** of a point `x`, as a `G`-invariant subset. -/
def orbitClosure (x : X) : SubMulAction G X where
  carrier := closure (MulAction.orbit G x)
  smul_mem' c _ hy := smul_closure_orbit_subset c x (Set.smul_mem_smul_set hy)

/-- The points of `TauCeti.orbitClosure` form the closure of the orbit. -/
@[simp]
theorem coe_orbitClosure (x : X) : (orbitClosure G x : Set X) = closure (MulAction.orbit G x) :=
  (rfl)

variable {G} in
/-- Membership in `TauCeti.orbitClosure`. -/
@[simp]
theorem mem_orbitClosure {x y : X} : y ∈ orbitClosure G x ↔ y ∈ closure (MulAction.orbit G x) :=
  Iff.rfl

/-- Orbit closures are closed. -/
theorem isClosed_orbitClosure (x : X) : IsClosed (orbitClosure G x : Set X) :=
  isClosed_closure

/-- Orbit closures in a compact space are compact. -/
instance [CompactSpace X] (x : X) : CompactSpace (orbitClosure G x) :=
  isCompact_iff_compactSpace.1 (isClosed_orbitClosure G x).isCompact

/-- A point lies in its orbit closure. -/
theorem self_mem_orbitClosure (x : X) : x ∈ orbitClosure G x :=
  subset_closure (MulAction.mem_orbit_self x)

variable {G} in
/-- **The orbit closure of `x` is the least closed invariant subset containing `x`.** -/
theorem orbitClosure_le_iff {x : X} {S : SubMulAction G X} (hS : IsClosed (S : Set X)) :
    orbitClosure G x ≤ S ↔ x ∈ S := by
  refine ⟨fun h => h (self_mem_orbitClosure G x), fun hx => closure_minimal ?_ hS⟩
  rintro _ ⟨g, rfl⟩
  exact S.smul_mem g hx

variable {G} in
/-- The orbit of `y` in an invariant subset `S` is dense exactly when `S` lies in the orbit closure
of `y`. -/
theorem dense_orbit_subMulAction_iff {S : SubMulAction G X} {y : S} :
    Dense (MulAction.orbit G y) ↔ S ≤ orbitClosure G (y : X) := by
  rw [Subtype.dense_iff, SubMulAction.val_image_orbit, ← coe_orbitClosure]
  exact SetLike.coe_subset_coe

/-- The orbit of `x` is dense in its orbit closure. -/
theorem dense_orbit_orbitClosure (x : X) :
    Dense (MulAction.orbit G (⟨x, self_mem_orbitClosure G x⟩ : orbitClosure G x)) :=
  dense_orbit_subMulAction_iff.2 le_rfl

variable {G} in
/-- **Minimal orbit closures.** The action on the orbit closure of `x` is minimal exactly when `x`
lies in the orbit closure of each point of the orbit closure of `x`. -/
theorem isMinimal_orbitClosure_iff {x : X} :
    MulAction.IsMinimal G (orbitClosure G x) ↔ ∀ y ∈ orbitClosure G x, x ∈ orbitClosure G y :=
  ⟨fun h y hy => dense_orbit_subMulAction_iff.1 (h.dense_orbit ⟨y, hy⟩)
      (self_mem_orbitClosure G x),
    fun h => ⟨fun y => dense_orbit_subMulAction_iff.2
      ((orbitClosure_le_iff (isClosed_orbitClosure G _)).2 (h y y.property))⟩⟩

end TauCeti
