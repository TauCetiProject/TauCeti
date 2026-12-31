/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Closeds
public import TauCeti.Topology.Algebra.Group.CompactOpens

/-!
# Translates of clopen sets

For a group `G` acting on a topological space `α` by homeomorphisms (`ContinuousConstSMul G α`),
the translate `g • U` of a clopen set `U` is again clopen. This file records the resulting
pointwise action of `G` on `TopologicalSpace.Clopens α`, scoped to `Pointwise` like Mathlib's
pointwise actions on sets, and its compatibility with the lattice operations and with the action on
compact open sets.

## Main definitions

* `TopologicalSpace.Clopens.pointwiseMulAction`: the action `g • U` of `G` on clopen sets, an
  instance in the `Pointwise` scope.

## Main results

* `TopologicalSpace.Clopens.mem_smul_iff_inv_smul_mem`: `x ∈ g • U` exactly when `g⁻¹ • x ∈ U`.
* `TopologicalSpace.CompactOpens.toClopens_smul`: in a Hausdorff space, translating a compact open
  set and regarding it as a clopen set commute.
-/

public section

open scoped Pointwise

namespace TopologicalSpace

variable {G α : Type*} [Group G] [MulAction G α] [TopologicalSpace α] [ContinuousConstSMul G α]

namespace Clopens

/-- The pointwise action of a group on the clopen subsets of a space on which it acts by
homeomorphisms: `g • U` is the translate of `U` by `g`. This is available in the `Pointwise`
scope. -/
@[instance_reducible, expose]
protected def pointwiseMulAction : MulAction G (Clopens α) where
  smul g U := ⟨g • (U : Set α), U.isClosed.smul g, U.isOpen.smul g⟩
  one_smul U := Clopens.ext (one_smul G (U : Set α))
  mul_smul g h U := Clopens.ext (mul_smul g h (U : Set α))

scoped[Pointwise] attribute [instance] TopologicalSpace.Clopens.pointwiseMulAction

/-- The underlying set of `g • U` is the translate of the underlying set of `U`. -/
@[simp, norm_cast]
theorem coe_smul (g : G) (U : Clopens α) : ((g • U : Clopens α) : Set α) = g • (U : Set α) :=
  (rfl)

/-- A point lies in `g • U` exactly when its translate by `g⁻¹` lies in `U`. -/
theorem mem_smul_iff_inv_smul_mem {g : G} {U : Clopens α} {x : α} : x ∈ g • U ↔ g⁻¹ • x ∈ U :=
  Set.mem_smul_set_iff_inv_smul_mem

/-- `g • x` lies in `g • U` exactly when `x` lies in `U`. -/
@[simp]
theorem smul_mem_smul_iff {g : G} {U : Clopens α} {x : α} : g • x ∈ g • U ↔ x ∈ U :=
  Set.smul_mem_smul_set_iff

/-- Translates of the empty set are empty. -/
@[simp]
theorem smul_bot (g : G) : g • (⊥ : Clopens α) = ⊥ :=
  Clopens.ext Set.smul_set_empty

/-- Translates of the whole space are the whole space. -/
@[simp]
theorem smul_top (g : G) : g • (⊤ : Clopens α) = ⊤ :=
  Clopens.ext Set.smul_set_univ

/-- Translation commutes with intersections. -/
@[simp]
theorem smul_inf (g : G) (U V : Clopens α) : g • (U ⊓ V) = g • U ⊓ g • V :=
  Clopens.ext Set.smul_set_inter

/-- Translation commutes with unions. -/
@[simp]
theorem smul_sup (g : G) (U V : Clopens α) : g • (U ⊔ V) = g • U ⊔ g • V :=
  Clopens.ext Set.smul_set_union

end Clopens

/-- In a Hausdorff space, translating a compact open set and regarding it as a clopen set
commute. -/
@[simp]
theorem CompactOpens.toClopens_smul [T2Space α] (g : G) (K : CompactOpens α) :
    (g • K).toClopens = g • K.toClopens :=
  Clopens.ext <| by
    simp only [CompactOpens.coe_toClopens, CompactOpens.coe_smul, Clopens.coe_smul]

end TopologicalSpace
